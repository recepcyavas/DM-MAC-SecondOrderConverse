import DMMACProof.BilinearGaussianCouplingCovariance
import DMMACProof.CompensatedTraceVariance
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! The trace variance of A, transferred from the Gaussian marginal. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory
open Finset hiding expect
open scoped BigOperators InnerProductSpace NNReal ENNReal
noncomputable section
universe u v

variable {M : Type v} {D : Type u} [Fintype M] [Fintype D] {p : M → ℝ}
  {X : M → GaussianVector D}

private theorem gaussian_quadratic_memLp (Q : Matrix D D ℝ) :
    MemLp (quadEval Q) 2 (stdGaussian (GaussianVector D)) := by
  classical
  let μ := stdGaussian (GaussianVector D)
  let C := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖
  have hQ : Measurable (quadEval Q) := by
    change Measurable (fun x : GaussianVector D => ∑ ij : D × D, Q ij.1 ij.2*(x ij.1*x ij.2))
    fun_prop
  apply (memLp_two_iff_integrable_sq hQ.aestronglyMeasurable).2
  have hnorm : Integrable (fun x : GaussianVector D => ‖x‖^4) μ :=
    (IsGaussian.memLp_id μ 4 (by norm_num)).integrable_norm_pow'
  apply (hnorm.const_mul (C^2)).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h : |quadEval Q x| ≤ C*‖x‖^2 := abs_quadEval_le_opNorm Q x
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow] at he
  convert he using 1 <;> ring


private theorem gaussian_row_quadratic_memLp (R : GaussianCouplingRows p X)
    (m : M) (hm : 0 < p m) (Q : Matrix D D ℝ) : MemLp (quadEval Q) 2 (R.law m) :=
  (gaussian_quadratic_memLp Q).of_measure_le_smul
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hm).ne') (R.row_le_scaledGaussian m hm)

private theorem gaussian_row_pair_second (R : GaussianCouplingRows p X)
    (m : M) (hm : 0 < p m) (Q : Matrix D D ℝ) (r : ℝ) :
    quadPair Q (R.scaledSecondMoment r m) = ∫ x, r^2*quadEval Q x ∂(R.law m) := by
  have hLP := R.row_memLp_two m hm
  have hi (ij : D × D) : Integrable (fun x : GaussianVector D => Q ij.1 ij.2*(x ij.1*x ij.2))
      (R.law m) :=
    ((hLP.eval_piLp ij.1).integrable_mul (hLP.eval_piLp ij.2)).const_mul _
  simp only [quadPair,GaussianCouplingRows.scaledSecondMoment,quadEval,quadOuter,Matrix.of_apply]
  rw [integral_const_mul,integral_finsetSum univ (fun ij _ => hi ij)]
  simp only [integral_const_mul,mul_sum]
  apply sum_congr rfl
  intro ij _
  ring

private theorem gaussian_compensated_pair_eq [DecidableEq D] (R : GaussianCouplingRows p X)
    (m : M) (hm : 0 < p m) (Q : Matrix D D ℝ) (r : ℝ) :
    quadPair Q (R.compensatedMatrix r m) =
      quadPair Q (r^2 • (1 : Matrix D D ℝ)) +
        (quadEval Q (r • X m) - ∫ x, r^2*quadEval Q x ∂(R.law m)) := by
  rw [← gaussian_row_pair_second R m hm Q r]
  unfold GaussianCouplingRows.compensatedMatrix quadEval quadPair quadOuter
  simp only [Matrix.sub_apply,GaussianCouplingRows.residualCovariance_eq_second R m hm,
    Matrix.of_apply,mul_sub,sum_sub_distrib]
  ring

/-- Transfer the variance of the standard Gaussian quadratic form to the random
compensated matrix. The displayed Gaussian variance is the only local premise
that is not stated directly in terms of the finite input or the established rows. -/
theorem GaussianCouplingRows.compensatedMatrix_trace_variance [DecidableEq D]
    (R : GaussianCouplingRows p X) (hp : IsPMF p) (hpos : ∀ m, 0 < p m)
    (Q : Matrix D D ℝ) (r T : ℝ)
    (hGauss : Var[quadEval Q; stdGaussian (GaussianVector D)] = 2*quadFrobSq Q)
    (hQuad : InfoTheory.variance p (fun m => quadEval Q (r • X m)) ≤ T*quadFrobSq Q) :
    InfoTheory.variance p (fun m => quadPair Q (R.compensatedMatrix r m)) ≤
      (4*(r^2)^2+2*T)*quadFrobSq Q := by
  let A := R.compensatedMatrix r
  let f (x : GaussianVector D) := r^2*quadEval Q x
  let g (m : M) := ∫ x, f x ∂(R.law m)
  let g₂ (m : M) := ∫ x, (f x)^2 ∂(R.law m)
  let c := quadPair Q (r^2 • (1 : Matrix D D ℝ))
  let μ := stdGaussian (GaussianVector D)
  have hμ : MemLp f 2 μ := (gaussian_quadratic_memLp Q).const_mul _
  have hrow (m : M) : MemLp f 2 (R.law m) :=
    (gaussian_row_quadratic_memLp R m (hpos m) Q).const_mul _
  have hJ (m : M) : (g m)^2 ≤ g₂ m := by
    letI := R.probability m
    have h := ProbabilityTheory.variance_nonneg f (R.law m)
    rw [ProbabilityTheory.variance_eq_sub (hrow m)] at h
    exact sub_nonneg.mp h
  have hG : expect p g₂-(expect p g)^2 ≤ 2*(r^2)^2*quadFrobSq Q := by
    have h₁ : (∫ x, f x ∂μ) = expect p g :=
      integral_finiteGaussianMixture R hp f (fun m => by
        letI := R.probability m
        exact (hrow m).integrable (by norm_num))
    have h₂ : (∫ x, (f x)^2 ∂μ) = expect p g₂ :=
      integral_finiteGaussianMixture R hp _ (fun m => (hrow m).integrable_sq)
    have hv := ProbabilityTheory.variance_eq_sub hμ
    change Var[f; μ] = (∫ x, (f x)^2 ∂μ) - (∫ x, f x ∂μ)^2 at hv
    rw [← h₁,← h₂,← hv]
    unfold f μ
    rw [ProbabilityTheory.variance_const_mul,hGauss]
    ring_nf
    exact le_rfl
  have H := compensated_trace_variance hp A (fun m => r • X m) Q g g₂ c T (2*(r^2)^2)
    (fun m => gaussian_compensated_pair_eq R m (hpos m) Q r) hJ hG hQuad
  exact H.trans_eq (by ring)

end
end DMMAC
