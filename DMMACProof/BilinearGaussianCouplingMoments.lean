import DMMACProof.BilinearGaussianCoupling
import Mathlib.Probability.Moments.MGFAnalytic

/-! Projection moments of the conditional Gaussian rows. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory Filter
open Finset hiding expect
open scoped BigOperators InnerProductSpace NNReal Topology
noncomputable section
universe u v

variable {M : Type v} {D : Type u} [Fintype M] [Fintype D] {p : M → ℝ}
  {X : M → GaussianVector D}

/-- The row is dominated by the Gaussian times the reciprocal of its weight. -/
theorem GaussianCouplingRows.row_le_scaledGaussian (R : GaussianCouplingRows p X)
    (m : M) (hm : 0 < p m) :
    R.law m ≤ (ENNReal.ofReal (p m))⁻¹ • stdGaussian (GaussianVector D) := by
  classical
  let c := ENNReal.ofReal (p m)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.2 hm).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : c • R.law m ≤ stdGaussian (GaussianVector D) := by
    rw [← R.marginal]
    unfold finiteGaussianMixture
    exact single_le_sum (f := fun j => ENNReal.ofReal (p j) • R.law j)
      (fun j _ => Measure.zero_le (ENNReal.ofReal (p j) • R.law j)) (mem_univ m)
  calc
    _ = c⁻¹ • (c • R.law m) := by rw [smul_smul,ENNReal.inv_mul_cancel hc hct,one_smul]
    _ ≤ _ := by gcongr

theorem GaussianCouplingRows.row_memLp_two (R : GaussianCouplingRows p X) (m : M) (hm : 0 < p m) :
    MemLp id 2 (R.law m) :=
  IsGaussian.memLp_two_id.of_measure_le_smul
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hm).ne') (R.row_le_scaledGaussian m hm)

theorem integral_finiteGaussianMixture (R : GaussianCouplingRows p X) (hp : IsPMF p)
    (f : GaussianVector D → ℝ) (hf : ∀ m, Integrable f (R.law m)) :
    (∫ x, f x ∂(stdGaussian (GaussianVector D))) =
      expect p (fun m => ∫ x, f x ∂(R.law m)) := by
  rw [← R.marginal]
  unfold finiteGaussianMixture expect
  rw [integral_finsetSum_measure]
  · apply sum_congr rfl
    intro m _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hp.nonneg m),smul_eq_mul,mul_comm]
  · intro m _
    exact (hf m).smul_measure ENNReal.ofReal_ne_top

/-- A Gaussian linear projection is a scalar Gaussian of the squared norm variance. -/
theorem standardGaussian_projection_map (w : GaussianVector D) :
    (stdGaussian (GaussianVector D)).map (fun x => ⟪w,x⟫_ℝ) =
      gaussianReal 0 (‖w‖₊^2) := by
  let L : StrongDual ℝ (GaussianVector D) := innerSL ℝ w
  change (stdGaussian (GaussianVector D)).map L = _
  rw [IsGaussian.map_eq_gaussianReal L,integral_strongDual_stdGaussian,variance_dual_stdGaussian]
  congr 1
  apply NNReal.eq
  simp [L,Real.toNNReal_of_nonneg (sq_nonneg _),innerSL_apply_norm]

theorem GaussianCouplingRows.row_projection_mgf_average (R : GaussianCouplingRows p X)
    (hp : IsPMF p) (hpos : ∀ m, 0 < p m) (w : GaussianVector D) (t : ℝ) :
    expect p (fun m => mgf (fun x => ⟪w,x⟫_ℝ) (R.law m) t) =
      Real.exp (‖w‖^2*t^2/2) := by
  let L (x : GaussianVector D) := ⟪w,x⟫_ℝ
  let f (x : GaussianVector D) := Real.exp (t*L x)
  have hm : Measurable L := by unfold L; fun_prop
  have hmap := standardGaussian_projection_map w
  have hγ : Integrable f (stdGaussian (GaussianVector D)) := by
    have hi : Integrable (fun a : ℝ => Real.exp (t*a)) (gaussianReal 0 (‖w‖₊^2)) :=
      integrable_exp_mul_gaussianReal t
    rw [← hmap,integrable_map_measure (by fun_prop) hm.aemeasurable] at hi
    exact hi
  have hr (m : M) : Integrable f (R.law m) :=
    (hγ.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (hpos m)).ne')).mono_measure
      (R.row_le_scaledGaussian m (hpos m))
  calc
    _ = mgf L (stdGaussian (GaussianVector D)) t := (integral_finiteGaussianMixture R hp f hr).symm
    _ = _ := by
      rw [← mgf_id_map hm.aemeasurable,hmap,mgf_id_gaussianReal]
      simp

/-- The exponential moment exists in every real direction on every positive-weight row. -/
theorem GaussianCouplingRows.row_projection_exp_integrable (R : GaussianCouplingRows p X)
    (m : M) (hm : 0 < p m) (w : GaussianVector D) (t : ℝ) :
    Integrable (fun x => Real.exp (t*⟪w,x⟫_ℝ)) (R.law m) := by
  have hig : Integrable (fun x : ℝ => Real.exp (t*x)) (gaussianReal 0 (‖w‖₊^2)) :=
    integrable_exp_mul_gaussianReal t
  rw [← standardGaussian_projection_map w,integrable_map_measure (by fun_prop) (by fun_prop)] at hig
  exact (hig.smul_measure (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hm).ne')).mono_measure
    (R.row_le_scaledGaussian m hm)

theorem GaussianCouplingRows.scaled_row_projection_mgf_average (R : GaussianCouplingRows p X)
    (hp : IsPMF p) (hpos : ∀ m, 0 < p m) (w : GaussianVector D) (r t : ℝ) :
    expect p (fun m => mgf (fun x => ⟪w,r • x⟫_ℝ) (R.law m) t) =
      Real.exp (r^2*‖w‖^2*t^2/2) := by
  simpa [real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow] using
    R.row_projection_mgf_average hp hpos (r • w) t


/-- A variance cap follows by comparing the second-order terms of the centered CGF. -/
theorem variance_le_of_centered_subgaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {b : ℝ≥0}
    (h : HasSubgaussianMGF f b μ) (hm : ∫ x, f x ∂μ = 0) :
    Var[f; μ] ≤ (b:ℝ) := by
  have hInt (t : ℝ) : t ∈ interior (integrableExpSet f μ) := by
    rw [h.integrableExpSet_eq_univ, interior_univ]
    exact Set.mem_univ _
  have hc : ContDiff ℝ ⊤ (cgf f μ) :=
    (show AnalyticOnNhd ℝ (cgf f μ) Set.univ from fun x _ => analyticAt_cgf (hInt x)).contDiff
  have hcont : Continuous (iteratedDeriv 2 (cgf f μ)) :=
    hc.continuous_iteratedDeriv _ (by simp)
  have hval : iteratedDeriv 2 (cgf f μ) 0 = Var[f; μ] := by
    rw [iteratedDeriv_two_cgf_eq_integral (hInt 0),deriv_cgf_zero (hInt 0),hm,
      variance_eq_integral h.aemeasurable]
    simp [mgf,hm]
  by_contra hn
  have hlt : (b:ℝ) < iteratedDeriv 2 (cgf f μ) 0 := by rwa [hval,← not_le]
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt (Ioi_mem_nhds hlt))
  let t := r/2
  have ht : 0 < t := half_pos hr
  obtain ⟨u,hu,he⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul ht hm (fun x _ => hInt x)
  have hbu : (b:ℝ) < iteratedDeriv 2 (cgf f μ) u := by
    apply hr'
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hu.1]
    exact hu.2.trans (half_lt_self hr)
  have hu' := h.cgf_le t
  rw [he] at hu'
  have ht2 : 0 < t^2/2 := by positivity
  have hbad := mul_lt_mul_of_pos_right hbu ht2
  nlinarith only [hu',hbad]

/-- Every scalar projection of the residual under the standard Gaussian transport is Lipschitz
with the norm of its direction, with the usual Euclidean norm. -/
theorem gaussian_lipschitz_projection {T : GaussianVector D → GaussianVector D}
    (hT : LipschitzWith 1 T) (v : GaussianVector D) :
    LipschitzWith ‖v‖₊ (fun x => ⟪v,T x⟫_ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,← inner_sub_right]
  refine (abs_real_inner_le_norm v _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg v)
  simpa only [NNReal.coe_one,one_mul,dist_eq_norm] using hT.dist_le_mul x y

/-- The law of the normalized conditional row has covariance at most the identity. -/
theorem GaussianCouplingRows.row_projection_variance_le (R : GaussianCouplingRows p X)
    (hTransport : CaffarelliGaussianTransport.{u}) (hConcentration : GaussianLipschitzConcentration.{u})
    (m : M) (hm : 0 < p m) (v : GaussianVector D) :
    Var[fun x => ⟪v,x⟫_ℝ; R.law m] ≤ ‖v‖^2 := by
  obtain ⟨T,hT,hmap,_⟩ := hTransport D (R.law m) (R.potential m)
    (R.probability m) (R.convex m) (R.density m)
  have hγ := hConcentration D (fun x => ⟪v,T x⟫_ℝ) ‖v‖₊ (gaussian_lipschitz_projection hT v)
  let e := ∫ x, ⟪v,T x⟫_ℝ ∂(stdGaussian (GaussianVector D))
  have hf : Integrable (fun x => ⟪v,T x⟫_ℝ) (stdGaussian (GaussianVector D)) := by
    convert hγ.integrable.add (integrable_const e) using 1
    funext x
    simp [e]
  have hzero : (∫ x, (⟪v,T x⟫_ℝ-e) ∂(stdGaussian (GaussianVector D))) = 0 := by
    rw [integral_sub hf (integrable_const e),integral_const]
    simp [e]
  have hc := variance_le_of_centered_subgaussian hγ hzero
  rw [variance_sub_const hf.aestronglyMeasurable] at hc
  rw [← hmap,variance_map (by fun_prop) hT.continuous.measurable.aemeasurable]
  exact hc

end
end DMMAC
