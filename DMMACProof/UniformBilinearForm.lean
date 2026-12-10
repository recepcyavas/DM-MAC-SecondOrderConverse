import DMMACProof.BilinearSequenceFromLiterature
import DMMACProof.GaussianQuadraticVariance
import DMMACProof.FiniteSubgaussianVariance
import DMMACProof.UniformErrorMajorant
import DMMACProof.InteractionComparison

/-! The uniform statement of Lemma 9 for finitely supported independent vectors. -/
namespace DMMAC
open InfoTheory ProbabilityTheory Filter Topology
open Finset hiding expect
open scoped InnerProductSpace Matrix.Norms.L2Operator
open Classical
noncomputable section

/-- A pair of finite laws, specified on the supports of the input vectors. -/
structure FiniteBilinearExperiment (n : ℕ) (c v₀ : ℝ) where
  d₁ : ℕ
  d₂ : ℕ
  dim₁ : (d₁:ℝ) ≤ c*n
  dim₂ : (d₂:ℝ) ≤ c*n
  M : Type
  N : Type
  finiteM : Fintype M
  finiteN : Fintype N
  p : M → ℝ
  q : N → ℝ
  isPMFp : @IsPMF M finiteM p
  isPMFq : @IsPMF N finiteN q
  posp : ∀ m, 0 < p m
  U : M → GaussianVector (Fin d₁)
  Z : N → GaussianVector (Fin d₂)
  H : Matrix (Fin d₁) (Fin d₂) ℝ
  matrixNorm : ‖H‖ ≤ c
  boundU : @BilinearVectorBounds M (Fin d₁) finiteM inferInstance p U
    (c*n) ((logScale n)^5) ((n:ℝ)^(3/4:ℝ))
  boundZ : @BilinearVectorBounds N (Fin d₂) finiteN inferInstance q Z
    (c*n) ((logScale n)^5) ((n:ℝ)^(3/4:ℝ))
  momentBound : @expect (M × N) (@instFintypeProd M N finiteM finiteN) (prodDist p q)
    (fun z => (⟪matrixImage H (Z z.2),U z.1⟫_ℝ / Real.sqrt n)^2) ≤ v₀

attribute [instance] FiniteBilinearExperiment.finiteM FiniteBilinearExperiment.finiteN

namespace FiniteBilinearExperiment

variable {n : ℕ} {c v₀ : ℝ}

def statistic (E : FiniteBilinearExperiment n c v₀) (m : E.M × E.N) : ℝ :=
  ⟪matrixImage E.H (E.Z m.2),E.U m.1⟫_ℝ / Real.sqrt n

def secondMoment (E : FiniteBilinearExperiment n c v₀) : ℝ :=
  expect (prodDist E.p E.q) (fun m => (E.statistic m)^2)

def error (E : FiniteBilinearExperiment n c v₀) : ℝ :=
  ‖expectComplex (prodDist E.p E.q) (fun m => cf (E.statistic m)) -
    Complex.exp (-(E.secondMoment:ℂ)/2)‖

theorem error_bounds (E : FiniteBilinearExperiment n c v₀) : 0 ≤ E.error ∧ E.error ≤ 2 := by
  have hpq := E.isPMFp.prodDist E.isPMFq
  have hv : 0 ≤ E.secondMoment := expect_nonneg hpq.nonneg (fun _ => sq_nonneg _)
  have hs : ‖expectComplex (prodDist E.p E.q) (fun m => cf (E.statistic m))‖ ≤ 1 :=
    (norm_expectComplex_le hpq _).trans_eq (by simp [norm_cf,expect_const hpq])
  have hg : ‖Complex.exp (-(E.secondMoment:ℂ)/2)‖ ≤ 1 := by
    have he : gaussianCF E.secondMoment = Complex.exp (-(E.secondMoment:ℂ)/2) := by
      unfold gaussianCF
      congr 1
      push_cast
      ring
    rw [← he]
    exact gaussianCF_norm_le hv
  exact ⟨norm_nonneg _,(norm_sub_le _ _).trans (by linarith only [hs,hg])⟩

private theorem zero_bounds (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    BilinearVectorBounds (uniformPMF Unit) (fun _ => (0 : GaussianVector (Fin 0)))
      (c*n) ((logScale n)^5) ((n:ℝ)^(3/4:ℝ)) := by
  have hμ : IsPMF (uniformPMF Unit) := uniformPMF_isPMF
  refine ⟨fun i => Fin.elim0 i, ?_, ?_, ?_⟩
  · intro _
    simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  · intro w
    simp only [inner_zero_right,expect_const hμ]
    exact Real.exp_le_exp.mpr
      (mul_nonneg (pow_nonneg (zero_le_one.trans (logScale_ge_one n)) _) (sq_nonneg _))
  · intro Q _
    simp only [InfoTheory.variance,expect_const hμ,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (quadFrobSq_nonneg _)

private def zero (n : ℕ) {c v₀ : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v₀) :
    FiniteBilinearExperiment n c v₀ where
  d₁ := 0
  d₂ := 0
  dim₁ := by positivity
  dim₂ := by positivity
  M := Unit
  N := Unit
  finiteM := inferInstance
  finiteN := inferInstance
  p := uniformPMF Unit
  q := uniformPMF Unit
  isPMFp := uniformPMF_isPMF
  isPMFq := uniformPMF_isPMF
  posp := fun m => by
    unfold uniformPMF
    norm_num [Fintype.card_unique]
  U := fun _ => 0
  Z := fun _ => 0
  H := 0
  matrixNorm := by simpa using hc
  boundU := zero_bounds n hc
  boundZ := zero_bounds n hc
  momentBound := by
    have hμ : IsPMF (prodDist (uniformPMF Unit) (uniformPMF Unit)) :=
      uniformPMF_isPMF.prodDist uniformPMF_isPMF
    simpa [inner_zero_right,expect_const hμ] using hv

private theorem zero_error (n : ℕ) {c v₀ : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v₀) :
    (zero n hc hv).error = 0 := by
  let μ := prodDist (uniformPMF Unit) (uniformPMF Unit)
  have hμ : IsPMF μ := uniformPMF_isPMF.prodDist uniformPMF_isPMF
  have he : expectComplex μ (fun _ => 1) = 1 := by
    unfold expectComplex
    simp only [mul_one,← Complex.ofReal_sum,hμ.sum_eq_one,Complex.ofReal_one]
  let E := zero n hc hv
  have hz (z : Unit × Unit) : E.statistic z = 0 := by
    change ⟪matrixImage (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : GaussianVector (Fin 0)),
      (0 : GaussianVector (Fin 0))⟫_ℝ / Real.sqrt n = 0
    rw [inner_zero_right,zero_div]
  change ‖expectComplex μ (fun z => cf (E.statistic z)) -
    Complex.exp (-(expect μ (fun z => (E.statistic z)^2):ℂ)/2)‖ = 0
  simp [hz,cf,expect_const hμ,he]

private theorem covariance (E : FiniteBilinearExperiment n c v₀) (w : GaussianVector (Fin E.d₂)) :
    InfoTheory.variance E.q (fun m => ⟪w,E.Z m⟫_ℝ) ≤ 2*(logScale n)^5*‖w‖^2 := by
  have hb : 0 ≤ (logScale n)^5 := pow_nonneg (zero_le_one.trans (logScale_ge_one n)) _
  have hmean : expect E.q (fun m => ⟪w,E.Z m⟫_ℝ) = 0 := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
    rw [expect_sum]
    have hE (i : Fin E.d₂) : expect E.q (fun m => E.Z m i * w i) = 0 := by
      simp_rw [mul_comm _ (w i),expect_const_mul,E.boundZ.centered,mul_zero]
    simp only [hE,sum_const_zero]
  have hmgf (t : ℝ) := E.boundZ.mgf (t • w)
  simp only [real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hmgf
  have h := finite_variance_le_of_mgf E.isPMFq (fun m => ⟪w,E.Z m⟫_ℝ)
    (mul_nonneg hb (sq_nonneg ‖w‖)) hmean
    (fun t => (hmgf t).trans_eq (by congr 1; ring))
  exact h.trans_eq (by ring)

/-- A common error bound for all finite bilinear forms in Lemma 9.
The logarithmic coefficient is floored at one for small blocklengths. -/
theorem uniform_error
    (comp : VanHandelGaussianComparison.{0,0}) (hua : HuaGaussianDensityCoupling.{0,0})
    (tr : CaffarelliGaussianTransport.{0}) (conc : GaussianLipschitzConcentration.{0})
    (chen : ChenGaussianCumulantBound.{0})
    (c v₀ : ℝ) (hc : 1 ≤ c) (hv : 0 ≤ v₀) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 ≤ δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ n (E : FiniteBilinearExperiment n c v₀), E.error ≤ δ n := by
  have hc₀ := zero_le_one.trans hc
  have hc' := zero_lt_one.trans_le hc
  have hConv (g : ∀ n, Option (FiniteBilinearExperiment n c v₀)) :
      Tendsto (fun n => (g n).elim 0 (fun E => E.error)) atTop (𝓝 0) := by
    let F (n : ℕ) := (g n).getD (zero n hc₀ hv)
    have hGauss (n : ℕ) (Q : Matrix (Fin (F n).d₁) (Fin (F n).d₁) ℝ) (hQ : Q.IsSymm) :
        Var[quadEval Q; stdGaussian (GaussianVector (Fin (F n).d₁))] = 2*quadFrobSq Q := by
      simpa using stdGaussian_quadratic_variance Q hQ 1
    have hD (n : ℕ) : (Fintype.card (Fin (F n).d₁):ℝ) ≤ c*n := by
      simpa using (F n).dim₁
    have H := rectangular_bilinear_sequence_limit
      (M := fun n => (F n).M) (N := fun n => (F n).N)
      (D := fun n => Fin (F n).d₁) (D₂ := fun n => Fin (F n).d₂) comp hua tr conc chen hGauss
      (fun n => (F n).p) (fun n => (F n).q) (fun n => (F n).isPMFp)
      (fun n => (F n).isPMFq) (fun n => (F n).posp)
      (fun n => (F n).U) (fun n => (F n).Z) (fun n => (F n).H)
      c c c 1 1 1 v₀ hc hc₀ hc' (by norm_num) (by norm_num) (by norm_num)
      (fun n => (F n).matrixNorm) hD
      (fun n => by simpa only [one_mul] using (F n).boundU)
      (fun n => by simpa only [one_mul] using (F n).boundZ)
      (fun n => by simpa only [one_mul] using (F n).covariance)
      (fun n => (F n).momentBound)
    have ht : Tendsto (fun n => (F n).error) atTop (𝓝 0) := by
      simpa only [error,secondMoment,statistic] using H
    refine ht.congr (fun n => ?_)
    dsimp only [F]
    cases h : g n with
    | none => simp [zero_error]
    | some E => rfl
  obtain ⟨δ,hδ,hE⟩ := uniform_error_majorant (fun _ (E : FiniteBilinearExperiment _ c v₀) => E.error)
    2 (by norm_num) (fun _ E => E.error_bounds) hConv
  refine ⟨δ,fun n => ?_,hδ,hE⟩
  simpa only [zero_error] using hE n (zero n hc₀ hv)

end FiniteBilinearExperiment
end
end DMMAC
