import DMMACProof.QuadraticPotential
import DMMACProof.ProductVariance

/-! Directional and trace identities for a covariance under a finite probability law. -/
namespace DMMAC
open InfoTheory QCalc
open Finset hiding expect
open scoped BigOperators InnerProductSpace
noncomputable section
variable {Ω D : Type*} [Fintype Ω] [Fintype D]

def meanVec (p : Ω → ℝ) (V : Ω → EuclideanSpace ℝ D) : EuclideanSpace ℝ D :=
  WithLp.toLp 2 fun i => expect p (fun x => V x i)

private def expectL (p : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun := expect p
  map_add' := expect_add p
  map_smul' c f := expect_const_mul p f c

theorem expect_innerVec (p : Ω → ℝ) (V : Ω → EuclideanSpace ℝ D) (v : EuclideanSpace ℝ D) :
    expect p (fun a => ⟪v,V a⟫_ℝ) = ⟪v,meanVec p V⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, meanVec]
  rw [expect_sum]
  apply sum_congr rfl
  intro i _
  simp only [mul_comm _ (v i)]
  exact expect_const_mul _ _ _

/-- The centered second moment equals the Frobenius pairing with the covariance. -/
theorem expect_quad_centered {p : Ω → ℝ} (hp : IsPMF p) (V : Ω → EuclideanSpace ℝ D)
    (Q : Matrix D D ℝ) :
    expect p (fun a => quadEval Q (V a - meanVec p V)) =
      quadPair Q (finiteCovariance p (fun a i => V a i)) := by
  unfold quadEval
  change expectL p _ = _
  rw [lin_pair]
  congr 1
  ext i j
  let f := fun a => V a i
  let g := fun a => V a j
  have he := lin_centered_mul (expectL p) (expect_const hp) f g (expect p f) (expect p g)
  change expect p (fun a => (f a - expect p f) * (g a - expect p g)) =
    expect p (fun a => f a * g a) - expect p f * expect p g
  change expect p (fun a => (f a - expect p f) * (g a - expect p g)) =
    expect p (fun a => f a*g a) - expect p g * expect p f -
    expect p f * expect p g + expect p f * expect p g at he
  rw [he]
  ring

theorem quadEval_finiteCovariance {p : Ω → ℝ} (hp : IsPMF p) (V : Ω → EuclideanSpace ℝ D)
    (v : EuclideanSpace ℝ D) :
    quadEval (finiteCovariance p (fun a i => V a i)) v = variance p (fun a => ⟪v,V a⟫_ℝ) := by
  rw [variance, expect_innerVec]
  simp_rw [← inner_sub_right]
  simp_rw [← quadEval_outer]
  rw [expect_quad_centered hp, quadEval, quadPair_comm]

theorem quadFrobSq_finiteCovariance_le {p : Ω → ℝ} (hp : IsPMF p)
    (V : Ω → EuclideanSpace ℝ D) {b : ℝ} (hb : 0 ≤ b)
    (hcap : ∀ v, variance p (fun a => ⟪v,V a⟫_ℝ) ≤ b*‖v‖^2) :
    quadFrobSq (finiteCovariance p (fun a i => V a i)) ≤ b * expect p (fun a => ‖V a‖^2) := by
  let K := finiteCovariance p (fun a i => V a i)
  let R := fun a => V a - meanVec p V
  have hcen : expect p (fun a => ‖R a‖^2) ≤ expect p (fun a => ‖V a‖^2) := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [expect_sum,expect_sum]
    apply sum_le_sum
    intro i _
    change variance p (fun a => V a i) ≤ _
    rw [variance_eq hp]
    exact sub_le_self _ (sq_nonneg _)
  calc
    quadFrobSq K = expect p (fun a => quadEval K (R a)) :=
      (expect_quad_centered hp V K).trans (quadPair_self K) |>.symm
    _ ≤ expect p (fun a => b*‖R a‖^2) := expect_mono hp.nonneg fun a =>
      (quadEval_finiteCovariance hp V (R a)).trans_le (hcap _)
    _ = b * expect p (fun a => ‖R a‖^2) := expect_const_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hcen hb

end
end DMMAC
