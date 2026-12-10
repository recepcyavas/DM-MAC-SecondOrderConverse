import DMMACProof.AdderCubicCell
import DMMACProof.CovarianceColumnEnergy
import DMMACProof.CubicRestrictedRows

/-! The conditional mean lower bound for the selected three-position test. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {M I : Type*} [Fintype M] [Fintype I]

theorem two_row_expect (p : M → ℝ) (c : M → ℝ)
    (X Z : M → I → ℝ) (k l : I → ℝ) :
    expect p (fun m => c m*(∑ s, k s*X m s)*(∑ t, l t*Z m t)) =
      ∑ s, ∑ t, (k s*l t)*expect p (fun m => c m*X m s*Z m t) := by
  simp_rw [mul_sum, sum_mul, expect_sum]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  have he : (fun m => c m*(k s*X m s)*(l t*Z m t)) =
    fun m => (k s*l t)*(c m*X m s*Z m t) := by
    funext m
    ring
  rw [he,expect_const_mul]

set_option maxHeartbeats 1000000 in
theorem two_row_expect_abs_le {p : M → ℝ} (hp : IsPMF p) (c : M → ℝ)
    (X : M → I → ℝ) (k l : I → ℝ) {β a b : ℝ}
    (hβ : 0 ≤ β) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ m, |c m| ≤ 1)
    (hX : ∀ v : I → ℝ, expect p (fun m => (∑ s, v s*X m s)^2) ≤ β*∑ s, (v s)^2)
    (hk : ∑ s, (k s)^2 ≤ a^2) (hl : ∑ t, (l t)^2 ≤ b^2) :
    |∑ s, ∑ t, (k s*l t)*expect p (fun m => c m*X m s*X m t)| ≤ β*a*b := by
  rw [← two_row_expect p c X X k l]
  let f := fun m => ∑ s, k s*X m s
  let g := fun m => ∑ t, l t*X m t
  have hF : expect p (fun m => (c m*f m)^2) ≤ β*a^2 := by
    calc
      _ ≤ expect p (fun m => (f m)^2) := by
        apply expect_mono hp.nonneg
        intro m
        have hm : (c m)^2 ≤ 1 := by
          simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (hc m)
        rw [mul_pow]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (sq_nonneg (f m))
      _ ≤ _ := (hX k).trans (mul_le_mul_of_nonneg_left hk hβ)
  have hG : expect p (fun m => (g m)^2) ≤ β*b^2 :=
    (hX l).trans (mul_le_mul_of_nonneg_left hl hβ)
  have h := expect_cauchy_sq p hp.nonneg (fun m => c m*f m) g
  have h2 := h.trans (mul_le_mul hF hG
    (expect_nonneg hp.nonneg (fun _ => sq_nonneg _)) (by positivity))
  have he : β*a^2*(β*b^2) = (β*a*b)^2 := by ring
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ β*a*b)).1
  simpa only [sq_abs,he] using h2

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {W : Channel Bool Bool Y} {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

/-- Averaging the uncentered anchor under the retained output marginal. -/
theorem adderCellAnchor_reference_mean (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (t : Fin n)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    expect (outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)) (adderCellAnchorRaw r c J t) =
      -(adderCellProb₁ c J t)^2-adderCellOffset c (B := B) J t := by
  let p := rectInput₁ c A t
  let q := rectInput₂ c B t
  let a := adderCellProb₁ c J t
  let F := adderCellAnchorRaw r c J t
  have hf (x z : Bool) : expect (W.transition (x,z)) F =
      binaryValue x*binaryValue z-a*(binaryValue x+binaryValue z) := by
    change expect (W.transition (x,z)) (fun y => r.productReadout y-a*r.sumReadout y) = _
    rw [expect_sub,expect_const_mul,r.productMean,r.sumMean]
  have hmix : expect (outputLaw W p q) F =
      ∑ x, ∑ z, (p x*q z)*expect (W.transition (x,z)) F := by
    simp only [expect,outputLaw_eq_sum,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    exact sum_congr rfl fun y _ => by ring
  have h₁ := (rectInput₁_isPMF c A hA t).sum_eq_one
  have h₂ := (rectInput₂_isPMF c B hB t).sum_eq_one
  change (∑ x, p x) = 1 at h₁
  change (∑ x, q x) = 1 at h₂
  rw [Fintype.sum_bool] at h₁ h₂
  have hp : p false = 1-p true := by linarith
  have hq : q false = 1-q true := by linarith
  rw [hmix]
  simp_rw [hf]
  change (∑ x, ∑ z, p x*q z*(binaryValue x*binaryValue z-a*(binaryValue x+binaryValue z))) =
    -a^2-(a-p true)*(q true-a)
  simp [Fintype.sum_bool,binaryValue,hp,hq] <;> ring

theorem adderCellAnchor_centered (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (t : Fin n) (y : Y)
    (hA : A.Nonempty) (hB : B.Nonempty) :
    adderCellAnchorRaw r c J t y -
      expect (outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)) (adderCellAnchorRaw r c J t) =
      r.anchor (adderCellProb₁ c J t) (adderCellOffset c (B := B) J t) y := by
  rw [adderCellAnchor_reference_mean r c J t hA hB]
  unfold adderCellAnchorRaw BinaryAdderReadouts.anchor
  ring

end
end DMMAC
