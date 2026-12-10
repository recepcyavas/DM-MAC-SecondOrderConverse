import DMMACProof.OffDiagonalInteraction
import DMMACProof.CovarianceColumnEnergy

/-! The mean off-diagonal error in the variance of the bilinear term. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {L T X Y : Type*} [Fintype L] [Fintype T] [Fintype X] [Fintype Y] [DecidableEq T]

/-- This finite estimate yields the off-diagonal error bound in Lemma 10
once both averaged input covariance energies are sublinear. -/
theorem interaction_offdiag_mean_error {p : L → ℝ} (hp : IsPMF p)
    (H : T → X → Y → ℝ) (K₁ : L → T × T → X × X → ℝ) (K₂ : L → T × T → Y × Y → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (hH : ∀ t a c, |H t a c| ≤ b) :
    let A (l : L) (t : T × T) (a : X × X) := if t.1=t.2 then 0 else K₁ l t a
    let B (l : L) (t : T × T) (a : Y × Y) := if t.1=t.2 then 0 else K₂ l t a
    let F₁ (l : L) := ∑ t, ∑ a, (A l t a)^2
    let F₂ (l : L) := ∑ t, ∑ a, (B l t a)^2
    let E (l : L) := ∑ t : T × T, ∑ a : X × X, ∑ c : Y × Y,
      (H t.1 a.1 c.1 * H t.2 a.2 c.2) * (A l t a * B l t c)
    expect p (fun l => |E l|) ≤
      b^2 * Real.sqrt ((Fintype.card (X × X):ℝ)*Fintype.card (Y × Y)) *
        Real.sqrt (expect p F₁ * expect p F₂) := by
  intro A B F₁ F₂ E
  let d : ℝ := (Fintype.card (Y × Y):ℝ) * Fintype.card (X × X)
  let c := b^2*Real.sqrt d
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hF1 (l : L) : 0 ≤ F₁ l := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hF2 (l : L) : 0 ≤ F₂ l := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hpt (l : L) : |E l| ≤ c*(Real.sqrt (F₁ l)*Real.sqrt (F₂ l)) := by
    let D := ∑ t, ∑ a, ∑ y, |A l t a| * |B l t y|
    have hs : |E l| ≤ b^2*D := by
      unfold E
      refine (abs_sum_le_sum_abs _ _).trans ?_
      unfold D
      simp only [mul_sum]
      apply sum_le_sum
      intro t _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro a _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro y _
      simp only [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      rw [pow_two]
      exact mul_le_mul (hH _ _ _) (hH _ _ _) (abs_nonneg _) hb
    have hD : D ≤ Real.sqrt (d*F₁ l*F₂ l) := Real.le_sqrt_of_sq_le (covariance_cross_sum_bound (A l) (B l))
    exact hs.trans ((mul_le_mul_of_nonneg_left hD (sq_nonneg _)).trans_eq (by
      have hd : 0 ≤ d := by dsimp [d]; positivity
      rw [Real.sqrt_mul (mul_nonneg hd (hF1 l)),Real.sqrt_mul hd]
      dsimp [c]
      ring))
  have hcs := expect_cauchy_sq p hp.nonneg (fun l => Real.sqrt (F₁ l)) (fun l => Real.sqrt (F₂ l))
  simp_rw [Real.sq_sqrt (hF1 _), Real.sq_sqrt (hF2 _)] at hcs
  have h := (expect_mono hp.nonneg hpt).trans_eq (expect_const_mul ..)
  have h' := h.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hcs) hc)
  dsimp [c,d] at h'
  convert h' using 3
  ring

end
end DMMAC
