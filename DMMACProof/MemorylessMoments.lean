import InfoTheoryLib.StateChannel.Basic
import InfoTheoryLib.Typicality.Conditional

/-! Finite-product identities for the output noise in Section III-A, Lemma 1. -/
namespace DMMAC

open InfoTheory Finset
open scoped BigOperators
noncomputable section

variable {Y M : Type*} [Fintype Y] [Fintype M] {n : ℕ}

/-- Expectation under a joint distribution, evaluated first at fixed message. -/
theorem finite_joint_expect (p : M → ℝ) (K : M → Y → ℝ) (f : M × Y → ℝ) :
    InfoTheory.expect (jointOf p K) f = InfoTheory.expect p (fun m => InfoTheory.expect (K m) (fun y => f (m,y))) := by
  simp only [InfoTheory.expect, Fintype.sum_prod_type, jointOf, sum_mul]
  exact sum_congr rfl fun m _ => sum_congr rfl fun y _ => by ring

theorem bounded_expect_abs {p : Y → ℝ} (hp : IsPMF p) {f : Y → ℝ}
    (hf : ∀ y, |f y| ≤ 1) : |InfoTheory.expect p f| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · rw [← expect_const hp (-1)]
    exact expect_mono hp.nonneg fun y => (abs_le.mp (hf y)).1
  · rw [← expect_const hp 1]
    exact expect_mono hp.nonneg fun y => (abs_le.mp (hf y)).2

/-- Subtract the one-letter mean at each position of a product output law. -/
def wordResidual (P f : Fin n → Y → ℝ) (y : Fin n → Y) : ℝ :=
  ∑ t, (f t (y t) - InfoTheory.expect (P t) (f t))

theorem wordResidual_mean {P : Fin n → Y → ℝ} (hP : ∀ i, IsPMF (P i)) (f : Fin n → Y → ℝ) :
    InfoTheory.expect (prodPMF P) (wordResidual P f) = 0 := by
  unfold wordResidual
  rw [expect_sum]
  apply sum_eq_zero
  intro t _
  let u := fun y => f t y - InfoTheory.expect (P t) (f t)
  change (∑ y, u (y t) * prodPMF P y) = 0
  calc
    _ = ∑ y, prodPMF P y * u (y t) := by simp_rw [mul_comm]
    _ = ∑ b, P t b * u b := sum_prodPMF_mul_eval hP t u
    _ = InfoTheory.expect (P t) u := by simp [InfoTheory.expect, mul_comm]
    _ = 0 := by simp [u, expect_sub, expect_const (hP t)]

/-- Given both messages, independence across channel uses makes the second moment
of the sum of centered observations the sum of their variances. The boundedness
assumption is on the observations before centering. -/
theorem wordResidual_secondMoment_le {P : Fin n → Y → ℝ} (hP : ∀ i, IsPMF (P i))
    (f : Fin n → Y → ℝ) (hf : ∀ i y, |f i y| ≤ 1) :
    InfoTheory.expect (prodPMF P) (fun y => (wordResidual P f y)^2) ≤ n := by
  classical
  let u (i : Fin n) (b : Y) := f i b - InfoTheory.expect (P i) (f i)
  have h0 (i : Fin n) : ∑ b, P i b * u i b = 0 := by
    calc
      _ = InfoTheory.expect (P i) (u i) := by simp [InfoTheory.expect, mul_comm]
      _ = 0 := by simp [u, expect_sub, expect_const (hP i)]
  have h1 (i : Fin n) : ∑ b, P i b * (u i b * u i b) ≤ 1 := by
    have hsq : InfoTheory.expect (P i) (fun b => (f i b)^2) ≤ 1 := by
      rw [← expect_const (hP i) 1]
      apply expect_mono (hP i).nonneg
      intro b
      have ha := abs_le.mp (hf i b)
      nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ f i b + 1 by linarith [ha.1])]
    have hv := InfoTheory.variance_eq (hP i) (f i)
    have he : ∑ b, P i b * (u i b * u i b) = InfoTheory.variance (P i) (f i) := by
      unfold InfoTheory.variance InfoTheory.expect
      apply sum_congr rfl
      intro b _
      dsimp [u, InfoTheory.expect]
      ring
    rw [he, hv]
    linarith [sq_nonneg (InfoTheory.expect (P i) (f i))]
  have hexp : InfoTheory.expect (prodPMF P) (fun y => (wordResidual P f y)^2) =
      ∑ i, ∑ j, (∑ y : Fin n → Y, (∏ t, P t (y t)) * (u i (y i) * u j (y j))) := by
    unfold InfoTheory.expect wordResidual prodPMF
    change (∑ y : Fin n → Y, (∑ i, u i (y i))^2 * ∏ t, P t (y t)) = _
    simp_rw [sq, sum_mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl fun y _ => by ring
  rw [hexp]
  calc
    _ = ∑ i, ∑ b, P i b * (u i b * u i b) := by
      apply sum_congr rfl
      intro i _
      simp_rw [sum_prod_mul_apply_mul_apply hP]
      rw [sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji, h0]
      · simp
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => h1 i
    _ = n := by simp

end
end DMMAC
