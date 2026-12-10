import DMMACProof.RetainedObservation

/-! Remove success conditioning from a bounded statistic of one user's message. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

theorem retained_single_user_test (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} {η U : ℝ}
    (ht : rectProductTestBound W c A B η) (hU : 0 < U) :
    let μ := retainedJoint W c A B
    let S := retainedSuccess c A B
    ((∀ f : A → ℝ, (∀ m, |f m| ≤ U) →
      |eventMean μ S (fun z => f z.1.1) - expect μ (fun z => f z.1.1)| ≤
        U*(4*η / rectSuccess W c A B)) ∧
     (∀ g : B → ℝ, (∀ m, |g m| ≤ U) →
      |eventMean μ S (fun z => g z.1.2) - expect μ (fun z => g z.1.2)| ≤
        U*(4*η / rectSuccess W c A B))) := by
  intro μ S
  have scale (f : RectangleObservation A B Y n → ℝ) :
      |eventMean μ S f - expect μ f| =
        U * |eventMean μ S (fun z => f z/U) - expect μ (fun z => f z/U)| := by
    have hf : (fun z => f z / U) = fun z => U⁻¹ * f z := by
      funext z
      rw [div_eq_inv_mul]
    rw [hf,expect_const_mul]
    have hE : eventMean μ S (fun z => U⁻¹ * f z) = U⁻¹ * eventMean μ S f := by
      rw [← expect_eventLaw,expect_const_mul,expect_eventLaw]
    rw [hE,← mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr hU.le),← mul_assoc,mul_inv_cancel₀ hU.ne',one_mul]
  have normBound (x : ℝ) (hx : |x| ≤ U) : |x/U| ≤ 1 := by
    rw [abs_div,abs_of_pos hU]
    exact (div_le_one hU).2 hx
  constructor
  · intro f hf
    rw [scale]
    apply mul_le_mul_of_nonneg_left _ hU.le
    simpa only [mul_one] using retained_product_test W c ht (fun m => f m/U) (fun _ => 1)
      (fun m => normBound _ (hf m)) (fun _ => by simp)
  · intro g hg
    rw [scale]
    apply mul_le_mul_of_nonneg_left _ hU.le
    simpa only [one_mul] using retained_product_test W c ht (fun _ => 1) (fun m => g m/U)
      (fun _ => by simp) (fun m => normBound _ (hg m))

end
end DMMAC
