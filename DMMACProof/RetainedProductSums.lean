import DMMACProof.RetainedObservation

/-! Transfer sums of functions that factor over the two retained messages. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

theorem retained_test_scaled (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} {η : ℝ} (ht : rectProductTestBound W c A B η)
    (f : A → ℝ) (g : B → ℝ) {D E : ℝ} (hD : 0 < D) (hE : 0 < E)
    (hf : ∀ a, |f a| ≤ D) (hg : ∀ b, |g b| ≤ E) :
    let μ := retainedJoint W c A B
    |eventMean μ (retainedSuccess c A B) (fun z => f z.1.1*g z.1.2) -
      expect μ (fun z => f z.1.1*g z.1.2)| ≤
      D*E*(4*η/rectSuccess W c A B) := by
  intro μ
  let f' a := f a / D
  let g' b := g b / E
  have hfa (a : A) : |f' a| ≤ 1 := by
    rw [abs_div,abs_of_pos hD,div_le_iff₀ hD,one_mul]
    exact hf a
  have hgb (b : B) : |g' b| ≤ 1 := by
    rw [abs_div,abs_of_pos hE,div_le_iff₀ hE,one_mul]
    exact hg b
  have h := retained_product_test W c ht f' g' hfa hgb
  have he : (fun z : RectangleObservation A B Y n => f z.1.1*g z.1.2) =
      fun z => (D*E)*(f' z.1.1*g' z.1.2) := by
    funext z
    dsimp [f',g']
    field_simp <;> ring
  rw [he,← expect_eventLaw,expect_const_mul,expect_const_mul,← mul_sub,abs_mul,
    abs_of_pos (mul_pos hD hE),expect_eventLaw]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg hD.le hE.le)

theorem retained_test_sum (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} {η : ℝ} (ht : rectProductTestBound W c A B η)
    {I : Type*} [Fintype I] (f : I → A → ℝ) (g : I → B → ℝ) {D E : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hf : ∀ i a, |f i a| ≤ D) (hg : ∀ i b, |g i b| ≤ E) :
    let μ := retainedJoint W c A B
    |eventMean μ (retainedSuccess c A B) (fun z => ∑ i, f i z.1.1*g i z.1.2) -
      expect μ (fun z => ∑ i, f i z.1.1*g i z.1.2)| ≤
      (Fintype.card I:ℝ)*(D*E*(4*η/rectSuccess W c A B)) := by
  intro μ
  rw [← expect_eventLaw,expect_sum,expect_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ i, |expect (eventLaw μ (retainedSuccess c A B)) (fun z => f i z.1.1*g i z.1.2) -
        expect μ (fun z => f i z.1.1*g i z.1.2)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, D*E*(4*η/rectSuccess W c A B) := by
      apply sum_le_sum
      intro i _
      rw [expect_eventLaw]
      exact retained_test_scaled W c ht (f i) (g i) hD hE (hf i) (hg i)
    _ = _ := by simp [nsmul_eq_mul]

end
end DMMAC
