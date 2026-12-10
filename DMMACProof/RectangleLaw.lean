import DMMACProof.Model

/-! Uniform means on retained message rectangles, with the original decoder. -/
namespace DMMAC

open Finset InfoTheory
open scoped BigOperators

noncomputable section

/-- Uniform mean of a table on a message rectangle. Nonemptiness of the sides
is part of the selection theorem. -/
def rectMean {I J : Type*} (A : Finset I) (B : Finset J) (f : I → J → ℝ) : ℝ :=
  (∑ i ∈ A, ∑ j ∈ B, f i j) / ((A.card : ℝ) * B.card)

/-- The rectangle mean is the expectation under independent uniform messages. -/
theorem rectMean_subtype {I J : Type*} (A : Finset I) (B : Finset J) (f : I → J → ℝ) :
    rectMean A B f = ∑ i : A, ∑ j : B, (uniformPMF A i * uniformPMF B j) * f i.val j.val := by
  classical
  simp only [rectMean, uniformPMF, Fintype.card_coe, ← mul_sum, Finset.sum_coe_sort]
  rw [Finset.sum_coe_sort A (fun i => ∑ j ∈ B, f i j)]
  ring

/-- The common per-user logarithmic loss from Tan, Proposition 10(i). -/
def rectLoss (η : ℝ) : ℝ := (⌈3 / η⌉₊ : ℝ) * Real.log (3 / η)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

/-- Conditional success given a message pair, tested by the original decoder. -/
def pairSuccess (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) (i : Fin M₁) (j : Fin M₂) : ℝ :=
  ∑ y, if c.dec y = (i,j) then W.blockLaw (c.enc₁ i) (c.enc₂ j) y else 0

/-- When the original decoder returns a removed pair it never contributes to success. -/
def rectSuccess (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) : ℝ := rectMean A B (pairSuccess W c)

theorem pairSuccess_eq_one_sub_error (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (i : Fin M₁) (j : Fin M₂) : pairSuccess W c i j = 1 - c.condErrProb W.transition i j := by
  classical
  have h := (W.blockLaw_isPMF (c.enc₁ i) (c.enc₂ j)).sum_eq_one
  rw [← h, InfoTheory.MACCode.condErrProb, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : c.dec y = (i,j) <;> simp [hy, Channel.blockLaw, InfoTheory.MACCode.input]

theorem rectSuccess_univ (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (h₁ : 0 < M₁) (h₂ : 0 < M₂) :
    rectSuccess W c univ univ = 1 - c.avgErrProb W.transition := by
  classical
  simp only [rectSuccess, rectMean, pairSuccess_eq_one_sub_error, sum_sub_distrib, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one, InfoTheory.MACCode.avgErrProb]
  have h₁' : (M₁ : ℝ) ≠ 0 := by exact_mod_cast h₁.ne'
  have h₂' : (M₂ : ℝ) ≠ 0 := by exact_mod_cast h₂.ne'
  field_simp

/-- Comparison (v6.8, rectangular subcode): posterior mean of a bounded
product under correct decoding versus its mean for the retained messages. -/
def rectProductTestBound (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (η : ℝ) : Prop :=
  ∀ (f : Fin M₁ → ℝ) (g : Fin M₂ → ℝ), (∀ i ∈ A, |f i| ≤ 1) → (∀ j ∈ B, |g j| ≤ 1) →
    |rectMean A B (fun i j => (f i*g j) * pairSuccess W c i j) / rectSuccess W c A B -
      rectMean A B (fun i j => f i*g j)| ≤ 4*η / rectSuccess W c A B

end
end DMMAC
