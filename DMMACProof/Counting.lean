import InfoTheoryLib.Network.MACCode

/-! Finite counting bounds for the DM-MAC model. -/

namespace DMMAC

open Finset InfoTheory
open scoped BigOperators

variable {X₁ X₂ Y : Type*} [Fintype Y]
variable {M₁ M₂ n : ℕ}

/-- Each output word decodes to just one message pair. Since its channel
probability for that pair is at most one, the total (unnormalized) probability
of correct decoding over all message pairs is at most the number of words. -/
private theorem sum_success_le_card
    {W : X₁ × X₂ → Y → ℝ} (hW : IsChannel W) (c : MACCode M₁ M₂ n X₁ X₂ Y) :
    ∑ ij : Fin M₁ × Fin M₂, (1 - c.condErrProb W ij.1 ij.2) ≤
      (Fintype.card (Fin n → Y) : ℝ) := by
  classical
  let good (ij : Fin M₁ × Fin M₂) (y : Fin n → Y) : ℝ :=
    if c.dec y = ij then channelExt W n (c.input ij.1 ij.2) y else 0
  have complement (ij : Fin M₁ × Fin M₂) :
      1 - c.condErrProb W ij.1 ij.2 = ∑ y, good ij y := by
    rw [← ((hW.ext n) (c.input ij.1 ij.2)).sum_eq_one, MACCode.condErrProb,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    rcases ij with ⟨i, j⟩
    by_cases h : c.dec y = (i, j) <;> simp [good, h]
  have one_word (y : Fin n → Y) : ∑ ij, good ij y ≤ 1 := by
    simpa [good] using ((hW.ext n) (c.input (c.dec y).1 (c.dec y).2)).le_one y
  calc
    _ = ∑ ij, ∑ y, good ij y := sum_congr rfl fun ij _ => complement ij
    _ = ∑ y, ∑ ij, good ij y := sum_comm
    _ ≤ ∑ _y : Fin n → Y, (1 : ℝ) := sum_le_sum fun y _ => one_word y
    _ = _ := by simp

/-- A fixed error tolerance strictly below one therefore bounds the product
of the two message sizes, even when the encoders are not injective. -/
theorem card_mul_one_sub_le
    {W : X₁ × X₂ → Y → ℝ} (hW : IsChannel W) (c : MACCode M₁ M₂ n X₁ X₂ Y)
    (h₁ : 0 < M₁) (h₂ : 0 < M₂) {ε : ℝ} (he : c.avgErrProb W ≤ ε) :
    (1 - ε) * ((M₁ : ℝ) * (M₂ : ℝ)) ≤ (Fintype.card (Fin n → Y) : ℝ) := by
  have hpos : 0 < (M₁ : ℝ) * (M₂ : ℝ) := by positivity
  have he' : (∑ i, ∑ j, c.condErrProb W i j) ≤ ε * ((M₁ : ℝ) * M₂) :=
    (div_le_iff₀ hpos).mp he
  have hsplit :
      ∑ ij : Fin M₁ × Fin M₂, (1 - c.condErrProb W ij.1 ij.2) =
        (M₁ : ℝ) * M₂ - ∑ i, ∑ j, c.condErrProb W i j := by
    rw [sum_sub_distrib]
    simp [Fintype.sum_prod_type, nsmul_eq_mul]
  have hsum := sum_success_le_card hW c
  rw [hsplit] at hsum
  calc
    _ = (M₁ : ℝ) * M₂ - ε * ((M₁ : ℝ) * M₂) := by ring
    _ ≤ (M₁ : ℝ) * M₂ - ∑ i, ∑ j, c.condErrProb W i j := sub_le_sub_left he' _
    _ ≤ _ := hsum

/-- With one message for each user the decoder is always correct. -/
theorem exists_oneMessageCode [Nonempty X₁] [Nonempty X₂]
    (W : X₁ × X₂ → Y → ℝ) (n : ℕ) :
    ∃ c : MACCode 1 1 n X₁ X₂ Y, c.avgErrProb W = 0 := by
  classical
  let c : MACCode 1 1 n X₁ X₂ Y :=
    { enc₁ := fun _ _ => Classical.choice inferInstance
      enc₂ := fun _ _ => Classical.choice inferInstance
      dec := fun _ => (0, 0) }
  refine ⟨c, ?_⟩
  have h (i j : Fin 1) : c.condErrProb W i j = 0 := by
    have hd (y : Fin n → Y) : c.dec y = (i, j) := Subsingleton.elim _ _
    simp [MACCode.condErrProb, hd]
  simp [MACCode.avgErrProb, h]

end DMMAC
