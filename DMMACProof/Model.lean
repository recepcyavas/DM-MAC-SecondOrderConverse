import InfoTheoryLib.Network.MACCode

/-!
# The finite-blocklength two-user MAC model

Manuscript v6.8, Section II-A, from the product channel through Definition 2.
Messages and time positions are indexed by `Fin`, i.e. by zero-based labels.
-/

namespace DMMAC

open scoped BigOperators

/-- The transition probabilities of a DM-MAC on finite, nonempty alphabets.
Each row is a probability mass function. Entries may be zero. -/
structure Channel (X₁ X₂ Y : Type*) [Fintype X₁] [Fintype X₂] [Fintype Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y] where
  transition : X₁ × X₂ → Y → ℝ
  stochastic : InfoTheory.IsChannel transition

/-- Two deterministic encoders and a joint decoder, before imposing an error requirement. -/
abbrev Code (X₁ X₂ Y : Type*) (n M₁ M₂ : ℕ) :=
  InfoTheory.MACCode M₁ M₂ n X₁ X₂ Y

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
variable {n M₁ M₂ : ℕ}

/-- Equation (1), the law of the output word given the two input words. -/
noncomputable def Channel.blockLaw (W : Channel X₁ X₂ Y)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y : Fin n → Y) : ℝ :=
  InfoTheory.channelExt W.transition n (InfoTheory.zipSeq x₁ x₂) y

theorem Channel.blockLaw_eq_prod (W : Channel X₁ X₂ Y)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y : Fin n → Y) :
    W.blockLaw x₁ x₂ y = ∏ t, W.transition (x₁ t, x₂ t) (y t) := rfl

theorem Channel.blockLaw_isPMF (W : Channel X₁ X₂ Y)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) :
    InfoTheory.IsPMF (W.blockLaw x₁ x₂) :=
  W.stochastic.ext n (InfoTheory.zipSeq x₁ x₂)

/-- Joint mass of the message pair (i,j) and output word y when the messages
are uniform and independent. Positivity of both sizes follows from Definition 1. -/
noncomputable def jointMass (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (i : Fin M₁) (j : Fin M₂) (y : Fin n → Y) : ℝ :=
  W.blockLaw (c.enc₁ i) (c.enc₂ j) y / ((M₁ : ℝ) * (M₂ : ℝ))

theorem jointMass_nonneg (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (i : Fin M₁) (j : Fin M₂) (y : Fin n → Y) : 0 ≤ jointMass W c i j y :=
  div_nonneg ((W.blockLaw_isPMF (c.enc₁ i) (c.enc₂ j)).nonneg y) (by positivity)

theorem jointMass_messageMarginal (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (i : Fin M₁) (j : Fin M₂) :
    ∑ y, jointMass W c i j y = (1 / (M₁ : ℝ)) * (1 / (M₂ : ℝ)) := by
  simp only [jointMass, ← Finset.sum_div]
  rw [(W.blockLaw_isPMF (c.enc₁ i) (c.enc₂ j)).sum_eq_one]
  simp [div_eq_mul_inv, mul_comm]

theorem jointMass_total (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (h₁ : 0 < M₁) (h₂ : 0 < M₂) :
    ∑ i, ∑ j, ∑ y, jointMass W c i j y = 1 := by
  have h₁' : (M₁ : ℝ) ≠ 0 := by exact_mod_cast h₁.ne'
  have h₂' : (M₂ : ℝ) ≠ 0 := by exact_mod_cast h₂.ne'
  simp only [jointMass_messageMarginal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The library's average error equals the joint mass of all decoding errors. -/
theorem avgErrProb_eq_joint_error (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) :
    c.avgErrProb W.transition = ∑ i, ∑ j, ∑ y,
      (if c.dec y ≠ (i, j) then jointMass W c i j y else 0) := by
  classical
  simp only [InfoTheory.MACCode.avgErrProb, InfoTheory.MACCode.condErrProb,
    Finset.sum_div, jointMass, Channel.blockLaw, InfoTheory.MACCode.input]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> simp

/-- Definition 1. The allowed error is strictly between zero and one.
The realized average error may equal zero or the allowed error. -/
structure IsCode (W : Channel X₁ X₂ Y) (ε : ℝ) (c : Code X₁ X₂ Y n M₁ M₂) : Prop where
  blocklength_pos : 0 < n
  first_size_pos : 0 < M₁
  second_size_pos : 0 < M₂
  error_pos : 0 < ε
  error_lt_one : ε < 1
  error_le : c.avgErrProb W.transition ≤ ε

/-- Natural logarithms of message sizes, with the second user's logarithm weighted by α. -/
noncomputable def weightedLogSize (α : ℝ) (M₁ M₂ : ℕ) : ℝ :=
  Real.log (M₁ : ℝ) + α * Real.log (M₂ : ℝ)

/-- The values over which the paper takes its fixed-blocklength maximum. -/
def achievableValues (W : Channel X₁ X₂ Y) (n : ℕ) (ε α : ℝ) : Set ℝ :=
  {r | ∃ (M₁ M₂ : ℕ) (c : Code X₁ X₂ Y n M₁ M₂),
    IsCode W ε c ∧ r = weightedLogSize α M₁ M₂}

end DMMAC
