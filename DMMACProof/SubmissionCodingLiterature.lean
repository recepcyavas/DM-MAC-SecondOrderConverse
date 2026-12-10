import DMMACProof.ScarlettSumFace
import DMMACProof.RectangleSelection

/-! Published finite-alphabet coding inputs used by the v9.0.4 submission.
The predicates retain the source hypotheses at each use. -/
namespace DMMAC.Literature

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- Scarlett, Martinez and Guillén i Fàbregas, IEEE TIT 61 (2015), 157–172,
Theorem 1, (20), at β = 0, constant time sharing and active coordinates 1 and 12.
The local rate region uses Definition 1 of the source. -/
axiom scarlettLocal (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1) :
  ScarlettLocalInnerBound W ε

/-- The single-active-sum case, (21) of the same paper. -/
axiom scarlettSumFace (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1) :
  ScarlettSumFaceInnerBound W ε

/-- V. Y. F. Tan, arXiv:2609.18013v1, Proposition 10(i).
The ceiling in the logarithmic loss is part of the stated bound. -/
axiom tanSelection : TanDiscrepancySelection

end DMMAC.Literature

namespace DMMAC.Submission
open Filter Asymptotics Topology
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- Theorem 1 under the standing optimizer assumption in Section II-B of v9.0.4. -/
theorem weightedSumRate_secondOrder_achievability (W : Channel X₁ X₂ Y) (α : Set.Ioc (0:ℝ) 1)
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (hp : IsUniqueProductMaximizer W α p₁ p₂)
    (hgap : positiveGap W p₁ p₂) (ε : Set.Ioo (0:ℝ) 1) :
    ∃ r : ℕ → ℝ, r =o[atTop] sqrtBlock ∧ ∀ᶠ k in atTop,
      blockLengthReal k * weightedCapacity W α +
        sqrtBlock k * gaussianCoefficient (dispersion W p₁ p₂) ε α + r k ≤
        cStar W ⟨k+1, Nat.succ_pos k⟩ ε α :=
  secondOrder_achievability W ε α hp hgap (Literature.scarlettLocal W ε)

/-- Proposition 3. Apply the published finite-table selection to the success
probabilities of this particular code. The rectangle contains the size,
success-probability and product-test estimates. -/
theorem exists_retained_rectangle (W : Channel X₁ X₂ Y) {n M₁ M₂ : ℕ}
    (c : Code X₁ X₂ Y n M₁ M₂) {ε η : ℝ} (hc : IsCode W ε c)
    (hη₀ : 0 < η) (hη₁ : η < 1) : Nonempty (SelectedRectangle W c ε η) :=
  rectangular_subcode_of_tan W c hc hη₀ hη₁ Literature.tanSelection

end DMMAC.Submission

