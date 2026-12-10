import DMMACProof.Pentagon
import InfoTheoryLib.Networking.AsyncMAC

/-! Attainment of the single-product maximum in Section II-B, equation (9). -/

namespace DMMAC

open InfoTheory

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- Continuity on the entire product of the two probability simplices,
including distributions with vanishing coordinates. -/
theorem continuousOn_productObjective (W : Channel X₁ X₂ Y) (α : ℝ) :
    ContinuousOn (fun p : (X₁ → ℝ) × (X₂ → ℝ) => productObjective W α p.1 p.2)
      {p | IsPMF p.1 ∧ IsPMF p.2} :=
  (continuousOn_const.mul (continuousOn_macInfo₁ W.stochastic)).add
    (continuousOn_const.mul (continuousOn_macInfo₁₂ W.stochastic))

/-- There is a pair of product marginals maximizing the single-use objective.
This existence statement does not presume uniqueness of the optimizer. -/
theorem exists_maximizing_product (W : Channel X₁ X₂ Y) (α : ℝ) :
    ∃ p₁ p₂, IsPMF p₁ ∧ IsPMF p₂ ∧ ∀ q₁ q₂, IsPMF q₁ → IsPMF q₂ →
      productObjective W α q₁ q₂ ≤ productObjective W α p₁ p₂ := by
  let K : Set ((X₁ → ℝ) × (X₂ → ℝ)) := {p | IsPMF p.1 ∧ IsPMF p.2}
  have compact : IsCompact K := isCompact_setOf_isPMF.prod isCompact_setOf_isPMF
  have nonempty : K.Nonempty :=
    ⟨(uniformPMF X₁, uniformPMF X₂), uniformPMF_isPMF, uniformPMF_isPMF⟩
  obtain ⟨p, hp, hmax⟩ :=
    compact.exists_isMaxOn nonempty (continuousOn_productObjective W α)
  exact ⟨p.1, p.2, hp.1, hp.2, fun q₁ q₂ h₁ h₂ => isMaxOn_iff.mp hmax (q₁, q₂) ⟨h₁, h₂⟩⟩

end DMMAC
