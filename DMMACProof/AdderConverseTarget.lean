import DMMACProof.GeneralizedAdder
import DMMACProof.ConverseTarget

/-! The exact expansion in Theorem 3, with the three-row model and its hypotheses. -/
namespace DMMAC

open InfoTheory Filter Asymptotics

variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- The statement of Theorem 3, including all admissible positive weights
and all error probabilities strictly between zero and one. -/
def generalizedAdderExpansionStatement (T : Fin 3 → Y → ℝ) (hT : IsChannel T)
    (α : Set.Ioc (0 : ℝ) 1) (p₁ p₂ : Bool → ℝ) : Prop :=
  AdderRowRank T →
  IsUniqueProductMaximizer (adderMAC T hT) α p₁ p₂ →
  FullSupport p₁ → FullSupport p₂ →
  ∀ ε : Set.Ioo (0 : ℝ) 1,
    (fun k : ℕ => cStar (adderMAC T hT) ⟨k+1,Nat.succ_pos k⟩ ε α -
      blockLengthReal k * weightedCapacity (adderMAC T hT) α -
      sqrtBlock k * gaussianCoefficient (dispersion (adderMAC T hT) p₁ p₂) ε α) =o[atTop] sqrtBlock

end DMMAC
