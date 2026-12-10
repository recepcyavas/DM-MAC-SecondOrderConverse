import DMMACProof.SubmissionAdderOptimizer
import DMMACProof.SubmissionAdderSmoothing
import DMMACProof.SubmissionCodingLiterature
import DMMACProof.SubmissionConverseLiterature
import DMMACProof.DependentSection
import DMMACProof.GeneralizedAdderExpansion

/-! Sections IV and V of v9.0.4. The declarations expose only the hypotheses
in the manuscript. The fixed positive blocklength is indexed by n = k+1. -/
namespace DMMAC.Submission
open InfoTheory Asymptotics Filter Topology Set
noncomputable section

/-- Proposition 4, including the failure of rank and two-use identifiability. -/
theorem dependentInputs_strict_secondOrder_gain (q : Ioo (0:ℝ) (1/2)) : dependentInputGainStatement q :=
  dependentMAC_secondOrder_gain q (Literature.scarlettSumFace (dependentMAC q).paired)

/-- Theorem 3, with every input and output hypothesis displayed in
`generalizedAdderExpansionStatement`. -/
theorem generalizedAdder_secondOrder_expansion {Y : Type*} [Fintype Y] [Nonempty Y]
    (T : Fin 3 → Y → ℝ) (hT : IsChannel T) (α : Ioc (0:ℝ) 1) (p q : Bool → ℝ) :
    generalizedAdderExpansionStatement T hT α p q :=
  DMMAC.generalizedAdder_secondOrder_expansion T hT α p q (Literature.scarlettLocal (adderMAC T hT))
    Literature.tanSelection Literature.vershyninSubgaussian Literature.scalarHansonWrightMGF
    Literature.vanHandelComparison Literature.huaDensityCoupling Literature.caffarelliTransport
    Literature.gaussianLipschitzConcentration Literature.chenCumulants

def adderExpansion {Y : Type*} [Fintype Y] [Nonempty Y] (W : Channel Bool Bool Y)
    (α : Ioc (0:ℝ) 1) (p q : Bool → ℝ) :=
  ∀ ε : Ioo (0:ℝ) 1,
    (fun k : ℕ => cStar W ⟨k+1,Nat.succ_pos k⟩ ε α -
      blockLengthReal k * weightedCapacity W α -
      sqrtBlock k * gaussianCoefficient (dispersion W p q) ε α) =o[atTop] sqrtBlock

/-- Proposition 5. In the second example the Bernoulli noise can have any
parameter strictly between zero and one. -/
theorem adderExamples_fullSupport_and_expansion (δ : Ico (0:ℝ) 1) (e : Ioo (0:ℝ) 1) (α : Ioc (0:ℝ) 1) :
    (IsUniqueProductMaximizer (adderEraseChannel δ) α binaryUniform binaryUniform ∧
      FullSupport binaryUniform ∧ adderExpansion (adderEraseChannel δ) α binaryUniform binaryUniform) ∧
    (∃ p q, IsUniqueProductMaximizer (bernoulliAdder e) α p q ∧ FullSupport p ∧ FullSupport q ∧
      adderExpansion (bernoulliAdder e) α p q) := by
  obtain ⟨p,q,hopt,hp,hq⟩ := bernoulliAdder_unique_optimizer e α
  have hu := adderErase_unique_optimizer δ α
  exact ⟨⟨hu,adder_binaryUniform_fullSupport,
    generalizedAdder_secondOrder_expansion _ (adderEraseRows_isChannel δ) α _ _ (adderEraseRows_rank δ) hu
      adder_binaryUniform_fullSupport adder_binaryUniform_fullSupport⟩,
    ⟨p,q,hopt,hp,hq,generalizedAdder_secondOrder_expansion _ (bernoulliAdderRows_channel e) α p q
      (bernoulliAdderRows_rank e) hopt hp hq⟩⟩

end
end DMMAC.Submission

