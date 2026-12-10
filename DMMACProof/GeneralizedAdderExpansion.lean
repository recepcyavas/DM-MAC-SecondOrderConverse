import DMMACProof.AdderSmoothedLimit
import DMMACProof.AdderExampleCapacity

/-! Theorem 3 for the full-rank generalized binary adder, including its two examples. -/
namespace DMMAC
open InfoTheory Filter Topology Asymptotics
noncomputable section

universe v
variable {Y : Type v} [Fintype Y] [Nonempty Y]

/-- The generalized-adder converse and matching expansion. The literature
inputs are the ones already used for the two-input memoryless converse. -/
theorem generalizedAdder_secondOrder_expansion (T : Fin 3 → Y → ℝ) (hT : IsChannel T)
    (α : Set.Ioc (0:ℝ) 1) (p q : Bool → ℝ)
    (inner : ∀ ε, ScarlettLocalInnerBound (adderMAC T hT) ε)
    (tan : TanDiscrepancySelection) (subGauss : VershyninSubgaussian.{0})
    (source : ScalarHansonWrightMGF.{v})
    (comp : VanHandelGaussianComparison.{0,0}) (hua : HuaGaussianDensityCoupling.{0,0})
    (tr : CaffarelliGaussianTransport.{0}) (conc : GaussianLipschitzConcentration.{0})
    (chen : ChenGaussianCumulantBound.{0}) :
    generalizedAdderExpansionStatement T hT α p q := by
  intro hRank hOpt hp hq ε
  obtain ⟨g,f,hg,hf⟩ := adder_readouts hT hRank
  let rd : BinaryAdderReadouts (adderMAC T hT) :=
    ⟨g,f,fun a b => by simpa only [expect,mul_comm] using hg a b,
      fun a b => by simpa only [expect,mul_comm] using hf a b⟩
  have gap := adder_positiveGap hT hRank hOpt.first_pmf hOpt.second_pmf hp hq
  exact generalizedAdder_expansion_of_smoothed_cell_limit T hT α p q inner tan subGauss
    (fun e => adder_smoothed_cell_limit rd source comp hua tr conc chen hOpt gap hp hq (inner e))
    hRank hOpt hp hq ε

/-- The expansion for the uniform-noise example with its evaluated capacity. -/
theorem adderNoise_expansion (α : Set.Ioc (0:ℝ) 1) (ε : Set.Ioo (0:ℝ) 1)
    (inner : ∀ e, ScarlettLocalInnerBound adderNoiseChannel e)
    (tan : TanDiscrepancySelection) (subGauss : VershyninSubgaussian.{0})
    (source : ScalarHansonWrightMGF.{0})
    (comp : VanHandelGaussianComparison.{0,0}) (hua : HuaGaussianDensityCoupling.{0,0})
    (tr : CaffarelliGaussianTransport.{0}) (conc : GaussianLipschitzConcentration.{0})
    (chen : ChenGaussianCumulantBound.{0}) :
    (fun k : ℕ => cStar adderNoiseChannel ⟨k+1,Nat.succ_pos k⟩ ε α -
      blockLengthReal k * ((1-α.1)/2*Real.log 2 + α.1*(Real.log 4-3/4*Real.log 3)) -
      sqrtBlock k * gaussianCoefficient (dispersion adderNoiseChannel binaryUniform binaryUniform) ε α)
      =o[atTop] sqrtBlock := by
  rw [← adderNoise_capacity α]
  exact generalizedAdder_secondOrder_expansion adderNoiseRows adderNoiseRows_isChannel α binaryUniform binaryUniform
    inner tan subGauss source comp hua tr conc chen adderNoiseRows_rank (adderNoise_unique_optimizer α)
    adder_binaryUniform_fullSupport adder_binaryUniform_fullSupport ε

/-- The expansion for the erasure example includes the noiseless adder at zero erasure. -/
theorem adderErase_expansion (δ : Set.Ico (0:ℝ) 1) (α : Set.Ioc (0:ℝ) 1) (ε : Set.Ioo (0:ℝ) 1)
    (inner : ∀ e, ScarlettLocalInnerBound (adderEraseChannel δ) e)
    (tan : TanDiscrepancySelection) (subGauss : VershyninSubgaussian.{0})
    (source : ScalarHansonWrightMGF.{0})
    (comp : VanHandelGaussianComparison.{0,0}) (hua : HuaGaussianDensityCoupling.{0,0})
    (tr : CaffarelliGaussianTransport.{0}) (conc : GaussianLipschitzConcentration.{0})
    (chen : ChenGaussianCumulantBound.{0}) :
    (fun k : ℕ => cStar (adderEraseChannel δ) ⟨k+1,Nat.succ_pos k⟩ ε α -
      blockLengthReal k * ((1-δ.1)*(1+α.1/2)*Real.log 2) -
      sqrtBlock k * gaussianCoefficient (dispersion (adderEraseChannel δ) binaryUniform binaryUniform) ε α)
      =o[atTop] sqrtBlock := by
  rw [← adderErase_capacity δ α]
  exact generalizedAdder_secondOrder_expansion (adderEraseRows δ) (adderEraseRows_isChannel δ) α binaryUniform binaryUniform
    inner tan subGauss source comp hua tr conc chen (adderEraseRows_rank δ) (adderErase_unique_optimizer δ α)
    adder_binaryUniform_fullSupport adder_binaryUniform_fullSupport ε

end
end DMMAC
