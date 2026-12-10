import DMMACProof.ConversePartsABC

/-! Theorem 2 of manuscript v6.8, including the unit-weight endpoint of Part D. -/
namespace DMMAC

universe u v
variable {X₁ X₂ : Type u} {Y : Type v} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- Theorem 2 with the literature inputs used in its proof stated explicitly.
The conclusion is the fixed manuscript statement, for all allowed weights
and all error probabilities strictly between zero and one. -/
theorem weightedSumRate_secondOrder_converse (W : Channel X₁ X₂ Y) (α : Set.Ioc (0 : ℝ) 1)
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (inner : ∀ ε, ScarlettLocalInnerBound W ε)
    (tan : TanDiscrepancySelection) (subGauss : VershyninSubgaussian.{0})
    (source : ScalarHansonWrightMGF.{v})
    (comp : VanHandelGaussianComparison.{u,0}) (hua : HuaGaussianDensityCoupling.{u,0})
    (tr : CaffarelliGaussianTransport.{u}) (conc : GaussianLipschitzConcentration.{u})
    (chen : ChenGaussianCumulantBound.{u}) :
    weightedSumConverseStatement W α p₁ p₂ := by
  intro hW hOpt hGap hRank hTwo ε
  exact converse_of_gaussian_limit hW hOpt hGap hRank (inner ε) tan subGauss
    (cell_characteristic_gaussian_limit source comp hua tr conc chen hW hOpt hGap hRank hTwo (inner ε))

end DMMAC
