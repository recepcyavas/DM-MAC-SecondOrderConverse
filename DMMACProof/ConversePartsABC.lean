import DMMACProof.PartBFinal
import DMMACProof.PartBUniformCellBilinear

/-! Compose Parts A, B and C of the positive-channel converse. -/
namespace DMMAC

universe u v
variable {X₁ X₂ : Type u} {Y : Type v} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
  {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- Lemma 10, with the Appendix C inputs stated explicitly. -/
theorem cell_characteristic_gaussian_limit
    (source : ScalarHansonWrightMGF.{v})
    (comp : VanHandelGaussianComparison.{u,0}) (hua : HuaGaussianDensityCoupling.{u,0})
    (tr : CaffarelliGaussianTransport.{u}) (conc : GaussianLipschitzConcentration.{u})
    (chen : ChenGaussianCumulantBound.{u})
    (hW : ∀ x y, 0 < W.transition x y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hOpt : IsUniqueProductMaximizer W α p₁ p₂) (hGap : positiveGap W p₁ p₂)
    (hRank : outputRankCondition W p₁ p₂) (hTwo : twoUseCondition W p₁ p₂)
    (inner : ScarlettLocalInnerBound W ε) :
    PartBCharacteristicLimit W ε α p₁ p₂ := by
  apply cell_characteristic_limit_of_bilinear_cutoff source hW hOpt hGap hRank hTwo inner
  intro KH KΦ _ _ c r P S hb direction V hV
  simpa only [cellBilinearError] using
    uniform_cell_interaction_gaussian_approximation comp hua tr conc chen hW c r P S direction hV.le hb

/-- The upper expansion of Theorem 2 for weights strictly between zero and one.
Each literature input is a theorem parameter at its point of use. -/
theorem converse_partsABC
    (inner : ScarlettLocalInnerBound W ε) (tan : TanDiscrepancySelection)
    (subGauss : VershyninSubgaussian.{0}) (source : ScalarHansonWrightMGF.{v})
    (comp : VanHandelGaussianComparison.{u,0}) (hua : HuaGaussianDensityCoupling.{u,0})
    (tr : CaffarelliGaussianTransport.{u}) (conc : GaussianLipschitzConcentration.{u})
    (chen : ChenGaussianCumulantBound.{u})
    (hα : α.1 < 1) (hW : ∀ x y, 0 < W.transition x y)
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hOpt : IsUniqueProductMaximizer W α p₁ p₂) (hGap : positiveGap W p₁ p₂)
    (hRank : outputRankCondition W p₁ p₂) (hTwo : twoUseCondition W p₁ p₂) :
    converseUpper W ε α p₁ p₂ :=
  partC_of_gaussian_limit hα hW hOpt hGap hRank inner tan subGauss
    (cell_characteristic_gaussian_limit source comp hua tr conc chen hW hOpt hGap hRank hTwo inner)

end DMMAC

