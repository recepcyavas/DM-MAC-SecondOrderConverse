import DMMACProof.SubmissionCodingLiterature
import DMMACProof.SubmissionConverseOptimality
import DMMACProof.GaussianSumCoefficient
import DMMACProof.SubmissionConverseLiterature
import DMMACProof.SubmissionCellIntegral

/-! # Theorem 2 and Corollary 1 of manuscript v9.0.4 -/

namespace DMMAC.Submission

open Asymptotics Filter Topology

universe u v

variable {X₁ X₂ : Type u} {Y : Type v} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- Section III, Parts A–D. Strictly positive transitions, the unique maximizing
product law, the gap, the stacked rank and two-use identifiability imply the
upper expansion throughout `0 < α ≤ 1`, at every fixed admissible error. -/
theorem weightedSumRate_secondOrder_converse (W : Channel X₁ X₂ Y) (α : Set.Ioc (0 : ℝ) 1)
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hW : ∀ x y, 0 < W.transition x y)
    (hOpt : IsUniqueProductMaximizer W α p₁ p₂) (hGap : positiveGap W p₁ p₂)
    (hRank : outputRankCondition W p₁ p₂) (hTwo : twoUseCondition W p₁ p₂)
    (ε : Set.Ioo (0 : ℝ) 1) : converseUpper W ε α p₁ p₂ :=
  DMMAC.Submission.CellIntegral.weightedSumRate_secondOrder_converse W α p₁ p₂ (Literature.scarlettLocal W)
    Literature.tanSelection Literature.vershyninSubgaussian Literature.scalarHansonWrightMGF
    Literature.vanHandelComparison Literature.huaDensityCoupling Literature.caffarelliTransport
    Literature.gaussianLipschitzConcentration Literature.chenCumulants
    hW hOpt hGap hRank hTwo ε

/-- Corollary 1. The normalized remainder tends to zero. Index `k` denotes
the positive blocklength `n = k+1`, as in the definition of `converseUpper`. -/
theorem weightedSumRate_secondOrder_expansion (W : Channel X₁ X₂ Y) (α : Set.Ioc (0 : ℝ) 1)
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hW : ∀ x y, 0 < W.transition x y)
    (hOpt : IsUniqueProductMaximizer W α p₁ p₂) (hGap : positiveGap W p₁ p₂)
    (hRank : outputRankCondition W p₁ p₂) (hTwo : twoUseCondition W p₁ p₂)
    (ε : Set.Ioo (0 : ℝ) 1) :
    (fun k : ℕ => cStar W ⟨k+1, Nat.succ_pos k⟩ ε α -
      blockLengthReal k * weightedCapacity W α -
      sqrtBlock k * gaussianCoefficient (dispersion W p₁ p₂) ε α) =o[atTop] sqrtBlock :=
  expansion_of_upper W ε α hOpt hGap (Literature.scarlettLocal W ε)
    (weightedSumRate_secondOrder_converse W α hW hOpt hGap hRank hTwo ε)

/-- Equation (B1) of v9.0.4, including zero variance and boundary maximizers. -/
theorem sumCoefficient (W : Channel X₁ X₂ Y) (α : Set.Ioc (0:ℝ) 1)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hOpt : IsUniqueProductMaximizer W α p q)
    (hα : α.1 = 1) (ε : Set.Ioo (0:ℝ) 1) :
    gaussianCoefficient (dispersion W p q) ε α =
      -Real.sqrt (InfoTheory.variance (InfoTheory.macJoint p q W.transition)
        (fun z => infoDensity W p q z 1)) * normalTailInv ε := by
  rw [gaussianCoefficient_eq_sum _ (dispersion_posSemidef W hOpt.first_pmf hOpt.second_pmf) ε α hα,
    sumDispersionAtOptimizer W α hOpt hα]

/-- Equation (alpha_one). The capacity remainder at unit weight is little-o
of the square root of the blocklength, with the ordinary sum-rate variance. -/
theorem sumRateExpansion (W : Channel X₁ X₂ Y) (α : Set.Ioc (0 : ℝ) 1)
    {p : X₁ → ℝ} {q : X₂ → ℝ}
    (hW : ∀ x y, 0 < W.transition x y)
    (hOpt : IsUniqueProductMaximizer W α p q) (hGap : positiveGap W p q)
    (hRank : outputRankCondition W p q) (hTwo : twoUseCondition W p q)
    (hα : α.1 = 1) (ε : Set.Ioo (0 : ℝ) 1) :
    (fun k : ℕ => cStar W ⟨k+1, Nat.succ_pos k⟩ ε α -
      blockLengthReal k * weightedCapacity W α -
      sqrtBlock k * (-Real.sqrt (InfoTheory.variance (InfoTheory.macJoint p q W.transition)
        (fun z => infoDensity W p q z 1)) * normalTailInv ε)) =o[atTop] sqrtBlock := by
  simpa only [sumCoefficient W α hOpt hα ε] using weightedSumRate_secondOrder_expansion W α hW hOpt hGap hRank hTwo ε

end DMMAC.Submission

