import DMMACProof.UniformMeans

/-! Integration of Proposition 3 and the first three Part A lemmas. -/
namespace DMMAC
open Filter Topology Asymptotics
noncomputable section
universe v
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- From a finite channel and the two stated literature inputs, select the
optimizing codes and the actual rectangles used in the rest of Part A. -/
theorem converse_opening (W : Channel X₁ X₂ Y) (α : Set.Ioc (0:ℝ) 1) (ε : Set.Ioo (0:ℝ) 1)
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (hW : ∀ x y, 0 < W.transition x y)
    (hs : IsUniqueProductMaximizer W α p₁ p₂) (hg : positiveGap W p₁ p₂)
    (hr : outputRankCondition W p₁ p₂) (inner : ScarlettLocalInnerBound W ε)
    (tan : TanDiscrepancySelection) :
    ∃ (c : OptimalCodeSequence W ε α) (r : RectangleSequence c),
      ((fun k => Real.log (c.m₁ k) - Real.log (r k).first.card) =O[atTop]
        (fun k => sqrtBlock k / Real.log (blockLengthReal k))) ∧
      ((fun k => Real.log (c.m₂ k) - Real.log (r k).second.card) =O[atTop]
        (fun k => sqrtBlock k / Real.log (blockLengthReal k))) ∧
      ((fun k => rectOutputDivergence W (c.code k) (r k).first (r k).second +
         rectDeficit W α (c.code k) (r k).first (r k).second) =O[atTop] (fun k => rectDelta (k+1))) ∧
      (∀ ρ : ℝ, 0 < ρ →
        (fun k => ((badPositions p₁ p₂ (rectInput₁ (c.code k) (r k).first)
          (rectInput₂ (c.code k) (r k).second) ρ).card : ℝ)) =O[atTop] (fun k => rectDelta (k+1))) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k : ℕ in atTop,
        let A := (r k).first
        let B := (r k).second
        let μ := retainedJoint W (c.code k) A B
        CodebookMeanBound.{v} μ (fun z => z.1.1) (fun z => (c.code k).enc₁ z.1.1.val)
          (rectInput₁ (c.code k) A) K (rectDelta (k+1)) ∧
        CodebookMeanBound.{v} μ (fun z => z.1.2) (fun z => (c.code k).enc₂ z.1.2.val)
          (rectInput₂ (c.code k) B) K (rectDelta (k+1)) := by
  obtain ⟨c⟩ := exists_optimalCodeSequence W ε α
  obtain ⟨r⟩ := exists_rectangleSequence c tan
  have hsize := rectangle_size_losses c r
  have hdiv := retained_divergence_and_bad_positions c r hW hs hg inner
  exact ⟨c,r,hsize.1,hsize.2,hdiv.1,hdiv.2,retained_conditional_means c r hW hs hg hr inner⟩

end
end DMMAC
