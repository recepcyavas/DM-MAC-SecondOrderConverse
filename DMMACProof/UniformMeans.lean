import DMMACProof.CenteredMeans
import DMMACProof.UniformRectangle

/-! The constants and the lower cutoff in Lemma 3 can be taken before all
choices of the sequence of optimal codes, rectangles and labels. -/
namespace DMMAC
open InfoTheory Filter
noncomputable section
universe v

theorem CodebookMeanBound.mono {Ω M X : Type*} [Fintype Ω] [Fintype X] {n : ℕ}
    {μ : Ω → ℝ} (hμ : IsPMF μ) {message : Ω → M} {word : Ω → Fin n → X}
    {marginal : Fin n → X → ℝ} {a b Δ : ℝ} (h : CodebookMeanBound.{v} μ message word marginal a Δ)
    (hab : a ≤ b) (hΔ : 0 ≤ Δ) : CodebookMeanBound.{v} μ message word marginal b Δ := by
  intro Γ _ f
  exact (h Γ f).trans (mul_le_mul_of_nonneg_right hab (add_nonneg hΔ (entropyRV_nonneg hμ _)))

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
variable {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- A common constant in (74) for both users and all label alphabets and maps,
even if the code and the selected rectangle are allowed to vary with n. -/
theorem uniform_retained_conditional_means
    (hW : ∀ x y, 0 < W.transition x y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hs : IsUniqueProductMaximizer W α p₁ p₂) (hg : positiveGap W p₁ p₂)
    (hr : outputRankCondition W p₁ p₂) (inner : ScarlettLocalInnerBound W ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop, ∀ (c : OptimalCodeSequence W ε α) (r : RectangleSequence c),
      let A := (r k).first
      let B := (r k).second
      let μ := retainedJoint W (c.code k) A B
      CodebookMeanBound.{v} μ (fun z => z.1.1) (fun z => (c.code k).enc₁ z.1.1.val)
        (rectInput₁ (c.code k) A) K (rectDelta (k+1)) ∧
      CodebookMeanBound.{v} μ (fun z => z.1.2) (fun z => (c.code k).enc₂ z.1.2.val)
        (rectInput₂ (c.code k) B) K (rectDelta (k+1)) := by
  let P := fun (e : RectangleExperiment W ε α) (k : ℕ) (K : ℝ) =>
    let A := (e.2 k).first
    let B := (e.2 k).second
    let μ := retainedJoint W (e.1.code k) A B
    CodebookMeanBound.{v} μ (fun z => z.1.1) (fun z => (e.1.code k).enc₁ z.1.1.val)
      (rectInput₁ (e.1.code k) A) K (rectDelta (k+1)) ∧
    CodebookMeanBound.{v} μ (fun z => z.1.2) (fun z => (e.1.code k).enc₂ z.1.2.val)
      (rectInput₂ (e.1.code k) B) K (rectDelta (k+1))
  apply uniform_rectangle_bound P _ (fun _ _ _ => Iff.rfl)
    (fun e => retained_conditional_means e.1 e.2 hW hs hg hr inner)
  intro e k a b hab h
  have hμ := retainedJoint_isPMF W (e.1.code k) (e.2 k).first_nonempty (e.2 k).second_nonempty
  have hΔ : 0 ≤ rectDelta (k+1) := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  exact ⟨h.1.mono hμ hab hΔ, h.2.mono hμ hab hΔ⟩

end
end DMMAC
