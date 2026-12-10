import DMMACProof.PartCTestingSelected
import DMMACProof.PartCCellSelectionFinish

/-! Compose Part C from the averaged characteristic-function limit of Part B. -/
namespace DMMAC

open InfoTheory MeasureTheory ProbabilityTheory Filter Topology
open Finset hiding expect
open scoped RealInnerProductSpace InnerProductSpace
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
  {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- The Part C implication for the actual retained code law. The only
limit input is the characteristic-function conclusion of Lemma 10. -/
theorem partC_converseUpper
    (_hα : α.1 < 1) (hW : ∀ xy y, 0 < W.transition xy y)
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    (KH KΦ : ℝ)
    (hb : ∀ᶠ k in atTop,
      CodebookPartitionBounds (k+1) (fun i : (r k).first => (c.code k).enc₁ i.val)
        (rectInput₁ (c.code k) (r k).first) (codeScore₁ W (c.code k) (r k).first (r k).second)
        KH KΦ (P k) ∧
      CodebookPartitionBounds (k+1) (fun i : (r k).second => (c.code k).enc₂ i.val)
        (rectInput₂ (c.code k) (r k).second) (codeScore₂ W (c.code k) (r k).first (r k).second)
        KH KΦ (S k))
    (hcf : ∀ u, Tendsto (fun k =>
      expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
        (retainedPairTags (P k) (S k))) (fun l =>
        ‖expectComplex (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) l)
          (fun z => cf ⟪partCCellJN W (c.code k) (P k) (S k) l z,u⟫_ℝ) -
            charFun (multivariateGaussian 0 (dispersion W p₁ p₂)) u‖)) atTop (𝓝 0)) :
    converseUpper W ε α p₁ p₂ := by
  exact converseUpper_of_selected_cells hW p₁ p₂ c r P S
    (exists_cell_pair_with_weak_limit hW c r P S KH KΦ ⟨multivariateGaussian 0 (dispersion W p₁ p₂), inferInstance⟩ hb hcf)

end
end DMMAC
