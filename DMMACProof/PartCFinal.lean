import DMMACProof.PartAFinal
import DMMACProof.PartCCellSelectionFinish
import DMMACProof.PartCTestingSelected

/-! Compose the Part C arguments with the retained codes and partitions from Part A. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory Filter Topology
open Finset hiding expect
open Classical
open scoped InnerProductSpace
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
  {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- The averaged characteristic-function assertion of Lemma 10 on every
eligible retained sequence and its good partitions. -/
def PartBCharacteristicLimit (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    (α : Set.Ioc (0:ℝ) 1) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : Prop :=
  ∀ KH KΦ : ℝ, 0 ≤ KH → 0 ≤ KΦ →
  ∀ (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second)),
    (∀ᶠ k in atTop,
      CodebookPartitionBounds (k+1) (fun i : (r k).first => (c.code k).enc₁ i.val)
        (rectInput₁ (c.code k) (r k).first) (codeScore₁ W (c.code k) (r k).first (r k).second)
        KH KΦ (P k) ∧
      CodebookPartitionBounds (k+1) (fun i : (r k).second => (c.code k).enc₂ i.val)
        (rectInput₂ (c.code k) (r k).second) (codeScore₂ W (c.code k) (r k).first (r k).second)
        KH KΦ (S k)) →
    ∀ u : ActiveDensitySpace, Tendsto (fun k =>
      expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
        (retainedPairTags (P k) (S k))) (fun l =>
        ‖expectComplex (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) l)
          (fun z => cf ⟪partCCellJN W (c.code k) (P k) (S k) l z,u⟫_ℝ) -
            charFun (multivariateGaussian 0 (dispersion W p₁ p₂)) u‖)) atTop (𝓝 0)

private theorem partitions_from_eventual {KH KΦ : ℝ} (c : OptimalCodeSequence W ε α)
    (r : RectangleSequence c)
    (h : ∀ᶠ k in atTop, RetainedPartitionPair W (c.code k) (r k).first (r k).second KH KΦ) :
    ∃ (P : ∀ k, Finpartition (univ : Finset (r k).first))
      (S : ∀ k, Finpartition (univ : Finset (r k).second)),
    ∀ᶠ k in atTop,
      CodebookPartitionBounds (k+1) (fun i : (r k).first => (c.code k).enc₁ i.val)
        (rectInput₁ (c.code k) (r k).first) (codeScore₁ W (c.code k) (r k).first (r k).second)
        KH KΦ (P k) ∧
      CodebookPartitionBounds (k+1) (fun i : (r k).second => (c.code k).enc₂ i.val)
        (rectInput₂ (c.code k) (r k).second) (codeScore₂ W (c.code k) (r k).first (r k).second)
        KH KΦ (S k) := by
  let P (k : ℕ) : Finpartition (univ : Finset (r k).first) :=
    if hk : RetainedPartitionPair W (c.code k) (r k).first (r k).second KH KΦ then
      Classical.choose hk else
      Finpartition.indiscrete (by
        let : Nonempty (r k).first := (r k).first_nonempty.coe_sort
        exact univ_nonempty.ne_empty)
  let S (k : ℕ) : Finpartition (univ : Finset (r k).second) :=
    if hk : RetainedPartitionPair W (c.code k) (r k).first (r k).second KH KΦ then
      Classical.choose (Classical.choose_spec hk) else
      Finpartition.indiscrete (by
        let : Nonempty (r k).second := (r k).second_nonempty.coe_sort
        exact univ_nonempty.ne_empty)
  refine ⟨P,S, h.mono ?_⟩
  intro k hk
  simp only [P,S,dif_pos hk]
  exact ⟨(Classical.choose_spec (Classical.choose_spec hk)).1,
    (Classical.choose_spec (Classical.choose_spec hk)).2.1⟩

/-- The converse for all weights from the identified Gaussian assertion of Part B and the three
explicit literature parameters already used by Part A. -/
theorem converse_of_gaussian_limit (hW : ∀ x y, 0 < W.transition x y)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hOpt : IsUniqueProductMaximizer W α s₁ s₂)
    (hGap : positiveGap W s₁ s₂) (hRank : outputRankCondition W s₁ s₂)
    (inner : ScarlettLocalInnerBound W ε) (tan : TanDiscrepancySelection)
    (subGauss : VershyninSubgaussian.{0})
    (hcf : PartBCharacteristicLimit W ε α s₁ s₂) : converseUpper W ε α s₁ s₂ := by
  obtain ⟨KH,KΦ,hKH,hKΦ,c,r,_,_,_,_,hevent⟩ :=
    partA W α ε hW hOpt hGap hRank inner tan subGauss
  obtain ⟨P,S,hgood⟩ := partitions_from_eventual c r hevent
  let ν : ProbabilityMeasure ActiveDensitySpace := ⟨multivariateGaussian 0 (dispersion W s₁ s₂),inferInstance⟩
  have hs := exists_cell_pair_with_weak_limit hW c r P S KH KΦ ν hgood (hcf KH KΦ hKH hKΦ c r P S hgood)
  exact converseUpper_of_selected_cells hW s₁ s₂ c r P S hs

/-- The strict-weight instance, as used in Parts A--C. -/
theorem partC_of_gaussian_limit (_hα : α.1 < 1) (hW : ∀ x y, 0 < W.transition x y)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hOpt : IsUniqueProductMaximizer W α s₁ s₂)
    (hGap : positiveGap W s₁ s₂) (hRank : outputRankCondition W s₁ s₂)
    (inner : ScarlettLocalInnerBound W ε) (tan : TanDiscrepancySelection)
    (subGauss : VershyninSubgaussian.{0})
    (hcf : PartBCharacteristicLimit W ε α s₁ s₂) : converseUpper W ε α s₁ s₂ :=
  converse_of_gaussian_limit hW hOpt hGap hRank inner tan subGauss hcf

end
end DMMAC
