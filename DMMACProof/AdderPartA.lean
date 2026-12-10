import DMMACProof.AdderCodebookMean
import DMMACProof.GeneralizedAdderStructure
import DMMACProof.SmoothedCodebookPartitions

/-! Retained rectangles and good partitions for Section V. -/
namespace DMMAC
open Filter Topology Asymptotics
open scoped BigOperators
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y]
variable {W : Channel Bool Bool Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- The conditional mean bound of Part A with the smoothed divergence scale,
uniform over all choices of the attaining codes and selected rectangles. -/
theorem adder_uniform_codebook_means
    (g : Y → ℝ) (hg : ∀ a b, (∑ y, W.transition (a,b) y*g y) = binaryValue a+binaryValue b)
    {s₁ s₂ : Bool → ℝ} (hs : IsUniqueProductMaximizer W α s₁ s₂) (hgap : positiveGap W s₁ s₂)
    (hf₁ : FullSupport s₁) (hf₂ : FullSupport s₂) (inner : ScarlettLocalInnerBound W ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop, ∀ (c : OptimalCodeSequence W ε α) (r : RectangleSequence c),
      let A := (r k).first
      let B := (r k).second
      let μ := retainedJoint W (c.code k) A B
      CodebookMeanBound.{0} μ (fun z => z.1.1) (fun z => (c.code k).enc₁ z.1.1.val)
        (rectInput₁ (c.code k) A) K (smoothedRectScale (k+1)) ∧
      CodebookMeanBound.{0} μ (fun z => z.1.2) (fun z => (c.code k).enc₂ z.1.2.val)
        (rectInput₂ (c.code k) B) K (smoothedRectScale (k+1)) := by
  obtain ⟨KD,hKD,hbudget⟩ := uniform_smoothed_divergence_and_deficit hs hgap hf₁ hf₂ inner
  let p₀ := 1-ε.1
  have hp₀ : 0 < p₀ := sub_pos.mpr ε.2.2
  let K := (2*(∑ y, (g y)^2))*(2*KD+56/p₀)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  filter_upwards [hbudget,selectionParam_eventually,eventually_ge_atTop 2] with k hdiv hη hlen
  intro c r
  let A := (r k).first
  let B := (r k).second
  have hn : 3 ≤ k+1 := by omega
  have hA : A.Nonempty := (r k).first_nonempty
  have hB : B.Nonempty := (r k).second_nonempty
  have hsize := (le_add_of_nonneg_right (rectDeficit_nonneg (W := W) (α := α)
    (c.code k) hA hB)).trans (hdiv c r)
  have htest := (congrArg (fun η => rectProductTestBound W (c.code k) A B η) hη).mp (r k).product_bound
  exact adder_codebook_mean_bounds W g hg (c.code k) hA hB hn hp₀ (r k).success_ge
    hKD (rectDelta_le_smoothedRectScale hn) hsize htest

/-- Part A of the generalized-adder proof, including the actual retained
partitions at the enlarged entropy and energy scales. -/
theorem adder_partA (T : Fin 3 → Y → ℝ) (hT : InfoTheory.IsChannel T) (hRank : AdderRowRank T)
    (α : Set.Ioc (0:ℝ) 1) (ε : Set.Ioo (0:ℝ) 1)
    {s₁ s₂ : Bool → ℝ} (hs : IsUniqueProductMaximizer (adderMAC T hT) α s₁ s₂)
    (hf₁ : FullSupport s₁) (hf₂ : FullSupport s₂)
    (inner : ScarlettLocalInnerBound (adderMAC T hT) ε)
    (tan : TanDiscrepancySelection) (source : VershyninSubgaussian.{0}) :
    let W := adderMAC T hT
    ∃ KH KΦ : ℝ, 0 ≤ KH ∧ 0 ≤ KΦ ∧
    ∃ (c : OptimalCodeSequence W ε α) (r : RectangleSequence c),
      ((fun k => Real.log (c.m₁ k)-Real.log (r k).first.card) =O[atTop]
        (fun k => sqrtBlock k/Real.log (blockLengthReal k))) ∧
      ((fun k => Real.log (c.m₂ k)-Real.log (r k).second.card) =O[atTop]
        (fun k => sqrtBlock k/Real.log (blockLengthReal k))) ∧
      ((fun k => rectOutputDivergence W (c.code k) (r k).first (r k).second +
        rectDeficit W α (c.code k) (r k).first (r k).second) =O[atTop] (fun k => smoothedRectScale (k+1))) ∧
      (∀ ρ : ℝ, 0 < ρ →
        (fun k => ((badPositions s₁ s₂ (rectInput₁ (c.code k) (r k).first)
          (rectInput₂ (c.code k) (r k).second) ρ).card : ℝ)) =O[atTop] (fun k => smoothedRectScale (k+1))) ∧
      ∀ᶠ k in atTop, SmoothedRetainedPartitionPair W (c.code k) (r k).first (r k).second s₁ s₂ KH KΦ := by
  intro W
  obtain ⟨g,_,hg,_⟩ := adder_readouts hT hRank
  have hgap := adder_positiveGap hT hRank hs.first_pmf hs.second_pmf hf₁ hf₂
  have hmean := adder_uniform_codebook_means g hg hs hgap hf₁ hf₂ inner
  obtain ⟨KH,KΦ,hKH,hKΦ,hpart⟩ := smoothed_codebook_partitions_of_mean_bounds hs.first_pmf hs.second_pmf
    hf₁ hf₂ source hmean
  obtain ⟨c⟩ := exists_optimalCodeSequence W ε α
  obtain ⟨r⟩ := exists_rectangleSequence c tan
  obtain ⟨KD,hKD,hdiv⟩ := uniform_smoothed_divergence_and_deficit hs hgap hf₁ hf₂ inner
  have hsize := rectangle_size_losses c r
  refine ⟨KH,KΦ,hKH,hKΦ,c,r,hsize.1,hsize.2,?_,?_,hpart.mono (fun _ h => h c r)⟩
  · refine isBigO_iff.2 ⟨KD,?_⟩
    filter_upwards [hdiv] with k hk
    have hD := rectOutputDivergence_nonneg_support W (c.code k) (r k).first (r k).second
      (r k).first_nonempty (r k).second_nonempty ((sub_pos.mpr ε.2.2).trans_le (r k).success_ge)
    have hS := rectDeficit_nonneg (W := W) (α := α) (c.code k)
      (r k).first_nonempty (r k).second_nonempty
    simp only [Real.norm_eq_abs,abs_of_nonneg (add_nonneg hD hS),abs_of_nonneg (smoothedRectScale_nonneg _)]
    exact hk c r
  · intro ρ hρ
    obtain ⟨K,hK,hcount⟩ := uniform_smoothed_bad_positions hs hgap hf₁ hf₂ inner ρ hρ
    refine isBigO_iff.2 ⟨K,?_⟩
    filter_upwards [hcount] with k hk
    have hcard : 0 ≤ ((badPositions s₁ s₂ (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card : ℝ) := Nat.cast_nonneg _
    simp only [Real.norm_eq_abs,abs_of_nonneg hcard,abs_of_nonneg (smoothedRectScale_nonneg _)]
    exact hk c r

end
end DMMAC

