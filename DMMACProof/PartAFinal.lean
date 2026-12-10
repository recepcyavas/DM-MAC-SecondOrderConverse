import DMMACProof.GoodCodebookPartitions
import DMMACProof.RetainedPartitionLaw

/-! Lemma 4 on the two retained codebooks. Each partition is a function of
only one retained message. We also record the product law needed in Part B. -/
namespace DMMAC
open InfoTheory Filter Topology Asymptotics
open Finset hiding expect
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
variable {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- The two labels from (85)–(89), together with their independence under
the retained message law. Membership in one of the two partitions never
depends on the other user's message or on the channel output. -/
def RetainedPartitionPair {n M₁ M₂ : ℕ} (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (KH KΦ : ℝ) : Prop :=
  ∃ (P₁ : Finpartition (univ : Finset A)) (P₂ : Finpartition (univ : Finset B)),
    CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A)
      (codeScore₁ W c A B) KH KΦ P₁ ∧
    CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B)
      (codeScore₂ W c A B) KH KΦ P₂ ∧
    let μ := retainedJoint W c A B
    InfoTheory.dist μ (fun z => (cellLabel P₁ z.1.1, cellLabel P₂ z.1.2)) =
      prodDist (InfoTheory.dist μ (fun z => cellLabel P₁ z.1.1))
        (InfoTheory.dist μ (fun z => cellLabel P₂ z.1.2))

/-- Lemma 4. Both entropy/mean constants and the blocklength cutoff precede
the choice of the optimizing codes and their selected rectangles. -/
theorem exists_retained_codebook_partitions (hW : ∀ x y, 0 < W.transition x y) {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ}
    (hs : IsUniqueProductMaximizer W α s₁ s₂) (hg : positiveGap W s₁ s₂)
    (hr : outputRankCondition W s₁ s₂) (inner : ScarlettLocalInnerBound W ε)
    (source : VershyninSubgaussian.{0}) :
    ∃ KH KΦ : ℝ, 0 ≤ KH ∧ 0 ≤ KΦ ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (c : OptimalCodeSequence W ε α) (r : RectangleSequence c),
        RetainedPartitionPair W (c.code k) (r k).first (r k).second KH KΦ := by
  obtain ⟨K,hK,hmeans⟩ := uniform_retained_conditional_means.{0} hW hs hg hr inner
  have hD := densityLogBound_nonneg W hW
  obtain ⟨h₁,b₁,hh₁,hb₁,hfirst⟩ := good_codebook_partitions X₁ source hD hK
  obtain ⟨h₂,b₂,hh₂,hb₂,hsecond⟩ := good_codebook_partitions X₂ source hD hK
  refine ⟨max h₁ h₂,max b₁ b₂,hh₁.trans (le_max_left ..),hb₁.trans (le_max_left ..),?_⟩
  filter_upwards [hmeans,(tendsto_add_atTop_nat 1).eventually hfirst,
    (tendsto_add_atTop_nat 1).eventually hsecond] with k hmk hfk hsk
  intro c r
  let code := c.code k
  let A := (r k).first
  let B := (r k).second
  let μ := retainedJoint W code A B
  let m₁ := fun z : RectangleObservation A B Y (k+1) => z.1.1
  let m₂ := fun z : RectangleObservation A B Y (k+1) => z.1.2
  let w₁ := fun i : A => code.enc₁ i.val
  let w₂ := fun j : B => code.enc₂ j.val
  have hA : A.Nonempty := (r k).first_nonempty
  have hB : B.Nonempty := (r k).second_nonempty
  let : Nonempty A := hA.coe_sort
  let : Nonempty B := hB.coe_sort
  have hμ : IsPMF μ := retainedJoint_isPMF W code hA hB
  have h := hmk c r
  obtain ⟨P₁,hP₁⟩ := hfk A w₁ (rectInput₁ code A) (codeScore₁ W code A B)
    (rectInput₁_isPMF code A hA) (codeScore₁_abs_le W hW code A B hA hB)
    (partition_energy_from_label_bound μ hμ m₁ w₁ (rectInput₁ code A) K (rectDelta (k+1))
      (firstRetainedMessage_uniform W code A B hB) h.1)
  obtain ⟨P₂,hP₂⟩ := hsk B w₂ (rectInput₂ code B) (codeScore₂ W code A B)
    (rectInput₂_isPMF code B hB) (codeScore₂_abs_le W hW code A B hA hB)
    (partition_energy_from_label_bound μ hμ m₂ w₂ (rectInput₂ code B) K (rectDelta (k+1))
      (secondRetainedMessage_uniform W code A B hA) h.2)
  exact ⟨P₁,P₂,hP₁.mono (le_max_left ..) (le_max_left ..) (Nat.succ_pos k),
    hP₂.mono (le_max_right ..) (le_max_right ..) (Nat.succ_pos k),
    retained_separate_label_law W code A B hA hB (cellLabel P₁) (cellLabel P₂)⟩

/-- All of Part A: select an actual sequence of attaining codes, restrict to
message rectangles, and produce the two separate good partitions at large n.
The retained rates, divergence, and exceptional-position conclusions are the
ones proved in the opening of the converse. -/
theorem partA (W : Channel X₁ X₂ Y) (α : Set.Ioc (0:ℝ) 1) (ε : Set.Ioo (0:ℝ) 1)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hW : ∀ x y, 0 < W.transition x y)
    (hs : IsUniqueProductMaximizer W α s₁ s₂) (hg : positiveGap W s₁ s₂)
    (hr : outputRankCondition W s₁ s₂) (inner : ScarlettLocalInnerBound W ε)
    (tan : TanDiscrepancySelection) (source : VershyninSubgaussian.{0}) :
    ∃ KH KΦ : ℝ, 0 ≤ KH ∧ 0 ≤ KΦ ∧
    ∃ (c : OptimalCodeSequence W ε α) (r : RectangleSequence c),
      ((fun k => Real.log (c.m₁ k) - Real.log (r k).first.card) =O[atTop]
        (fun k => sqrtBlock k / Real.log (blockLengthReal k))) ∧
      ((fun k => Real.log (c.m₂ k) - Real.log (r k).second.card) =O[atTop]
        (fun k => sqrtBlock k / Real.log (blockLengthReal k))) ∧
      ((fun k => rectOutputDivergence W (c.code k) (r k).first (r k).second +
        rectDeficit W α (c.code k) (r k).first (r k).second) =O[atTop] (fun k => rectDelta (k+1))) ∧
      (∀ ρ : ℝ, 0 < ρ →
        (fun k => ((badPositions s₁ s₂ (rectInput₁ (c.code k) (r k).first)
          (rectInput₂ (c.code k) (r k).second) ρ).card : ℝ)) =O[atTop] (fun k => rectDelta (k+1))) ∧
      ∀ᶠ k : ℕ in atTop, RetainedPartitionPair W (c.code k) (r k).first (r k).second KH KΦ := by
  obtain ⟨KH,KΦ,hH,hΦ,hgood⟩ := exists_retained_codebook_partitions hW hs hg hr inner source
  obtain ⟨c,r,h₁,h₂,hD,hbad,_⟩ := converse_opening.{0} W α ε hW hs hg hr inner tan
  exact ⟨KH,KΦ,hH,hΦ,c,r,h₁,h₂,hD,hbad,hgood.mono fun _ h => h c r⟩

end
end DMMAC
