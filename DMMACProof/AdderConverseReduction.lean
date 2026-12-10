import DMMACProof.AdderPartA
import DMMACProof.AdderConverseTarget
import DMMACProof.SmoothedTestingCompletion
import DMMACProof.PartCCellSelectionMAC

/-! From the smoothed averaged distribution limit to the exact Theorem 3
statement, including the arithmetic of the selected cells. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open Finset hiding expect
open scoped InnerProductSpace RealInnerProductSpace
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y]
  {W : Channel Bool Bool Y} {α : Set.Ioc (0:ℝ) 1} {ε : Set.Ioo (0:ℝ) 1}

def AdderPartitionsGood (p₁ p₂ : Bool → ℝ)
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    (KH KΦ : ℝ) : Prop :=
  ∀ᶠ k in atTop,
    CodebookPartitionBounds (k+1) (fun i : (r k).first => (c.code k).enc₁ i.val)
      (rectInput₁ (c.code k) (r k).first)
      (smoothedCodeScore₁ W (c.code k) (r k).first (r k).second p₁ p₂)
      (KH*Real.log (k+1:ℕ)) (KΦ*Real.log (k+1:ℕ)) (P k) ∧
    CodebookPartitionBounds (k+1) (fun i : (r k).second => (c.code k).enc₂ i.val)
      (rectInput₂ (c.code k) (r k).second)
      (smoothedCodeScore₂ W (c.code k) (r k).first (r k).second p₁ p₂)
      (KH*Real.log (k+1:ℕ)) (KΦ*Real.log (k+1:ℕ)) (S k)

/-- The sole distribution input to the last stage of the generalized-adder
converse, expressed on the actual smoothed selected-cell observations. -/
def SmoothedCellCharacteristicLimit (W : Channel Bool Bool Y) (α : Set.Ioc (0:ℝ) 1)
    (ε : Set.Ioo (0:ℝ) 1) (p₁ p₂ : Bool → ℝ) : Prop :=
  ∀ KH KΦ : ℝ, 0 ≤ KH → 0 ≤ KΦ →
  ∀ (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second)),
    AdderPartitionsGood p₁ p₂ c r P S KH KΦ →
    ∀ u : ActiveDensitySpace, Tendsto (fun k =>
      expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
        (retainedPairTags (P k) (S k))) (fun l =>
        ‖expectComplex (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) l)
          (fun z => cf ⟪(WithLp.toLp 2 (smoothCellZeta W p₁ p₂ (c.code k) (P k) (S k) l z)
            : ActiveDensitySpace),u⟫_ℝ) -
          charFun (multivariateGaussian 0 (dispersion W p₁ p₂)) u‖))
      atTop (𝓝 0)

private theorem choose_smoothed_partitions (p₁ p₂ : Bool → ℝ)
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c) {KH KΦ : ℝ}
    (h : ∀ᶠ k in atTop, SmoothedRetainedPartitionPair W (c.code k)
      (r k).first (r k).second p₁ p₂ KH KΦ) :
    ∃ (P : ∀ k, Finpartition (univ : Finset (r k).first))
      (S : ∀ k, Finpartition (univ : Finset (r k).second)),
      AdderPartitionsGood p₁ p₂ c r P S KH KΦ := by
  let P (k : ℕ) : Finpartition (univ : Finset (r k).first) :=
    if hk : SmoothedRetainedPartitionPair W (c.code k) (r k).first (r k).second p₁ p₂ KH KΦ then
      Classical.choose hk else
      Finpartition.indiscrete (by
        let : Nonempty (r k).first := (r k).first_nonempty.coe_sort
        exact univ_nonempty.ne_empty)
  let S (k : ℕ) : Finpartition (univ : Finset (r k).second) :=
    if hk : SmoothedRetainedPartitionPair W (c.code k) (r k).first (r k).second p₁ p₂ KH KΦ then
      Classical.choose (Classical.choose_spec hk) else
      Finpartition.indiscrete (by
        let : Nonempty (r k).second := (r k).second_nonempty.coe_sort
        exact univ_nonempty.ne_empty)
  refine ⟨P,S,h.mono ?_⟩
  intro k hk
  simp only [P,S,dite_eq_left hk]
  exact ⟨(Classical.choose_spec (Classical.choose_spec hk)).1,
    (Classical.choose_spec (Classical.choose_spec hk)).2.1⟩

theorem normalized_smoothed_partition_entropy (H : ℕ → ℝ) (C : ℝ)
    (hH : ∀ k, 0 ≤ H k)
    (hC : ∀ᶠ k in atTop, H k ≤ C*(partitionEntropyScale (k+1)*Real.log (k+1:ℕ))) :
    Tendsto (fun k => H k/sqrtBlock k) atTop (𝓝 0) := by
  have hn : Tendsto blockLengthReal atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hlog := Real.tendsto_log_atTop.comp hn
  have ht := (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hlog)).const_mul C
  simp only [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun k => div_nonneg (hH k) (sqrtBlock_pos k).le
  · filter_upwards [hC,hlog.eventually_ge_atTop 1] with k hk hlogk
    have hl : 0 < Real.log (blockLengthReal k) := zero_lt_one.trans_le hlogk
    calc
      _ ≤ (C*(partitionEntropyScale (k+1)*Real.log (k+1:ℕ)))/sqrtBlock k :=
        div_le_div_of_nonneg_right hk (sqrtBlock_pos k).le
      _ = _ := by
        change C*(sqrtBlock k/(Real.log (blockLengthReal k))^3*Real.log (blockLengthReal k))/
          sqrtBlock k = C*((Real.log (blockLengthReal k))^2)⁻¹
        field_simp [(sqrtBlock_pos k).ne'] <;> ring

/-- Theorem 3 follows from the actual smoothed cell distribution limit and
the published local achievability and rectangle-selection inputs. -/
theorem generalizedAdder_expansion_of_smoothed_cell_limit (T : Fin 3 → Y → ℝ) (hT : IsChannel T)
    (α : Set.Ioc (0:ℝ) 1) (p₁ p₂ : Bool → ℝ)
    (inner : ∀ ε, ScarlettLocalInnerBound (adderMAC T hT) ε)
    (tan : TanDiscrepancySelection) (source : VershyninSubgaussian.{0})
    (hlim : ∀ ε, SmoothedCellCharacteristicLimit (adderMAC T hT) α ε p₁ p₂) :
    generalizedAdderExpansionStatement T hT α p₁ p₂ := by
  intro hRank hOpt hp₁ hp₂ ε
  obtain ⟨KH,KΦ,hKH,hKΦ,c,r,_,_,_,_,hgood⟩ :=
    adder_partA T hT hRank α ε hOpt hp₁ hp₂ (inner ε) tan source
  obtain ⟨P,S,hpart⟩ := choose_smoothed_partitions p₁ p₂ c r hgood
  have hentropy : Tendsto (fun k => (partEntropy (P k)+partEntropy (S k))/sqrtBlock k)
      atTop (𝓝 0) := by
    apply normalized_smoothed_partition_entropy _ (2*KH)
    · intro k
      let : Nonempty (r k).first := (r k).first_nonempty.coe_sort
      let : Nonempty (r k).second := (r k).second_nonempty.coe_sort
      rw [← partition_entropy_uniform,← partition_entropy_uniform]
      exact add_nonneg (entropyRV_nonneg uniformPMF_isPMF _) (entropyRV_nonneg uniformPMF_isPMF _)
    · filter_upwards [hpart] with k hk
      rw [← partition_entropy_uniform,← partition_entropy_uniform]
      have h1 := hk.1.entropy_le
      have h2 := hk.2.entropy_le
      nlinarith only [h1,h2]
  have hG := adder_positiveGap hT hRank hOpt.first_pmf hOpt.second_pmf hp₁ hp₂
  have hupper := converseUpper_of_smoothed_cell_charFun p₁ p₂ hOpt.first_pmf hOpt.second_pmf
    hp₁ hp₂ c r P S hentropy (hlim ε KH KΦ hKH hKΦ c r P S hpart)
  exact expansion_of_upper (adderMAC T hT) ε α hOpt hG (inner ε) hupper

end
end DMMAC
