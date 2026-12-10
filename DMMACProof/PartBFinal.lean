import DMMACProof.GaussianPartBCompletion
import DMMACProof.PartBInteractionVarianceConclusion
import DMMACProof.PartBNoiseVarianceCF
import DMMACProof.PartCFinal

/-! Use the actual variance limits in the joint approximation. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section
universe u
variable {X₁ X₂ : Type*} {Y : Type u} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
  {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

set_option maxHeartbeats 1200000 in
/-- The actual Part B limit follows from the bilinear cutoff estimate and the
two checked variance limits for the sequence from Part A. -/
theorem cell_characteristic_limit_of_bilinear_cutoff (source : ScalarHansonWrightMGF.{u})
    (hW : ∀ x y, 0 < W.transition x y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hOpt : IsUniqueProductMaximizer W α p₁ p₂) (hGap : positiveGap W p₁ p₂)
    (hRank : outputRankCondition W p₁ p₂) (hTwo : twoUseCondition W p₁ p₂)
    (inner : ScarlettLocalInnerBound W ε)
    (cutoff :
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
        ∀ (u : Fin 2 → ℝ) (V : ℝ), 0 < V →
        ∃ δ : ℕ → ℝ, (∀ k, 0 ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
        ∀ᶠ k in atTop, ∀ l : (P k).parts × (S k).parts,
          interactionCellVariance W (c.code k) l.1.val l.2.val u ≤ V →
          ‖expectComplex (prodDist (cellUniform l.1.val) (cellUniform l.2.val))
            (fun m => cf (projectedCellInteraction W (c.code k) l.1.val l.2.val u m)) -
              gaussianCF (interactionCellVariance W (c.code k) l.1.val l.2.val u)‖ ≤ δ k) :
    PartBCharacteristicLimit W ε α p₁ p₂ := by
  intro KH KΦ hKH hKΦ c r P S hb u
  let u' : Fin 2 → ℝ := fun k => u k
  let J := interactionDirectionalDispersion W p₁ p₂ u'
  let N := noiseDirectionalDispersion W p₁ p₂ u'
  have hp₁ := hOpt.first_pmf
  have hp₂ := hOpt.second_pmf
  have hJ : 0 ≤ J := interactionDirectionalDispersion_nonneg W hp₁ hp₂ u'
  have hN : 0 ≤ N := noiseDirectionalDispersion_nonneg W hp₁ hp₂ u'
  obtain ⟨δ,hδ,hδlim,hcut⟩ := cutoff KH KΦ hKH hKΦ c r P S hb u' (J+1) (by positivity)
  have hBadBound (ρ : ℝ) (hρ : 0 < ρ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ((badPositions p₁ p₂
        (rectInput₁ (c.code k) (r k).first) (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)
        ≤ C*rectDelta (k+1) := by
    obtain ⟨C,hC,H⟩ := uniform_bad_positions hW hOpt hGap inner ρ hρ
    exact ⟨C,hC,H.mono fun k hk => hk c r⟩
  have hbad (ρ : ℝ) (hρ : 0 < ρ) :
      (fun k => ((badPositions p₁ p₂ (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)) =O[atTop] (fun k => rectDelta (k+1)) := by
    obtain ⟨C,hC,H⟩ := hBadBound ρ hρ
    apply isBigO_iff.2
    refine ⟨C,H.mono ?_⟩
    intro k hk
    have hCount : 0 ≤ ((badPositions p₁ p₂ (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ) := Nat.cast_nonneg _
    simpa only [Real.norm_eq_abs,abs_of_nonneg hCount,
      abs_of_nonneg (by unfold rectDelta; positivity : 0 ≤ rectDelta (k+1))] using hk
  have hbad' (ρ : ℝ) (hρ : 0 < ρ) :
      Tendsto (fun k => ((badPositions p₁ p₂ (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)/(k+1)) atTop (𝓝 0) := by
    obtain ⟨C,hC,H⟩ := hBadBound ρ hρ
    have ht := rectDelta_ratio_tendsto.const_mul C
    simp only [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · exact Eventually.of_forall fun _ => by positivity
    · filter_upwards [H] with k hk
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hk (by positivity)
  have hD : (fun k => rectOutputDivergence W (c.code k) (r k).first (r k).second) =O[atTop]
      (fun k => rectDelta (k+1)) := by
    obtain ⟨C,hC,H⟩ := uniform_divergence_and_deficit hW hOpt hGap inner
    apply isBigO_iff.2
    refine ⟨C,H.mono ?_⟩
    intro k hk
    have hD0 := rectOutputDivergence_nonneg W (c.code k) (r k).first (r k).second
      (r k).first_nonempty (r k).second_nonempty hW
      ((sub_pos.mpr ε.2.2).trans_le (r k).success_ge)
    have h0 := rectDeficit_nonneg (W := W) (α := α) (c.code k) (r k).first_nonempty (r k).second_nonempty
    have hD1 := (le_add_of_nonneg_right h0).trans (hk c r)
    simpa only [Real.norm_eq_abs,abs_of_nonneg hD0,
      abs_of_nonneg (by unfold rectDelta; positivity : 0 ≤ rectDelta (k+1))] using hD1
  have hJlim := cell_interaction_variance_limit_of_components source hW c r P S hp₁ hp₂ hRank hTwo
    u' hKH hKΦ hb hbad hD
  have hNlim := cell_noise_characteristic_approximation hW c r P S hp₁ hp₂ u' hKΦ hb hbad'
  apply cell_projection_of_component_limits hp₁ hp₂ c r P S u δ hδ hδlim
  · exact (quadEval_eq_dotProduct_mulVec _ u).symm ▸ hJ
  · exact (quadEval_eq_dotProduct_mulVec _ u).symm ▸ hN
  · simp_rw [← rectNoiseCF_expect_retained] at hNlim
    simpa only [quadEval_eq_dotProduct_mulVec,noiseDirectionalDispersion,
      rectNoiseCF,projectedRectNoise,u'] using hNlim
  · simpa only [quadEval_eq_dotProduct_mulVec,interactionDirectionalDispersion,
      interactionCellVariance,projectedCellInteraction,u'] using hJlim
  · simpa only [quadEval_eq_dotProduct_mulVec,interactionDirectionalDispersion,
      interactionCellVariance,projectedCellInteraction,u',J] using hcut

end
end DMMAC
