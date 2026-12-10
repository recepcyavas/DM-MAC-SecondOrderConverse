import DMMACProof.PartBInteractionVarianceLimit
import DMMACProof.PartBInputCorrelation

/-! Applying the input-correlation theorem to the projected interaction variance. -/

namespace DMMAC
open InfoTheory Filter Topology Asymptotics
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section
universe u

private theorem eventually_le_rectDelta {g : ℕ → ℝ}
    (hg : g =O[atTop] (fun k => rectDelta (k+1))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, g k ≤ C*rectDelta (k+1) := by
  obtain ⟨C,hC⟩ := isBigO_iff.1 hg
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  filter_upwards [hC] with k hk
  have hd : 0 ≤ rectDelta (k+1) := by unfold rectDelta; positivity
  have h : |g k| ≤ C*rectDelta (k+1) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hd] using hk
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd))

private theorem rectDelta_bigO_normalized {g : ℕ → ℝ} (hg₀ : ∀ k, 0 ≤ g k)
    (hg : g =O[atTop] (fun k => rectDelta (k+1))) :
    Tendsto (fun k => g k/(k+1:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := eventually_le_rectDelta hg
  have hLim : Tendsto (fun k => C*(rectDelta (k+1)/(k+1:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using rectDelta_ratio_tendsto.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
  · exact Eventually.of_forall (fun k => div_nonneg (hg₀ k) (by positivity))
  · filter_upwards [hC] with k hk
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hk (by positivity)

variable {X₁ X₂ : Type*} {Y : Type u}
  [Fintype X₁] [Fintype X₂] [Fintype Y] [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
variable {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

set_option maxHeartbeats 1000000 in
/-- The actual variance limit for a retained optimizer and its good cell
partitions, using the earlier output and input correlation theorem. -/
theorem cell_interaction_variance_limit_of_components (source : ScalarHansonWrightMGF.{u})
    (hW : ∀ x y, 0 < W.transition x y)
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    {p₀ : X₁ → ℝ} {q₀ : X₂ → ℝ} (hp₀ : IsPMF p₀) (hq₀ : IsPMF q₀)
    (hRank : outputRankCondition W p₀ q₀) (hTwo : twoUseCondition W p₀ q₀)
    (u : Fin 2 → ℝ) {KH KΦ : ℝ} (hKH : 0 ≤ KH) (hKΦ : 0 ≤ KΦ)
    (hb : ∀ᶠ k in atTop,
      CodebookPartitionBounds (k+1) (fun i : (r k).first => (c.code k).enc₁ i.val)
        (rectInput₁ (c.code k) (r k).first) (codeScore₁ W (c.code k) (r k).first (r k).second)
        KH KΦ (P k) ∧
      CodebookPartitionBounds (k+1) (fun i : (r k).second => (c.code k).enc₂ i.val)
        (rectInput₂ (c.code k) (r k).second) (codeScore₂ W (c.code k) (r k).first (r k).second)
        KH KΦ (S k))
    (hbad : ∀ ρ > 0, (fun k => ((badPositions p₀ q₀
        (rectInput₁ (c.code k) (r k).first) (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ))
          =O[atTop] (fun k => rectDelta (k+1)))
    (hD : (fun k => rectOutputDivergence W (c.code k) (r k).first (r k).second)
      =O[atTop] (fun k => rectDelta (k+1))) :
    Tendsto (fun k => expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
      (retainedPairTags (P k) (S k))) (fun l =>
      |interactionCellVariance W (c.code k) l.1.val l.2.val u -
        interactionDirectionalDispersion W p₀ q₀ u|)) atTop (𝓝 0) := by
  apply cell_interaction_variance_limit hW c r P S hp₀ hq₀ u hKΦ hb
  · intro ρ hρ
    exact rectDelta_bigO_normalized (fun _ => Nat.cast_nonneg _) (hbad ρ hρ)
  · obtain ⟨KD,hKD,hD'⟩ := eventually_le_rectDelta hD
    obtain ⟨ρ,hρ,H⟩ := input_offDiagonal_covariance_sublinear (X₁ := X₁) (X₂ := X₂) (Y := Y) source W hp₀ hq₀
      hRank hTwo hW (sub_pos.mpr ε.property.2) hKD hKH hKΦ
    obtain ⟨K_B,hK_B,hbad'⟩ := eventually_le_rectDelta (hbad (ρ/2) (half_pos hρ))
    obtain ⟨f,hf,hE⟩ := H K_B hK_B
    have hlim : Tendsto (fun k : ℕ => f (k+1)/(k+1:ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using hf.comp (tendsto_add_atTop_nat 1)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun k => by
        have hp := retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty
        exact div_nonneg (add_nonneg
          (expect_nonneg hp.nonneg (fun _ => quadFrobSq_nonneg _))
          (expect_nonneg hp.nonneg (fun _ => quadFrobSq_nonneg _))) (by positivity)
    · filter_upwards [hb,hD',hbad',selectionParam_eventually,
          (tendsto_add_atTop_nat 1).eventually hE] with k hBk hDk hBk' hsel hk
      have hproduct : rectProductTestBound W (c.code k) (r k).first (r k).second (rectEta (k+1)) :=
        Eq.mp (congrArg (fun η => rectProductTestBound W (c.code k) (r k).first (r k).second η) hsel)
          (r k).product_bound
      have hf' := hk (c.code k) (r k).first (r k).second (r k).first_nonempty (r k).second_nonempty
        (r k).success_ge hproduct hDk hBk' (P k) (S k) hBk.1 hBk.2
      exact div_le_div_of_nonneg_right hf' (by positivity)

end
end DMMAC
