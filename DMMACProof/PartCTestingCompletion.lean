import DMMACProof.PartCTestingCell
import DMMACProof.PartCTestingGaussian
import DMMACProof.RectangleSequence

/-! Completion of the weighted converse from the selected cell laws. -/
namespace DMMAC

open InfoTheory MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open Finset hiding expect
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
  {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

private theorem size_loss_ratio_tendsto
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c) :
    Tendsto (fun k => (Real.log (c.m₁ k) - Real.log (r k).first.card)/sqrtBlock k) atTop (𝓝 0) ∧
    Tendsto (fun k => (Real.log (c.m₂ k) - Real.log (r k).second.card)/sqrtBlock k) atTop (𝓝 0) := by
  have hscale : (fun k => sqrtBlock k / Real.log (blockLengthReal k)) =o[atTop] sqrtBlock :=
    root_div_log_littleO.comp_tendsto (tendsto_add_atTop_nat 1)
  have hs := rectangle_size_losses c r
  exact ⟨(isLittleO_iff_tendsto (fun k h => ((sqrtBlock_pos k).ne' h).elim)).1
      (hs.1.trans_isLittleO hscale),
    (isLittleO_iff_tendsto (fun k h => ((sqrtBlock_pos k).ne' h).elim)).1
      (hs.2.trans_isLittleO hscale)⟩

private theorem log_over_sqrtBlock_tendsto :
    Tendsto (fun k => Real.log (blockLengthReal k)/sqrtBlock k) atTop (𝓝 0) := by
  have h₀ : Real.log =o[atTop] (fun x : ℝ => x^((1:ℝ)/2)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have ht : Tendsto blockLengthReal atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have h := h₀.comp_tendsto ht
  have he : (fun x : ℝ => x^((1:ℝ)/2)) ∘ blockLengthReal = sqrtBlock := by
    funext k
    exact (Real.sqrt_eq_rpow (blockLengthReal k)).symm
  rw [he] at h
  exact (isLittleO_iff_tendsto (fun k h => ((sqrtBlock_pos k).ne' h).elim)).1 h

private theorem two_over_blockLength_tendsto :
    Tendsto (fun k => (2:ℝ)/blockLengthReal k) atTop (𝓝 0) := by
  have h : Tendsto blockLengthReal atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp h).const_mul (2:ℝ)

private theorem cell_log_loss_eq {M : Type*} [Fintype M] (J : Finset M) (hJ : J.Nonempty) :
    Real.log (1 / cellWeight univ J) = Real.log (Fintype.card M) - Real.log J.card := by
  have hM : 0 < (Fintype.card M : ℝ) := by
    exact_mod_cast (hJ.card_pos.trans_le J.card_le_univ)
  have hJr : 0 < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
  rw [cellWeight, card_univ, one_div_div, Real.log_div hM.ne' hJr.ne']

private theorem weighted_size_loss_cells (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (k : ℕ) (J : Finset (r k).first) (K : Finset (r k).second)
    (hJ : J.Nonempty) (hK : K.Nonempty) :
    weightedLogSize α.1 (c.m₁ k) (c.m₂ k) - weightedLogSize α.1 J.card K.card ≤
      (Real.log (c.m₁ k) - Real.log (r k).first.card) +
      (Real.log (c.m₂ k) - Real.log (r k).second.card) +
      (Real.log (1 / cellWeight univ J) + Real.log (1 / cellWeight univ K)) := by
  rw [cell_log_loss_eq J hJ, cell_log_loss_eq K hK, Fintype.card_coe, Fintype.card_coe]
  have h₀ : 0 < (K.card : ℝ) := by exact_mod_cast hK.card_pos
  have hcard : K.card ≤ c.m₂ k :=
    (by simpa using K.card_le_univ : K.card ≤ (r k).second.card).trans
      (by simpa using (r k).second.card_le_univ)
  have hlog := Real.log_le_log h₀ (show (K.card : ℝ) ≤ c.m₂ k by exact_mod_cast hcard)
  have hα := mul_le_of_le_one_left (sub_nonneg.mpr hlog) α.2.2
  unfold weightedLogSize
  linarith only [hα]

/-- Finish the converse for positive weights from the output of cell selection.
The law equality is the pushforward identity for the selected cell's centered statistic. -/
theorem converseUpper_of_selected_cell_laws
    (hW : ∀ xy y, 0 < W.transition xy y)
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    (l : ∀ k, (P k).parts × (S k).parts)
    (laws : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    (hweak : Tendsto laws atTop (𝓝 ⟨multivariateGaussian 0 (dispersion W p₁ p₂),
      inferInstance⟩))
    (hlaw : ∀ k, (laws k : Measure (EuclideanSpace ℝ (Fin 2))).real
        (thresholdOrthant (cellTestThreshold W (c.code k) (P k) (S k) (l k))) =
      eventMass (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) (l k))
        (fun z => cellTestThreshold W (c.code k) (P k) (S k) (l k) 0 ≤
          cellZeta W (c.code k) (P k) (S k) (l k) z 0 ∧
          cellTestThreshold W (c.code k) (P k) (S k) (l k) 1 ≤
          cellZeta W (c.code k) (P k) (S k) (l k) z 1))
    (hsuccess : ∀ η > 0, ∀ᶠ k in atTop, 1-ε.1-η ≤
      eventMass (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) (l k))
        (retainedSuccess (c.code k) (r k).first (r k).second))
    (hsize : Tendsto (fun k =>
      (Real.log (1 / cellWeight univ (l k).1.val) +
        Real.log (1 / cellWeight univ (l k).2.val)) / sqrtBlock k) atTop (𝓝 0)) :
    converseUpper W ε α p₁ p₂ := by
  let b (k : ℕ) := cellTestThreshold W (c.code k) (P k) (S k) (l k)
  have hprob (η : ℝ) (hη : 0 < η) : ∀ᶠ k in atTop, 1-ε.1-η ≤
      (laws k : Measure (EuclideanSpace ℝ (Fin 2))).real (thresholdOrthant (b k)) := by
    filter_upwards [hsuccess (η/2) (half_pos hη),
      two_over_blockLength_tendsto.eventually (gt_mem_nhds (half_pos hη))] with k hk hE
    have ht := cell_success_le_threshold W (c.code k) (r k).first_nonempty
      (r k).second_nonempty (P k) (S k) (l k) (Nat.succ_pos k) hW
    dsimp only at ht
    change _ ≤ (laws k : Measure (EuclideanSpace ℝ (Fin 2))).real
      (thresholdOrthant (cellTestThreshold W (c.code k) (P k) (S k) (l k)))
    rw [hlaw k]
    change (2:ℝ)/((k+1 : ℕ):ℝ) < η/2 at hE
    linarith only [hk, ht, hE]
  have hb := weak_threshold_eventually_le (dispersion W p₁ p₂) ε α laws hweak b hprob
  let err (k : ℕ) :=
    (Real.log (c.m₁ k) - Real.log (r k).first.card)/sqrtBlock k +
    (Real.log (c.m₂ k) - Real.log (r k).second.card)/sqrtBlock k +
    (Real.log (1 / cellWeight univ (l k).1.val) +
        Real.log (1 / cellWeight univ (l k).2.val))/sqrtBlock k +
    Real.log (blockLengthReal k)/sqrtBlock k
  obtain ⟨h₁,h₂⟩ := size_loss_ratio_tendsto c r
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err] using ((h₁.add h₂).add hsize).add log_over_sqrtBlock_tendsto
  have hcomp (k : ℕ) :
      (cStar W ⟨k+1, Nat.succ_pos k⟩ ε α - blockLengthReal k*weightedCapacity W α)/sqrtBlock k ≤
      thresholdObjective α.1 (b k) + err k := by
    have hth := cell_threshold_weighted_ge W (c.code k) (r k).first_nonempty
      (r k).second_nonempty (P k) (S k) (l k) α
    have hsz := weighted_size_loss_cells c r k (l k).1.val (l k).2.val
      ((P k).nonempty_of_mem_parts (l k).1.property)
      ((S k).nonempty_of_mem_parts (l k).2.property)
    have hsz' := div_le_div_of_nonneg_right hsz (sqrtBlock_pos k).le
    have h₀ := c.attains k
    unfold err b
    rw [← h₀]
    change (_ - _)/sqrtBlock k ≤ _
    change (weightedLogSize α.1 (l k).1.val.card (l k).2.val.card -
      blockLengthReal k*weightedCapacity W α - Real.log (blockLengthReal k))/sqrtBlock k ≤
      thresholdObjective α.1 (cellTestThreshold W (c.code k) (P k) (S k) (l k)) at hth
    simp only [sub_div, add_div] at hth hsz' ⊢
    linarith only [hth, hsz']
  let B := gaussianCoefficient (dispersion W p₁ p₂) ε α
  have htests : ∀ t > B, ∀ᶠ k in atTop,
      (cStar W ⟨k+1, Nat.succ_pos k⟩ ε α - blockLengthReal k*weightedCapacity W α)/sqrtBlock k ≤ t := by
    intro t ht
    let s := (t+B)/2
    filter_upwards [hb s (by change B < s; dsimp [s]; linarith),
      herr.eventually (gt_mem_nhds (show 0 < t-s by dsimp [s]; linarith))] with k hk hE
    exact (hcomp k).trans (by linarith only [hk,hE])
  have hlower : ∀ t < -B, ∀ᶠ k in atTop,
      blockLengthReal k * (-weightedCapacity W α) + sqrtBlock k*t ≤
        -cStar W ⟨k+1, Nat.succ_pos k⟩ ε α := by
    intro t ht
    filter_upwards [htests (-t) (by linarith)] with k hk
    have h := (div_le_iff₀ (sqrtBlock_pos k)).1 hk
    linarith only [h]
  obtain ⟨s,hs,hs₀⟩ := lowerExpansion_of_eventually hlower
  refine ⟨fun k => -s k, hs.neg_left, ?_⟩
  filter_upwards [hs₀] with k hk
  change _ ≤ blockLengthReal k*weightedCapacity W α + sqrtBlock k*B - s k
  linarith only [hk]

end
end DMMAC
