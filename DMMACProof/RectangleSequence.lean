import DMMACProof.ConverseTarget
import DMMACProof.RectangleSelection
import DMMACProof.RectangleScales

/-! The selected code sequence and per-user size bounds in Part A. -/
namespace DMMAC

open Filter Topology Asymptotics

/-- The finitely many initial blocklengths can use any admissible parameter.
The manuscript's eta is used at every sufficiently large blocklength. -/
noncomputable def selectionParam (k : ℕ) : ℝ :=
  if 0 < rectEta (k+1) ∧ rectEta (k+1) < 1 then rectEta (k+1) else 1/2

theorem selectionParam_valid (k : ℕ) : 0 < selectionParam k ∧ selectionParam k < 1 := by
  unfold selectionParam
  split_ifs with h
  · exact h
  · norm_num

theorem selectionParam_eventually : ∀ᶠ k : ℕ in atTop, selectionParam k = rectEta (k+1) := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually rectEta_eventually_valid] with k hk
  simp [selectionParam, hk]

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
variable {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

abbrev RectangleSequence (c : OptimalCodeSequence W ε α) :=
  (k : ℕ) → SelectedRectangle W (c.code k) ε.1 (selectionParam k)

theorem exists_rectangleSequence (c : OptimalCodeSequence W ε α) (source : TanDiscrepancySelection) :
    Nonempty (RectangleSequence c) :=
  ⟨fun k => Classical.choice (rectangular_subcode_of_tan W _ (c.admissible k)
    (selectionParam_valid k).1 (selectionParam_valid k).2 source)⟩

private theorem size_loss {m s : ℕ → ℕ} (hs : ∀ k, 0 < s k) (hm : ∀ k, s k ≤ m k)
    (hl : ∀ k, Real.log (m k) - Real.log (s k) ≤ rectLoss (selectionParam k)) :
    (fun k => Real.log (m k) - Real.log (s k)) =O[atTop]
      (fun k => sqrtBlock k / Real.log (blockLengthReal k)) := by
  refine isBigO_iff.2 ⟨6, ?_⟩
  filter_upwards [selectionParam_eventually,
    (tendsto_add_atTop_nat 1).eventually rectLoss_eventually_le] with k hk hcost
  have hnonneg : 0 ≤ Real.log (m k) - Real.log (s k) :=
    sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hs k) (by exact_mod_cast hm k))
  have h := hl k
  rw [hk] at h
  simp only [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  apply (h.trans hcost).trans
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)

theorem rectangle_size_losses (c : OptimalCodeSequence W ε α) (r : RectangleSequence c) :
    ((fun k => Real.log (c.m₁ k) - Real.log (r k).first.card) =O[atTop]
      (fun k => sqrtBlock k / Real.log (blockLengthReal k))) ∧
    ((fun k => Real.log (c.m₂ k) - Real.log (r k).second.card) =O[atTop]
      (fun k => sqrtBlock k / Real.log (blockLengthReal k))) := by
  constructor
  · exact size_loss (fun k => Finset.card_pos.mpr (r k).first_nonempty)
      (fun k => by simpa using (r k).first.card_le_univ) (fun k => (r k).first_loss)
  · exact size_loss (fun k => Finset.card_pos.mpr (r k).second_nonempty)
      (fun k => by simpa using (r k).second.card_le_univ) (fun k => (r k).second_loss)

theorem rectangle_weighted_lower (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (hp : IsUniqueProductMaximizer W α p₁ p₂)
    (hg : positiveGap W p₁ p₂) (inner : ScarlettLocalInnerBound W ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop, blockLengthReal k * weightedCapacity W α - K*sqrtBlock k ≤
      weightedLogSize α.1 (r k).first.card (r k).second.card := by
  obtain ⟨K,hK,hlo⟩ := optimalCodeSequence_lower W ε α hp hg inner c
  have hs := rectangle_size_losses c r
  have hscale : (fun k => sqrtBlock k / Real.log (blockLengthReal k)) =o[atTop] sqrtBlock :=
    root_div_log_littleO.comp_tendsto (tendsto_add_atTop_nat 1)
  have hl := (hs.1.trans_isLittleO hscale).bound (show (0:ℝ) < 1 by norm_num)
  have hr := (hs.2.trans_isLittleO hscale).bound (show (0:ℝ) < 1 by norm_num)
  refine ⟨K + 1 + α.1, by linarith [α.2.1], ?_⟩
  filter_upwards [hlo,hl,hr] with k hk h₁ h₂
  simp only [Real.norm_eq_abs, abs_of_nonneg (sqrtBlock_pos k).le, one_mul] at h₁ h₂
  have hweighted := mul_le_mul_of_nonneg_left (abs_le.mp h₂).2 α.2.1.le
  unfold weightedLogSize at hk ⊢
  linarith only [hk, (abs_le.mp h₁).2, hweighted]

end DMMAC
