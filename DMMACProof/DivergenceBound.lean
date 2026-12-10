import DMMACProof.RectangleSequence
import DMMACProof.WeightedDivergence
import DMMACProof.BadPositions

/-! Part A, Lemma 2: divergence of the successful output law and the number
of positions far from the maximizing marginals. -/
namespace DMMAC
open InfoTheory Filter Topology Asymptotics
open scoped BigOperators
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
variable {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

def rectDeficit (W : Channel X₁ X₂ Y) (α : Set.Ioc (0:ℝ) 1) {n M₁ M₂ : ℕ}
    (c : Code X₁ X₂ Y n M₁ M₂) (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) : ℝ :=
  ∑ t, (weightedCapacity W α - productObjective W α.1 (rectInput₁ c A t) (rectInput₂ c B t))

theorem rectDeficit_nonneg {n M₁ M₂ : ℕ} (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty) :
    0 ≤ rectDeficit W α c A B :=
  Finset.sum_nonneg fun t _ => sub_nonneg.mpr (productObjective_le_weightedCapacity W α
    (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t))

/-- Finite form of the weighted divergence comparison, before using rates or limits. -/
theorem rect_divergence_budget {n M₁ M₂ : ℕ} (c : Code X₁ X₂ Y n M₁ M₂)
    (hW : ∀ x y, 0 < W.transition x y) (hn : 3 ≤ n)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) (ht : rectProductTestBound W c A B (rectEta n)) :
    α.1 * rectOutputDivergence W c A B + rectDeficit W α c A B ≤
      (n : ℝ) * weightedCapacity W α - weightedLogSize α.1 A.card B.card -
      Real.log (rectSuccess W c A B) +
        (1+densityLogBound W)*((4*(Fintype.card X₂:ℝ)+1)/rectSuccess W c A B*rectDelta n) := by
  have h := (abs_le.mp (rectDensityTransfer W c α hW hn hA hB hp ht)).2
  rw [success_weightedDensity_identity W c A B hA hB hW hp α.1] at h
  unfold rectDeficit
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have huser := mul_nonneg (sub_nonneg.mpr α.2.2) (success_userDivergence_nonneg W c A B hA hB hW hp)
  linarith only [h,huser]

/-- A uniform finite constant for Lemma 2, with both terms separately nonnegative. -/
theorem rectangle_divergence_and_deficit_le (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (hW : ∀ x y, 0 < W.transition x y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hs : IsUniqueProductMaximizer W α p₁ p₂) (hg : positiveGap W p₁ p₂)
    (inner : ScarlettLocalInnerBound W ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop,
      rectOutputDivergence W (c.code k) (r k).first (r k).second +
        rectDeficit W α (c.code k) (r k).first (r k).second ≤ K * rectDelta (k+1) := by
  let p₀ := 1 - ε.1
  have hp₀ : 0 < p₀ := sub_pos.mpr ε.2.2
  let L := 1 + densityLogBound W
  let F := 4*(Fintype.card X₂:ℝ)+1
  have hL : 0 ≤ L := by dsimp [L]; linarith [densityLogBound_nonneg W hW]
  have hF : 0 ≤ F := by dsimp [F]; positivity
  obtain ⟨K,hK,hlo⟩ := rectangle_weighted_lower c r hs hg inner
  let C := K + |Real.log p₀| + L*(F/p₀)
  refine ⟨C/α.1, div_nonneg (by dsimp [C]; positivity) α.2.1.le, ?_⟩
  filter_upwards [hlo,selectionParam_eventually,eventually_ge_atTop 2] with k hk hη hlen
  let D := rectOutputDivergence W (c.code k) (r k).first (r k).second
  let S := rectDeficit W α (c.code k) (r k).first (r k).second
  let p := rectSuccess W (c.code k) (r k).first (r k).second
  let δ := rectDelta (k+1)
  have hpmin : p₀ ≤ p := (r k).success_ge
  have hp := hp₀.trans_le hpmin
  have htest := (congrArg (fun η => rectProductTestBound W (c.code k)
    (r k).first (r k).second η) hη).mp (r k).product_bound
  have hn : 3 ≤ k+1 := by omega
  have hδ : sqrtBlock k ≤ δ := sqrt_le_rectDelta hn
  have hδ₁ : (1:ℝ) ≤ δ := (Real.le_sqrt_of_sq_le (by change (1:ℝ)^2 ≤ (k+1:ℕ); norm_cast; omega)).trans hδ
  have hS : 0 ≤ S := rectDeficit_nonneg (c.code k) (r k).first_nonempty (r k).second_nonempty
  have hraw := rect_divergence_budget (α := α) (c.code k) hW hn
    (r k).first_nonempty (r k).second_nonempty hp htest
  change α.1 * D + S ≤ blockLengthReal k * weightedCapacity W α -
    weightedLogSize α.1 (r k).first.card (r k).second.card - Real.log p + L*(F/p*δ) at hraw
  have h1 := mul_le_mul_of_nonneg_left hδ hK
  have h2 : -Real.log p ≤ |Real.log p₀| * δ :=
    (neg_le_neg (Real.log_le_log hp₀ hpmin)).trans ((neg_le_abs _).trans
      (le_mul_of_one_le_right (abs_nonneg _) hδ₁))
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hF hp₀ hpmin) (zero_le_one.trans hδ₁)) hL
  have hmain : α.1*(D+S) ≤ C*δ := by
    dsimp only [C]
    have h4 := mul_nonneg (sub_nonneg.mpr α.2.2) hS
    nlinarith only [hraw,hk,h1,h2,h3,h4]
  change D + S ≤ C / α.1 * δ
  rw [div_mul_eq_mul_div, le_div_iff₀ α.2.1]
  linarith only [hmain]

/-- Lemma 2: the KL bound and the exceptional-position estimate, for each fixed radius. -/
theorem retained_divergence_and_bad_positions (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (hW : ∀ x y, 0 < W.transition x y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hs : IsUniqueProductMaximizer W α p₁ p₂) (hg : positiveGap W p₁ p₂)
    (inner : ScarlettLocalInnerBound W ε) :
    ((fun k => rectOutputDivergence W (c.code k) (r k).first (r k).second +
      rectDeficit W α (c.code k) (r k).first (r k).second) =O[atTop] (fun k => rectDelta (k+1))) ∧
    ∀ ρ : ℝ, 0 < ρ →
      (fun k => ((badPositions p₁ p₂ (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card : ℝ)) =O[atTop] (fun k => rectDelta (k+1)) := by
  obtain ⟨K,hK,hbudget⟩ := rectangle_divergence_and_deficit_le c r hW hs hg inner
  have hD (k : ℕ) := rectOutputDivergence_nonneg W (c.code k) (r k).first (r k).second
    (r k).first_nonempty (r k).second_nonempty hW ((sub_pos.mpr ε.2.2).trans_le (r k).success_ge)
  have hS (k : ℕ) := rectDeficit_nonneg (W := W) (α := α) (c.code k)
    (r k).first_nonempty (r k).second_nonempty
  constructor
  · refine isBigO_iff.2 ⟨K, ?_⟩
    filter_upwards [hbudget] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (hD k) (hS k)), Real.norm_eq_abs]
    exact hk.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hK)
  · intro ρ hρ
    obtain ⟨Kρ,hKρ,hbad⟩ := badPosition_count_le_deficit W α hs hρ
    refine isBigO_iff.2 ⟨Kρ*K,?_⟩
    filter_upwards [hbudget] with k hk
    have hb := hbad (k+1) _ _ (rectInput₁_isPMF (c.code k) (r k).first (r k).first_nonempty)
      (rectInput₂_isPMF (c.code k) (r k).second (r k).second_nonempty)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
    have hsle := (le_add_of_nonneg_left (hD k) (a := rectDeficit W α (c.code k)
      (r k).first (r k).second)).trans hk
    calc _ ≤ _ := hb
         _ ≤ Kρ*(K*rectDelta (k+1)) := mul_le_mul_of_nonneg_left hsle hKρ
         _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hKρ hK)

end
end DMMAC
