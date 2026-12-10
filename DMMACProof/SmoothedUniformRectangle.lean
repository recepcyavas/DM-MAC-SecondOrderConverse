import DMMACProof.SmoothedDivergenceBudget
import DMMACProof.UniformRectangle

/-! Part A bounds with the extra logarithm from reference smoothing. -/
namespace DMMAC
open InfoTheory Filter Topology
open scoped BigOperators
noncomputable section

def smoothedRectScale (n : ℕ) : ℝ := rectDelta n*Real.log n

theorem smoothedRectScale_nonneg (n : ℕ) : 0 ≤ smoothedRectScale n :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (Real.log_natCast_nonneg n)

theorem rectDelta_le_smoothedRectScale {n : ℕ} (hn : 3 ≤ n) :
    rectDelta n ≤ smoothedRectScale n := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ Real.log (n:ℝ) := (Real.le_log_iff_exp_le (by linarith)).2
    (Real.exp_one_lt_three.le.trans hn')
  exact le_mul_of_one_le_right ((Real.sqrt_nonneg _).trans (sqrt_le_rectDelta hn)) hl

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
  {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

theorem rectangle_smoothed_divergence_and_deficit_le (c : OptimalCodeSequence W ε α)
    (r : RectangleSequence c) {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ}
    (hs : IsUniqueProductMaximizer W α s₁ s₂) (hg : positiveGap W s₁ s₂)
    (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) (inner : ScarlettLocalInnerBound W ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop,
      rectOutputDivergence W (c.code k) (r k).first (r k).second +
        rectDeficit W α (c.code k) (r k).first (r k).second ≤ K*smoothedRectScale (k+1) := by
  obtain ⟨w,hw,hw',hW⟩ := channel_pos_lower W
  obtain ⟨m₁,hm₁,hm₁',h₁⟩ := fullSupport_pos_lower hf₁ hs.first_pmf.le_one
  obtain ⟨m₂,hm₂,hm₂',h₂⟩ := fullSupport_pos_lower hf₂ hs.second_pmf.le_one
  obtain ⟨K,hK,hlo⟩ := rectangle_weighted_lower c r hs hg inner
  let p₀ := 1-ε.1
  have hp₀ : 0 < p₀ := sub_pos.mpr ε.2.2
  let F := 4*(Fintype.card X₂:ℝ)+1
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let G := Real.log (1/(w*m₁*m₂))
  have hG : 0 ≤ G := by
    apply Real.log_nonneg
    apply (one_le_div (by positivity : 0 < w*m₁*m₂)).2
    exact (mul_le_of_le_one_right (mul_nonneg hw.le hm₁.le) hm₂').trans
      ((mul_le_of_le_one_right hw.le hm₁').trans hw')
  let C := K + |Real.log p₀| + (3+G)*(F/p₀) + 2 + 1/p₀
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C/α.1,div_nonneg hC α.2.1.le,?_⟩
  filter_upwards [hlo,selectionParam_eventually,eventually_ge_atTop 2] with k hlo hη hlen
  let A := (r k).first
  let B := (r k).second
  let p := rectSuccess W (c.code k) A B
  let δ := rectDelta (k+1)
  let Δ := smoothedRectScale (k+1)
  let D := rectOutputDivergence W (c.code k) A B
  let S := rectDeficit W α (c.code k) A B
  have hA := (r k).first_nonempty
  have hB := (r k).second_nonempty
  have hpmin : p₀ ≤ p := (r k).success_ge
  have hp := hp₀.trans_le hpmin
  have hn : 3 ≤ k+1 := by omega
  have hn' : (3:ℝ) ≤ (k+1:ℕ) := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ (k+1:ℕ) := by linarith
  have hlog : 1 ≤ Real.log (k+1:ℕ) := (Real.le_log_iff_exp_le (by linarith)).2
    (Real.exp_one_lt_three.le.trans hn')
  have hδ : sqrtBlock k ≤ δ := sqrt_le_rectDelta hn
  have hδΔ : δ ≤ Δ := rectDelta_le_smoothedRectScale hn
  have hroot : (1:ℝ) ≤ sqrtBlock k := by
    change 1 ≤ Real.sqrt ((k+1:ℕ):ℝ)
    exact Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hn₁)
  have hΔ : 1 ≤ Δ := hroot.trans (hδ.trans hδΔ)
  have hΔ₀ : 0 ≤ Δ := zero_le_one.trans hΔ
  have Lpos : 0 < (3+G)*Real.log (k+1:ℕ) := mul_pos (by linarith) (by linarith)
  have hbound (t : Fin (k+1)) z j :
      |smoothInfoDensity W (k+1) (rectInput₁ (c.code k) A t) s₁ (rectInput₂ (c.code k) B t) s₂ z j| ≤
        (3+G)*Real.log (k+1:ℕ) := by
    apply (smoothInfoDensity_abs_le W (Nat.succ_pos k) (rectInput₁_isPMF _ _ hA _)
      (rectInput₂_isPMF _ _ hB _) hs.first_pmf hs.second_pmf hw hw' hW hm₁ hm₁' h₁ hm₂ hm₂' h₂ z j).trans
    change 2*Real.log (k+1:ℕ)+G ≤ (3+G)*Real.log (k+1:ℕ)
    nlinarith [mul_nonneg hG (sub_nonneg.mpr hlog)]
  have htest := (congrArg (fun η => rectProductTestBound W (c.code k) A B η) hη).mp (r k).product_bound
  have hmain := rect_smoothed_divergence_budget W (c.code k) α hn hA hB hp htest
    hs.first_pmf hs.second_pmf hf₁ hf₂ Lpos hbound
  change blockLengthReal k*weightedCapacity W α-K*sqrtBlock k ≤ weightedLogSize α.1 A.card B.card at hlo
  change α.1*D+S ≤ blockLengthReal k*weightedCapacity W α - weightedLogSize α.1 A.card B.card -
    Real.log p + ((3+G)*Real.log (k+1:ℕ))*(F/p*δ) + 2/(k+1:ℕ) + α.1/(p*(k+1:ℕ)) at hmain
  have hlogp : -Real.log p ≤ |Real.log p₀| * Δ :=
    (neg_le_neg (Real.log_le_log hp₀ hpmin)).trans ((neg_le_abs _).trans
      (le_mul_of_one_le_right (abs_nonneg _) hΔ))
  have hrate := mul_le_mul_of_nonneg_left (hδ.trans hδΔ) hK
  have h₃ : ((3+G)*Real.log (k+1:ℕ))*(F/p*δ) ≤ ((3+G)*(F/p₀))*Δ := by
    calc
      _ = (3+G)*(F/p)*Δ := by dsimp [Δ,smoothedRectScale,δ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hF hp₀ hpmin) (by linarith)) hΔ₀
  have h₄ : (2:ℝ)/(k+1:ℕ) ≤ 2*Δ :=
    (div_le_self (by norm_num) hn₁).trans (le_mul_of_one_le_right (by norm_num) hΔ)
  have h₅ : α.1/(p*(k+1:ℕ)) ≤ (1/p₀)*Δ := by
    have hd : p₀ ≤ p*(k+1:ℕ) := hpmin.trans (le_mul_of_one_le_right hp.le hn₁)
    calc
      _ ≤ 1/(p*(k+1:ℕ)) := div_le_div_of_nonneg_right α.2.2 (by positivity)
      _ ≤ 1/p₀ := div_le_div_of_nonneg_left zero_le_one hp₀ hd
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hΔ
  have hS : 0 ≤ S := rectDeficit_nonneg (c.code k) hA hB
  have hcomb : α.1*(D+S) ≤ C*Δ := by
    dsimp only [C]
    have hαS := mul_nonneg (sub_nonneg.mpr α.2.2) hS
    nlinarith only [hmain,hlo,hrate,hlogp,h₃,h₄,h₅,hαS]
  change D+S ≤ (C/α.1)*Δ
  rw [div_mul_eq_mul_div,le_div_iff₀ α.2.1]
  linarith only [hcomb]

/-- A common constant for all optimizing codes and selected rectangles in
the generalized-adder argument, including channels with zero entries. -/
theorem uniform_smoothed_divergence_and_deficit
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ}
    (hs : IsUniqueProductMaximizer W α s₁ s₂) (hg : positiveGap W s₁ s₂)
    (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) (inner : ScarlettLocalInnerBound W ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop, ∀ (c : OptimalCodeSequence W ε α) (r : RectangleSequence c),
      rectOutputDivergence W (c.code k) (r k).first (r k).second +
        rectDeficit W α (c.code k) (r k).first (r k).second ≤ K*smoothedRectScale (k+1) := by
  let P := fun (e : RectangleExperiment W ε α) (k : ℕ) (K : ℝ) =>
    rectOutputDivergence W (e.1.code k) (e.2 k).first (e.2 k).second +
      rectDeficit W α (e.1.code k) (e.2 k).first (e.2 k).second ≤ K*smoothedRectScale (k+1)
  apply uniform_rectangle_bound P _ (fun _ _ _ => Iff.rfl)
    (fun e => rectangle_smoothed_divergence_and_deficit_le e.1 e.2 hs hg hf₁ hf₂ inner)
  intro e k a b hab h
  exact h.trans (mul_le_mul_of_nonneg_right hab (smoothedRectScale_nonneg (k+1)))

/-- The same logarithmic loss in the number of positions outside any fixed
neighborhood of the optimal input marginals. -/
theorem uniform_smoothed_bad_positions
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ}
    (hs : IsUniqueProductMaximizer W α s₁ s₂) (hg : positiveGap W s₁ s₂)
    (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) (inner : ScarlettLocalInnerBound W ε)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop, ∀ (c : OptimalCodeSequence W ε α) (r : RectangleSequence c),
      ((badPositions s₁ s₂ (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card : ℝ) ≤ K*smoothedRectScale (k+1) := by
  obtain ⟨K,hK,hu⟩ := uniform_smoothed_divergence_and_deficit hs hg hf₁ hf₂ inner
  obtain ⟨J,hJ,hcount⟩ := badPosition_count_le_deficit W α hs hρ
  refine ⟨J*K,mul_nonneg hJ hK,?_⟩
  filter_upwards [hu] with k hk
  intro c r
  let A := (r k).first
  let B := (r k).second
  have hA := (r k).first_nonempty
  have hB := (r k).second_nonempty
  have hD := rectOutputDivergence_nonneg_support W (c.code k) A B hA hB
    ((sub_pos.mpr ε.2.2).trans_le (r k).success_ge)
  have hS : rectDeficit W α (c.code k) A B ≤ K*smoothedRectScale (k+1) :=
    (le_add_of_nonneg_left hD).trans (hk c r)
  calc
    _ ≤ J*rectDeficit W α (c.code k) A B := hcount (k+1) _ _
      (rectInput₁_isPMF _ _ hA) (rectInput₂_isPMF _ _ hB)
    _ ≤ J*(K*smoothedRectScale (k+1)) := mul_le_mul_of_nonneg_left hS hJ
    _ = _ := (mul_assoc ..).symm

end
end DMMAC

