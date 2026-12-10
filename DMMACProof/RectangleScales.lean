module
public import Mathlib

/-! Blocklength scales and the logarithmic cost of the selected rectangle in Part A. -/
@[expose] public section
namespace DMMAC
open Filter Topology Asymptotics

noncomputable def rectEta (n : ℕ) : ℝ := (Real.log n)^2 / Real.sqrt n
noncomputable def rectDelta (n : ℕ) : ℝ := Real.sqrt n * (Real.log n)^2
noncomputable def rectBeta (n : ℕ) : ℝ := (Real.log n)^5

theorem n_mul_rectEta (n : ℕ) : (n : ℝ) * rectEta n = rectDelta n := by
  by_cases hn : n = 0
  · simp [hn, rectEta, rectDelta]
  have hpos : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  unfold rectEta rectDelta
  field_simp
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n)]

private theorem log_ge_one {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_three.le.trans h)

theorem sqrt_le_rectDelta {n : ℕ} (hn : 3 ≤ n) : Real.sqrt (n : ℝ) ≤ rectDelta n := by
  have h := log_ge_one hn
  exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (by nlinarith : 1 ≤ (Real.log (n:ℝ))^2)

theorem rectEta_pos {n : ℕ} (hn : 3 ≤ n) : 0 < rectEta n := by
  have hl := log_ge_one hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact div_pos (by positivity : 0 < (Real.log (n:ℝ))^2) (Real.sqrt_pos.2 hn')

theorem rectEta_tendsto_zero : Tendsto rectEta atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ)<1/2 by norm_num)).tendsto_div_nhds_zero
  change Tendsto (fun n : ℕ => (Real.log (n:ℝ))^2 / Real.sqrt (n:ℝ)) atTop (𝓝 0)
  simpa [rectEta, Real.sqrt_eq_rpow, Real.rpow_two, Function.comp_def] using
    h.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem rectEta_eventually_valid : ∀ᶠ n : ℕ in atTop, 0 < rectEta n ∧ rectEta n < 1 := by
  filter_upwards [eventually_ge_atTop 3, rectEta_tendsto_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn h
  exact ⟨rectEta_pos hn, h⟩

/-- For all large n, the bound from Tan's selection is at most 6√n/log n. -/
theorem rectLoss_eventually_le : ∀ᶠ n : ℕ in atTop,
    (⌈3 / rectEta n⌉₊ : ℝ) * Real.log (3 / rectEta n) ≤
      6 * (Real.sqrt n / Real.log n) := by
  filter_upwards [rectEta_eventually_valid, eventually_ge_atTop 9] with n heta hn
  have hlog := log_ge_one (by omega : 3 ≤ n)
  have hl : 0 < Real.log (n:ℝ) := by linarith
  have hs : (3:ℝ) ≤ Real.sqrt n := (Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 9 ≤ n)))
  have he : (1:ℝ) ≤ 3 / rectEta n := (le_div_iff₀ heta.1).2 (by linarith [heta.2])
  have hc : (⌈3 / rectEta n⌉₊ : ℝ) ≤ 2 * (3 / rectEta n) :=
    (Nat.ceil_lt_add_one (a := 3 / rectEta n) (by positivity)).le.trans (by linarith)
  have hid : 3 / rectEta n = 3 * Real.sqrt n / (Real.log n)^2 := by
    simp [rectEta, div_eq_mul_inv, mul_comm, mul_left_comm]
  have hbase : 3 / rectEta n ≤ (n:ℝ) := by
    rw [hid, div_le_iff₀ (sq_pos_of_pos hl)]
    calc
      3 * Real.sqrt n ≤ (Real.sqrt n)^2 := by nlinarith [Real.sqrt_nonneg (n:ℝ)]
      _ = n := Real.sq_sqrt (Nat.cast_nonneg n)
      _ ≤ (n:ℝ) * (Real.log n)^2 := le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith)
  calc
    _ ≤ (2 * (3/rectEta n)) * Real.log n := mul_le_mul hc
      (Real.log_le_log (by linarith) hbase) (Real.log_nonneg he) (by linarith)
    _ = _ := by rw [hid]; field_simp; ring

theorem root_div_log_littleO : (fun n : ℕ => Real.sqrt n / Real.log n) =o[atTop] (fun n : ℕ => Real.sqrt n) := by
  have hinv : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply (isLittleO_iff_tendsto' _).2
  · refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    field_simp
  · exact Eventually.of_forall fun n hn => by simp [hn]

end DMMAC
