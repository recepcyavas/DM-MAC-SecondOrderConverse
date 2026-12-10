import DMMACProof.RectangleScales

/-! Rates appearing in the entropy accounting at the end of Appendix A. -/
namespace DMMAC
open Filter Topology Asymptotics
noncomputable section

def partitionLevel (n : ℕ) : ℝ := (n:ℝ)^(3/8:ℝ) / Real.sqrt 2
def partitionLog (n : ℕ) : ℝ := 1 + Real.log (64*(n:ℝ)^(5/4:ℝ))
def partitionEntropyScale (n : ℕ) : ℝ := Real.sqrt n / (Real.log n)^3

private theorem log_power_eventually (i : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, (Real.log n)^i ≤ (n:ℝ)^r := by
  have h := (isLittleO_log_rpow_rpow_atTop (i:ℝ) hr).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 0]
    with n hn hlog
  change 0 ≤ Real.log (n:ℝ) at hlog
  simpa [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg hlog,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)] using hn

private theorem eighth_pow (n i : ℕ) :
    ((n:ℝ)^(1/8:ℝ))^i = (n:ℝ)^((i:ℝ)/8) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1
  ring

theorem partitionLevel_pos {n : ℕ} (hn : 0 < n) : 0 < partitionLevel n := by
  unfold partitionLevel
  positivity

theorem partitionLevel_sq (n : ℕ) : 2*(partitionLevel n)^2 = (n:ℝ)^(3/4:ℝ) := by
  rw [partitionLevel,div_pow,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num
  ring

theorem partitionLog_calibration {n : ℕ} (hn : 0 < n) :
    1+Real.log (8*(2*(n:ℝ))^2/(partitionLevel n)^2) = partitionLog n := by
  unfold partitionLog
  congr 2
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (div_eq_iff (sq_pos_of_pos (partitionLevel_pos hn)).ne').2
  have hpow : (n:ℝ)^(5/4:ℝ) * (n:ℝ)^(3/4:ℝ) = (n:ℝ)^2 := by
    rw [← Real.rpow_add hpos]; norm_num
  rw [← partitionLevel_sq n] at hpow
  linarith only [hpow]

/-- Quantitative consequences of the scales, uniform for arbitrary entropies and energies. -/
theorem partition_entropy_rates {c K K₀ : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (hK₀ : 0 ≤ K₀) :
    ∃ KH KΦ : ℝ, 0 ≤ KH ∧ 0 ≤ KΦ ∧ ∀ᶠ n : ℕ in atTop, ∀ H Φ : ℝ,
      0 ≤ H → 0 ≤ Φ → Φ ≤ K*(rectDelta n + H) →
      H ≤ K₀*Real.log n + (c/rectBeta n + 2*partitionLog n/partitionLevel n)*Φ +
          (partitionLog n/(partitionLevel n)^2)*(8*rectBeta n*n) →
      H ≤ KH*partitionEntropyScale n ∧ Φ ≤ KΦ*rectDelta n := by
  let A := c+264
  let KH := 2*(K₀+A*K+1056)
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hKH : 0 ≤ KH := by dsimp [KH]; positivity
  refine ⟨KH,K*(1+KH),hKH,by positivity,?_⟩
  have logGrow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1, logGrow.eventually_ge_atTop (max 1 (2*A*K)),
    log_power_eventually 6 (show (0:ℝ)<3/8 by norm_num),
    log_power_eventually 9 (show (0:ℝ)<1/4 by norm_num),
    log_power_eventually 4 (show (0:ℝ)<1/2 by norm_num)] with n hn hlog h6 h9 h4
  let L := Real.log (n:ℝ)
  let u := (n:ℝ)^(1/8:ℝ)
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hu : 0 < u := Real.rpow_pos_of_pos hx _
  have hL : 1 ≤ L := (le_max_left _ _).trans hlog
  have hL0 : 0 < L := by linarith
  have e₈ : (n:ℝ) = u^8 := by simpa [u] using (eighth_pow n 8).symm
  have e₄ : Real.sqrt (n:ℝ) = u^4 := by
    rw [Real.sqrt_eq_rpow,show u^4 = (n:ℝ)^((4:ℝ)/8) from eighth_pow n 4]
    norm_num
  have e₃ : partitionLevel n = u^3/Real.sqrt 2 := by
    unfold partitionLevel; rw [eighth_pow]; norm_num
  have hu₃ : L^6 ≤ u^3 := by rw [eighth_pow]; exact h6
  have hu₂ : L^9 ≤ u^2 := by
    rw [eighth_pow]; convert h9 using 1; norm_num [L]
  have hu₄ : L^4 ≤ u^4 := by
    simpa only [←e₄,Real.sqrt_eq_rpow,L] using h4
  have hr : 0 < Real.sqrt 2 := by positivity
  have hrsq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hℓ : partitionLog n ≤ 66*L := by
    rw [partitionLog, Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx _).ne', Real.log_rpow hx]
    have := Real.log_le_sub_one_of_pos (show 0 < (64:ℝ) by norm_num)
    change 1 + (Real.log 64 + 5/4 * L) ≤ 66*L
    linarith
  have hcoef : c/rectBeta n + 2*partitionLog n/partitionLevel n ≤ A/L^5 := by
    rw [e₃]
    have h : (2*partitionLog n/(u^3/Real.sqrt 2))*L^5 ≤ 264 := by
      rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc _ ≤ 2*(66*L)*Real.sqrt 2*L^5 := by gcongr
           _ ≤ 2*(66*L)*2*L^5 := by gcongr; nlinarith
           _ = 264*L^6 := by ring
           _ ≤ _ := by linarith
    change c/L^5 + _ ≤ _
    apply (le_div_iff₀ (by positivity)).2
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    dsimp [A]; linarith
  have htail : (partitionLog n/(partitionLevel n)^2)*(8*rectBeta n*n) ≤ 1056*(u^4/L^3) := by
    rw [e₃]
    change (partitionLog n/(u^3/Real.sqrt 2)^2)*(8*L^5*(n:ℝ)) ≤ _
    rw [e₈]
    have he : partitionLog n / (u ^ 3 / Real.sqrt 2)^2 * (8*L^5*u^8) =
        16 * partitionLog n * L^5 * u^2 := by field_simp; rw [hrsq]; ring
    rw [he, ←mul_div_assoc, le_div_iff₀ (by positivity)]
    calc _ ≤ (16*(66*L)*L^5*u^2)*L^3 := by gcongr
         _ = 1056*L^9*u^2 := by ring
         _ ≤ 1056*u^2*u^2 := by gcongr
         _ = _ := by ring
  have hlogsmall : L ≤ u^4 / L^3 := (le_div_iff₀ (by positivity)).2 (by nlinarith only [hu₄])
  have hbeta : 2*A*K ≤ L^5 := ((le_max_right _ _).trans hlog).trans (by
    exact le_self_pow₀ hL (by decide : 5 ≠ 0))
  intro H Φ hH hΦ hp hcost
  have hδ : rectDelta n = u^4*L^2 := by rw [rectDelta,e₄]
  have hscale : partitionEntropyScale n = u^4/L^3 := by rw [partitionEntropyScale,e₄]
  have hmain : H ≤ K₀*(u^4/L^3) + (A/L^5)*(K*(u^4*L^2+H)) + 1056*(u^4/L^3) := by
    rw [hδ] at hp
    exact hcost.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hlogsmall hK₀)
      (mul_le_mul hcoef hp hΦ (by positivity))) htail)
  have hs : (A/L^5)*(K*(u^4*L^2+H)) =
      (A*K)*(u^4/L^3) + ((A*K)/L^5)*H := by field_simp
  rw [hs] at hmain
  have hhalf : (A*K)/L^5 ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have habs := mul_le_mul_of_nonneg_right hhalf hH
  have hfin : H ≤ KH*(u^4/L^3) := by dsimp [KH]; linarith
  refine ⟨hscale ▸ hfin, ?_⟩
  have hsd : u^4/L^3 ≤ rectDelta n := by
    rw [hδ]
    calc _ ≤ u^4 := div_le_self (by positivity) (one_le_pow₀ hL)
         _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
  have hH' := hfin.trans (mul_le_mul_of_nonneg_left hsd hKH)
  exact hp.trans (by nlinarith [mul_le_mul_of_nonneg_left hH' hK])

end
end DMMAC
