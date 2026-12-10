import DMMACProof.PartitionRates

/-! The rates used to close the output-energy estimate. -/
namespace DMMAC
open Filter Topology Asymptotics
noncomputable section

theorem log_pow_over_rpow_tendsto (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (Real.log n)^k / (n:ℝ)^r) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hr).tendsto_div_nhds_zero
  simpa only [Function.comp_def,Real.rpow_natCast] using
    h.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem log_pow_le_rpow_eventually (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, (Real.log n)^k ≤ (n:ℝ)^r := by
  filter_upwards [(log_pow_over_rpow_tendsto k hr).eventually (gt_mem_nhds zero_lt_one),
    eventually_ge_atTop 1] with n hn hN
  have hpos : 0 < (n:ℝ)^r := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
  exact ((div_lt_iff₀ hpos).1 hn).le.trans_eq (one_mul _)

theorem rectBeta_tendsto_top : Tendsto rectBeta atTop atTop := by
  exact (tendsto_pow_atTop (by norm_num : (5:ℕ) ≠ 0)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

set_option maxHeartbeats 900000 in
theorem output_variance_rate (d₁ d₂ : ℝ) (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂) :
    let c := 2*(d₁+d₂)
    let K := (16+32*(d₁+d₂))*c^2 +(16+2*(d₁^2+d₂^2))*(2*c)
    ∀ᶠ n : ℕ in atTop,
      let w := (n:ℝ)^(3/4:ℝ)
      let β := rectBeta n
      (16+32*(d₁+d₂)*β)*(n:ℝ)*(c*β)^2 +
        (16+2*w*(d₁^2+d₂^2))*(2*c*β*n) ≤ K*((n:ℝ)*w*β) := by
  intro c K
  filter_upwards [rectBeta_tendsto_top.eventually_ge_atTop (1:ℝ),
    log_pow_le_rpow_eventually 10 (by norm_num : (0:ℝ)<3/4), eventually_ge_atTop 1] with n hb hx hn
  dsimp only
  let β := rectBeta n
  let w := (n:ℝ)^(3/4:ℝ)
  let D := d₁+d₂
  let S := d₁^2+d₂^2
  have hβ : 1 ≤ β := hb
  have hβw : β^2 ≤ w := by simpa [β,w,rectBeta,← pow_mul] using hx
  have hw : 1 ≤ w := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ha : 16+32*D*β ≤ (16+32*D)*β := by nlinarith only [hβ]
  have hh : 16+2*w*S ≤ (16+2*S)*w := by nlinarith only [hw]
  change (16+32*D*β)*(n:ℝ)*(c*β)^2+(16+2*w*S)*(2*c*β*n) ≤ K*((n:ℝ)*w*β)
  calc
    _ ≤ ((16+32*D)*β)*(n:ℝ)*(c*β)^2+((16+2*S)*w)*(2*c*β*n) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hh (by positivity))
    _ = ((16+32*D)*c^2*((n:ℝ)*β))*β^2+((16+2*S)*w)*(2*c*β*n) := by ring
    _ ≤ ((16+32*D)*c^2*((n:ℝ)*β))*w+((16+2*S)*w)*(2*c*β*n) :=
      add_le_add (mul_le_mul_of_nonneg_left hβw (by positivity)) le_rfl
    _ = _ := by dsimp [D,S,K]; ring

private theorem beta_delta_normalized :
    Tendsto (fun n : ℕ => rectBeta n * rectDelta n / (n:ℝ)) atTop (𝓝 0) := by
  refine (log_pow_over_rpow_tendsto 7 (by norm_num : (0:ℝ)<1/2)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs := Real.sqrt_pos.2 hpos
  rw [← Real.sqrt_eq_rpow,rectBeta,rectDelta]
  field_simp
  linear_combination -(Real.log n)^7 * (Real.sq_sqrt hpos.le)

private theorem sqrt_variance_normalized :
    Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n) / (n:ℝ)) atTop (𝓝 0) := by
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp
    (log_pow_over_rpow_tendsto 5 (by norm_num : (0:ℝ)<1/4))
  rw [Real.sqrt_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  change Real.sqrt (rectBeta n / (n:ℝ)^(1/4:ℝ)) = _
  have he : rectBeta n / (n:ℝ)^(1/4:ℝ) = ((n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n)/(n:ℝ)^2 := by
    apply (div_eq_div_iff (Real.rpow_pos_of_pos hpos _).ne' (sq_pos_of_pos hpos).ne').2
    have hpow : (n:ℝ)^(3/4:ℝ)*(n:ℝ)^(1/4:ℝ) = n := by
      rw [← Real.rpow_add hpos]
      norm_num
    calc
      _ = (n:ℝ)*((n:ℝ)^(3/4:ℝ)*(n:ℝ)^(1/4:ℝ))*rectBeta n := by rw [hpow]; ring
      _ = _ := by ring
  rw [he, Real.sqrt_div (by unfold rectBeta; positivity), Real.sqrt_sq hpos.le]


theorem outputCorrelation_normalized_errors (a b : ℝ) :
    Tendsto (fun n : ℕ => (a*(rectBeta n*rectDelta n) +
      b*Real.sqrt ((n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n))/(n:ℝ)) atTop (𝓝 0) := by
  have h₁ := beta_delta_normalized.const_mul a
  have h₂ := sqrt_variance_normalized.const_mul b
  simpa [add_div,mul_div_assoc] using h₁.add h₂

end
end DMMAC
