import DMMACProof.OutputCorrelationRates

/-! The normalization in the conclusion of the cubic variance bound. -/
namespace DMMAC
open Filter Topology
noncomputable section

private theorem theta_rate (θ : ℕ → ℝ) (K : ℝ)
    (h₀ : ∀ᶠ n in atTop, 0 ≤ θ n)
    (hθ : ∀ᶠ n in atTop, θ n ≤ K*rectDelta n*Real.log n) :
    Tendsto (fun n : ℕ => rectBeta n^4*θ n/(n:ℝ)) atTop (𝓝 0) := by
  have hlim := (log_pow_over_rpow_tendsto 23 (r := 1/2) (by norm_num)).const_mul K
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [h₀] with n hn
    exact div_nonneg (mul_nonneg (pow_nonneg (by unfold rectBeta; positivity) _) hn) (Nat.cast_nonneg _)
  · filter_upwards [hθ, eventually_gt_atTop (0:ℕ)] with n h hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    calc
      _ ≤ rectBeta n^4*(K*rectDelta n*Real.log n)/(n:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hn'.le
      _ = _ := by
        rw [← Real.sqrt_eq_rpow]
        have hs := Real.sqrt_pos.2 hn'
        have hfrac : Real.sqrt (n:ℝ)/(n:ℝ) = 1/Real.sqrt (n:ℝ) :=
          (div_eq_div_iff hn'.ne' hs.ne').2 (by rw [← pow_two,Real.sq_sqrt hn'.le,one_mul])
        calc
          _ = K*(Real.log n)^23*(Real.sqrt (n:ℝ)/(n:ℝ)) := by unfold rectBeta rectDelta; ring
          _ = _ := by rw [hfrac]; ring

/-- Both variance terms in Appendix D vanish after division by the square
of blocklength, once the offset energies have the bounds in the main proof. -/
theorem cubic_variance_rate (V offsetEnergy θ : ℕ → ℝ) (C K : ℝ)
    (hV : ∀ᶠ n in atTop, 0 ≤ V n)
    (hoffset₀ : ∀ᶠ n in atTop, 0 ≤ offsetEnergy n)
    (hθ₀ : ∀ᶠ n in atTop, 0 ≤ θ n)
    (hoffset : Tendsto (fun n : ℕ => rectBeta n^4*offsetEnergy n/(n:ℝ)) atTop (𝓝 0))
    (hθ : ∀ᶠ n in atTop, θ n ≤ K*rectDelta n*Real.log n)
    (h : ∀ᶠ n in atTop,
      V n ≤ C*((n:ℝ)*rectBeta n^5 + (n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n^3 +
        (n:ℝ)*rectBeta n^3*offsetEnergy n + (n:ℝ)*rectBeta n^4*θ n)) :
    Tendsto (fun n : ℕ => V n/(n:ℝ)^2) atTop (𝓝 0) := by
  have hA : Tendsto (fun n : ℕ => rectBeta n^5/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [rectBeta, ← pow_mul, show (5:ℕ)*5 = 25 by decide, Real.rpow_one] using
      log_pow_over_rpow_tendsto 25 (r := 1) (by norm_num)
  have hB : Tendsto (fun n : ℕ => rectBeta n^3/(n:ℝ)^(1/4:ℝ)) atTop (𝓝 0) := by
    simpa only [rectBeta, ← pow_mul, show (5:ℕ)*3 = 15 by decide] using
      log_pow_over_rpow_tendsto 15 (r := 1/4) (by norm_num)
  have hC : Tendsto (fun n : ℕ => rectBeta n^3*offsetEnergy n/(n:ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hoffset
    · filter_upwards [hoffset₀] with n hn
      exact div_nonneg (mul_nonneg (pow_nonneg (by unfold rectBeta; positivity) _) hn) (Nat.cast_nonneg _)
    · filter_upwards [hoffset₀, rectBeta_tendsto_top.eventually_ge_atTop 1] with n hn hβ
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hn
      calc
        rectBeta n^3 ≤ rectBeta n^3*rectBeta n :=
          le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hβ) _) hβ
        _ = rectBeta n^4 := (pow_succ (rectBeta n) 3).symm
  have hD := theta_rate θ K hθ₀ hθ
  have hcap :=
    (((hA.add hB).add hC).add hD).const_mul C
  simp only [add_zero,mul_zero] at hcap
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcap
  · filter_upwards [hV] with n hn
    exact div_nonneg hn (sq_nonneg _)
  · filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n hn hn₀
    have hn' : (0:ℝ) < n := by exact_mod_cast hn₀
    calc
      _ ≤ C*((n:ℝ)*rectBeta n^5 + (n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n^3 +
        (n:ℝ)*rectBeta n^3*offsetEnergy n + (n:ℝ)*rectBeta n^4*θ n)/(n:ℝ)^2 :=
        div_le_div_of_nonneg_right hn (sq_nonneg _)
      _ = _ := by
        have hpow : (n:ℝ)^(3/4:ℝ)*(n:ℝ)^(1/4:ℝ) = n := by
          rw [← Real.rpow_add hn']
          norm_num
        have hp := (Real.rpow_pos_of_pos hn' (1/4:ℝ)).ne'
        have hfrac : (n:ℝ)^(3/4:ℝ)/(n:ℝ) = 1/(n:ℝ)^(1/4:ℝ) :=
          (div_eq_div_iff hn'.ne' hp).2 (by rw [hpow,one_mul])
        have hmid : (n:ℝ)^(3/4:ℝ)*rectBeta n^3/(n:ℝ) = rectBeta n^3/(n:ℝ)^(1/4:ℝ) := by
          calc
            _ = rectBeta n^3*((n:ℝ)^(3/4:ℝ)/(n:ℝ)) := by ring
            _ = _ := by rw [hfrac]; ring
        have hcancel (x : ℝ) : (n:ℝ)*x/(n:ℝ)^2 = x/(n:ℝ) := by
          field_simp
        calc
          _ = C*((n:ℝ)*(rectBeta n^5 + (n:ℝ)^(3/4:ℝ)*rectBeta n^3 +
            rectBeta n^3*offsetEnergy n + rectBeta n^4*θ n)/(n:ℝ)^2) := by ring
          _ = _ := by rw [hcancel,add_div,add_div,add_div,hmid]

end
end DMMAC
