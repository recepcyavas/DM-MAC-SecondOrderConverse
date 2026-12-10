import DMMACProof.AdderCorrelationLimit
import DMMACProof.CubicVarianceRates

/-! Each term in the retained cubic bound is sublinear at the adder scales. -/
namespace DMMAC
open Filter Topology
noncomputable section

private theorem downscale_log_power {F : ℕ → ℝ} (i j : ℕ) (hij : i ≤ j)
    (h₀ : ∀ᶠ n in atTop, 0 ≤ F n)
    (h : Tendsto (fun n => rectBeta n^j*F n/(n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => rectBeta n^i*F n/(n:ℝ)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [h₀] with n hn
    exact div_nonneg (mul_nonneg (pow_nonneg (by unfold rectBeta; positivity) _) hn) (Nat.cast_nonneg _)
  · filter_upwards [h₀,rectBeta_tendsto_top.eventually_ge_atTop 1] with n hn hβ
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hβ hij) hn) (Nat.cast_nonneg _)

private theorem sqrt_cost_normalize {n b c F : ℝ} (hn : 0 < n) (hb : 0 ≤ b) :
    b*Real.sqrt (c*n*F)/n = Real.sqrt (b^2*c*F/n) := by
  rw [show c*n*F = n^2*(c*F/n) by field_simp <;> ring,
    show b^2*c*F/n = b^2*(c*F/n) by ring]
  rw [Real.sqrt_mul (sq_nonneg n),Real.sqrt_sq hn.le,Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq hb]
  field_simp <;> ring

/-- The explicit finite right side of the cubic proof, rescaled by n. -/
theorem adder_cubic_envelope_normalized (F : ℕ → ℝ)
    (p₀ C M cV KΘ KD : ℝ) (hp₀ : 0 < p₀) (hcV : 0 ≤ cV) (hKΘ : 0 ≤ KΘ)
    (hF₀ : ∀ᶠ n in atTop, 0 ≤ F n)
    (hF : Tendsto (fun n => rectBeta n^4*F n/(n:ℝ)) atTop (𝓝 0)) :
    let D := fun n => KD*(rectDelta n*Real.log n)
    let Θ := fun n => KΘ*(rectDelta n*Real.log n)
    let E₁ := fun n : ℕ => (n:ℝ)*(rectBeta n*rectBeta n*(4*rectEta n/p₀))
    let E₂ := fun n : ℕ => (3*(n:ℝ))*(rectBeta n*(4*rectEta n/p₀))
    let V := fun n : ℕ => cV*((n:ℝ)*rectBeta n^5+(n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n^3 +
        (n:ℝ)*rectBeta n^3*(F n+E₂ n)+(n:ℝ)*rectBeta n^4*Θ n)
    Tendsto (fun n : ℕ => (54*(27*(2*C)^2*M^2*rectBeta n^2*D n/p₀+
      (2/27:ℝ)*F n+(2*rectBeta n)*Real.sqrt ((2*rectBeta n*(n:ℝ))*F n)+
      (4*rectBeta n)*Real.sqrt (((2*rectBeta n)^2*(n:ℝ))*(Θ n/p₀))+
      Real.sqrt (V n/p₀))+2*E₁ n)/(n:ℝ)) atTop (𝓝 0) := by
  intro D Θ E₁ E₂ V
  have hF3 := downscale_log_power (F := F) 3 4 (by decide) hF₀ hF
  have hFq := downscale_log_power (F := F) 0 4 (by decide) hF₀ hF
  simp only [pow_zero,one_mul] at hFq
  have he1 : Tendsto (fun n => E₁ n/(n:ℝ)) atTop (𝓝 0) := by
    have ht := (adder_beta_transfer_rate 2).const_mul (4/p₀)
    simp only [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    dsimp [E₁]
    field_simp <;> ring
  have he2 : Tendsto (fun n => rectBeta n^4*E₂ n/(n:ℝ)) atTop (𝓝 0) := by
    have ht := (adder_beta_transfer_rate 5).const_mul (12/p₀)
    simp only [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnn : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    dsimp [E₂]
    field_simp <;> ring
  have hoff : Tendsto (fun n => rectBeta n^4*(F n+E₂ n)/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [← add_div, ← mul_add, add_zero] using hF.add he2
  have hθ0 : ∀ᶠ n in atTop, 0 ≤ Θ n := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hl : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    dsimp [Θ,rectDelta]
    positivity
  have hO0 : ∀ᶠ n in atTop, 0 ≤ F n+E₂ n := by
    filter_upwards [hF₀] with n hn
    dsimp [E₂,rectBeta,rectEta]
    positivity
  have hV0 : ∀ᶠ n in atTop, 0 ≤ V n := by
    filter_upwards [hO0,hθ0] with n ho hh
    dsimp [V]
    have hb : 0 ≤ rectBeta n := by unfold rectBeta; positivity
    positivity
  have hVrate := cubic_variance_rate V (fun n => F n+E₂ n) Θ cV KΘ hV0 hO0 hθ0 hoff
    (Eventually.of_forall fun n => by dsimp [Θ]; rw [← mul_assoc])
    (Eventually.of_forall fun n => le_rfl)
  have hD : Tendsto (fun n => (27*(2*C)^2*M^2*rectBeta n^2*D n/p₀)/(n:ℝ)) atTop (𝓝 0) := by
    have h := (adder_beta_budget_normalized 2).const_mul (27*(2*C)^2*M^2*KD/p₀)
    simpa only [D,mul_zero] using h.congr (fun n => by ring)
  have hQ := hFq.const_mul (2/27:ℝ)
  simp only [mul_zero] at hQ
  have hR₁ : Tendsto (fun n : ℕ =>
      (2*rectBeta n)*Real.sqrt ((2*rectBeta n*(n:ℝ))*F n)/(n:ℝ)) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (hF3.const_mul (8:ℝ))
    simp only [mul_zero,Real.sqrt_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hb : 0 ≤ rectBeta n := by unfold rectBeta; positivity
    change Real.sqrt (8*(rectBeta n^3*F n/(n:ℝ))) = _
    rw [sqrt_cost_normalize hn' (show 0 ≤ 2*rectBeta n by positivity)]
    congr 1
    ring
  have hR₂ : Tendsto (fun n : ℕ =>
      (4*rectBeta n)*Real.sqrt (((2*rectBeta n)^2*(n:ℝ))*(Θ n/p₀))/(n:ℝ)) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((adder_beta_budget_normalized 4).const_mul ((64/p₀)*KΘ))
    simp only [mul_zero,Real.sqrt_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hb : 0 ≤ rectBeta n := by unfold rectBeta; positivity
    change Real.sqrt ((64/p₀*KΘ)*(rectBeta n^4*(rectDelta n*Real.log n)/(n:ℝ))) = _
    rw [sqrt_cost_normalize hn' (show 0 ≤ 4*rectBeta n by positivity)]
    congr 1
    dsimp [Θ]
    ring
  have hR₃ : Tendsto (fun n => Real.sqrt (V n/p₀)/(n:ℝ)) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (hVrate.div_const p₀)
    simp only [zero_div,Real.sqrt_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 0,hV0] with n hn hv
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    change Real.sqrt ((V n/(n:ℝ)^2)/p₀) = _
    rw [show (V n/(n:ℝ)^2)/p₀ = (V n/p₀)/(n:ℝ)^2 by ring,
      Real.sqrt_div (div_nonneg hv hp₀.le),Real.sqrt_sq hn'.le]
  have ht := (((((hD.add hQ).add hR₁).add hR₂).add hR₃).const_mul (54:ℝ)).add (he1.const_mul 2)
  simp only [add_zero,mul_zero] at ht
  exact ht.congr (fun n => by dsimp [D,E₁,Θ,V]; ring)

end
end DMMAC
