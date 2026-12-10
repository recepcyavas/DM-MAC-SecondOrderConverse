import DMMACProof.AdderConverseReduction

/-! Logarithmic factors multiplying the retained-cell mean-energy budget. -/
namespace DMMAC
open Filter Topology Asymptotics
noncomputable section

theorem adder_beta_log_budget_normalized (i j : ℕ) :
    Tendsto (fun n : ℕ => (rectBeta n)^i*(Real.log n)^j*smoothedRectScale n/(n:ℝ))
      atTop (𝓝 0) := by
  refine (log_pow_over_rpow_tendsto (5*i+j+3) (show (0:ℝ)<1/2 by norm_num)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.2 hn'
  have hsq := Real.sq_sqrt hn'.le
  rw [← Real.sqrt_eq_rpow,pow_add,pow_add,pow_mul,smoothedRectScale,rectBeta,rectDelta]
  field_simp
  linear_combination -(Real.log (n:ℝ))^(5*i+j+3)*hsq

theorem adder_beta_log_normalized_of_isBigO {G : ℕ → ℝ}
    (hG : ∀ᶠ k in atTop, 0 ≤ G k)
    (h : G =O[atTop] (fun k => smoothedRectScale (k+1))) (i j : ℕ) :
    Tendsto (fun k => (rectBeta (k+1))^i*(Real.log (k+1:ℕ))^j*G k/((k+1:ℕ):ℝ))
      atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := isBigO_iff.1 h
  have hu := ((adder_beta_log_budget_normalized i j).comp (tendsto_add_atTop_nat 1)).const_mul |K|
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hG] with k hk
    have hβ : 0 ≤ rectBeta (k+1) := by unfold rectBeta; positivity
    have hlog := Real.log_natCast_nonneg (k+1)
    positivity
  · filter_upwards [hG,hK] with k hGk hKk
    simp only [Real.norm_eq_abs,abs_of_nonneg hGk,abs_of_nonneg (smoothedRectScale_nonneg _)] at hKk
    have hβ : 0 ≤ rectBeta (k+1) := by unfold rectBeta; positivity
    have hs : 0 ≤ smoothedRectScale (k+1) := smoothedRectScale_nonneg _
    have hcost : G k ≤ |K| * smoothedRectScale (k+1) :=
      hKk.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hs)
    have hg := mul_le_mul_of_nonneg_left hcost (show
      0 ≤ (rectBeta (k+1))^i*(Real.log (k+1:ℕ))^j by positivity)
    refine (div_le_div_of_nonneg_right hg (Nat.cast_nonneg _)).trans_eq ?_
    simp only [Function.comp_apply]
    ring

end
end DMMAC
