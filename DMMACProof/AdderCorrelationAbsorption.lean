import DMMACProof.OutputCorrelationRates

/-! The final finite inequality and the logarithmic scales in Lemma 14. -/
namespace DMMAC

open Filter Topology
noncomputable section

/-- Combine the cubic variational bound with the mean lower bound, moment
bound, and the rectangle's comparison of the two row-product averages. -/
theorem adder_row_energy_absorb {p β a b D G U P PS R E : ℝ}
    (hp : 0 < p) (hβ : 0 < β) (ha : 0 < a) (hb : 0 < b)
    (hupper : ∀ τ > 0, τ*G - τ^2*a*U/2 ≤ D)
    (hlower : PS/27 - R ≤ G) (hmoment : U ≤ b*β^2*P/p)
    (htransfer : |PS-P| ≤ E) :
    P ≤ 54*(27*a*b*β^2*D/p + R) + 2*E := by
  let τ := p/(27*a*b*β^2)
  have hτ : 0 < τ := div_pos hp (by positivity)
  have hupper' : G ≤ D/τ + τ*a*U/2 := by
    have h := hupper τ hτ
    calc
      G = (τ*G)/τ := by field_simp
      _ ≤ (D+τ^2*a*U/2)/τ := div_le_div_of_nonneg_right (by linarith only [h]) hτ.le
      _ = D/τ + τ*a*U/2 := by field_simp
  have hpen : τ*a*U/2 ≤ P/54 := by
    calc
      _ ≤ τ*a*(b*β^2*P/p)/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmoment (mul_nonneg hτ.le ha.le))
          (by norm_num)
      _ = _ := by dsimp only [τ]; field_simp <;> ring
  have hbudget : D/τ = 27*a*b*β^2*D/p := by
    dsimp only [τ]
    field_simp <;> ring
  rw [hbudget] at hupper'
  have habs := (abs_le.mp htransfer).1
  linarith only [hlower,hupper',hpen,habs]

/-- The larger divergence scale in the zero-transition proof still absorbs
each fixed power of the logarithmic covariance factor. -/
theorem adder_beta_budget_normalized (k : ℕ) :
    Tendsto (fun n : ℕ => (rectBeta n)^k * (rectDelta n * Real.log n) / (n:ℝ)) atTop (𝓝 0) := by
  refine (log_pow_over_rpow_tendsto (5*k+3) (show (0:ℝ)<1/2 by norm_num)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he : (Real.log (n:ℝ))^(5*k+3) =
      ((Real.log (n:ℝ))^5)^k * (Real.log (n:ℝ))^2 * Real.log (n:ℝ) := by
    rw [pow_add,pow_mul]
    ring
  rw [← Real.sqrt_eq_rpow,he,rectBeta,rectDelta]
  field_simp
  linear_combination -(Real.log (n:ℝ))^(5*k+3) * Real.sq_sqrt hpos.le

/-- The square-root offset costs of the three-position comparison vanish. -/
theorem adder_offset_error_normalized (k : ℕ) :
    Tendsto (fun n : ℕ => Real.sqrt
      ((rectBeta n)^k * ((n:ℝ) * (rectDelta n * Real.log n))) / (n:ℝ)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.continuousAt.tendsto.comp (adder_beta_budget_normalized k))
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have h₀ : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hbase : 0 ≤ (rectBeta n)^k * ((n:ℝ) * (rectDelta n * Real.log n)) := by
    unfold rectBeta rectDelta
    positivity
  change Real.sqrt ((rectBeta n)^k*(rectDelta n * Real.log n)/(n:ℝ)) = _
  have he : (rectBeta n)^k * (rectDelta n * Real.log n)/(n:ℝ) =
      ((rectBeta n)^k*((n:ℝ)*(rectDelta n*Real.log n)))/(n:ℝ)^2 := by
    field_simp
  rw [he,Real.sqrt_div hbase,Real.sqrt_sq h₀.le]

end
end DMMAC
