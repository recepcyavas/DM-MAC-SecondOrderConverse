import DMMACProof.AdderCorrelationAlgebra
import DMMACProof.CovarianceColumnEnergy
import DMMACProof.AdderCorrelationAbsorption

/-! Turning the cubic mean bounds into the absolute-product limit. -/
namespace DMMAC
open InfoTheory Filter Topology
open Finset hiding expect
noncomputable section

/-- The averaged Cauchy--Schwarz reduction in (Pi). -/
theorem adder_products_limit_of_row_energy {L : ℕ → Type*} [∀ n, Fintype (L n)]
    (p : ∀ n, L n → ℝ) (hp : ∀ n, IsPMF (p n))
    (length : ℕ → ℕ) (hlen : ∀ᶠ n in atTop, 0 < length n)
    (K Q : ∀ n, L n → Fin (length n) → Fin (length n) → ℝ)
    (h : Tendsto (fun n => expect (p n) (fun l => adderRowProductEnergy (K n l) (Q n l))/(length n:ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n => expect (p n) (fun l => ∑ i, ∑ s, |K n l i s*Q n l i s|)/(length n:ℝ))
      atTop (𝓝 0) := by
  let f (n : ℕ) (l : L n) : ℝ := ∑ i, ∑ s, |K n l i s*Q n l i s|
  let P (n : ℕ) : ℝ := expect (p n) (fun l => adderRowProductEnergy (K n l) (Q n l))
  have hP (n : ℕ) : 0 ≤ P n := by
    apply expect_nonneg (hp n).nonneg
    intro l
    unfold adderRowProductEnergy adderRowSquare
    exact sum_nonneg fun i _ => mul_nonneg
      (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hf (n : ℕ) (l : L n) : 0 ≤ f n l := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hs := (Real.continuous_sqrt.continuousAt.tendsto.comp h)
  rw [Real.sqrt_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
  · exact Eventually.of_forall fun n => div_nonneg (expect_nonneg (hp n).nonneg (hf n)) (Nat.cast_nonneg _)
  · filter_upwards [hlen] with n hn
    have hpos : (0:ℝ) < length n := by exact_mod_cast hn
    change expect (p n) (f n)/(length n:ℝ) ≤ Real.sqrt (P n/(length n:ℝ))
    have he := expect_cauchy_sq (p n) (hp n).nonneg (f n) (fun _ => 1)
    simp only [mul_one,one_pow,expect_const (hp n)] at he
    have hbound (l : L n) : (f n l)^2 ≤ (length n:ℝ)*adderRowProductEnergy (K n l) (Q n l) := by
      simpa [f] using adder_abs_cov_products_sq_le (K n l) (Q n l)
    have he' : expect (p n) (fun l => (f n l)^2) ≤ (length n:ℝ)*P n := by
      rw [← expect_const_mul]
      exact expect_mono (hp n).nonneg hbound
    calc
      _ ≤ Real.sqrt ((length n:ℝ)*P n)/(length n:ℝ) :=
        div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le (he.trans he')) hpos.le
      _ = _ := by
        rw [show (length n:ℝ)*P n = (length n:ℝ)^2*(P n/(length n:ℝ)) by field_simp]
        rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hpos.le,mul_comm, mul_div_cancel_right₀ _ hpos.ne']

/-- Surgery terms with a fixed additional power of the logarithm remain
negligible at the blocklength scale. -/
theorem adder_beta_transfer_rate (k : ℕ) :
    Tendsto (fun n : ℕ => (rectBeta n)^k*rectEta n) atTop (𝓝 0) := by
  refine (log_pow_over_rpow_tendsto (5*k+2) (show (0:ℝ)<1/2 by norm_num)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← Real.sqrt_eq_rpow,pow_add,pow_mul,rectEta,rectBeta]
  ring

/-- The square-root term in the explicit output-correlation estimate
absorbs any fixed power of the logarithmic covariance factor. -/
theorem adder_beta_outputNoise_rate (k : ℕ) :
    Tendsto (fun n : ℕ => (rectBeta n)^k *
      Real.sqrt ((n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n)/(n:ℝ)) atTop (𝓝 0) := by
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp
    (log_pow_over_rpow_tendsto (5*(2*k+1)) (show (0:ℝ)<1/4 by norm_num))
  rw [Real.sqrt_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have hβ : 0 ≤ rectBeta n := by unfold rectBeta; positivity
  have hq : 0 < (n:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos hpos _
  have hpow : (n:ℝ)^(3/4:ℝ)*(n:ℝ)^(1/4:ℝ) = n := by
    rw [← Real.rpow_add hpos]; norm_num
  have he0 : (Real.log (n:ℝ))^(5*(2*k+1)) = ((rectBeta n)^k)^2*rectBeta n := by
    rw [show 5*(2*k+1)=(5*k)*2+5 by omega, pow_add,pow_mul,pow_mul,rectBeta]
  change Real.sqrt ((Real.log (n:ℝ))^(5*(2*k+1))/(n:ℝ)^(1/4:ℝ)) = _
  rw [he0]
  have he : (((rectBeta n)^k)^2*rectBeta n)/(n:ℝ)^(1/4:ℝ) =
      ((rectBeta n)^k)^2*(((n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n)/(n:ℝ)^2) := by
    apply (div_eq_iff hq.ne').2
    rw [show ((rectBeta n)^k)^2*(((n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n)/(n:ℝ)^2)*(n:ℝ)^(1/4:ℝ)
        = ((rectBeta n)^k)^2*((n:ℝ)*((n:ℝ)^(3/4:ℝ)*(n:ℝ)^(1/4:ℝ))*rectBeta n)/(n:ℝ)^2 by ring]
    rw [hpow]
    field_simp
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg hβ _),
    Real.sqrt_div (by positivity),Real.sqrt_sq hpos.le]
  ring

end
end DMMAC
