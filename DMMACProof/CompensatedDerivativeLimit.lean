import DMMACProof.BilinearLimitFromMoments
import DMMACProof.GaussianFactorDerivatives
import DMMACProof.CompensatedExponentialStability

/-! From the compensated derivative estimates to the scalar characteristic function. -/
namespace DMMAC
open InfoTheory Filter Topology PowerSeries
open Finset hiding expect
noncomputable section

private theorem expected_derivative_zero {M : Type*} [Fintype M]
    (p : M → ℝ) (F : M → ℝ → ℝ) (hF : ∀ m, AnalyticAt ℝ (F m) 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), expect p (fun m => Real.exp (F m t)) = 1)
    (k : ℕ) (hk : 0 < k) :
    expect p (fun m => iteratedDeriv k (fun t => Real.exp (F m t)) 0) = 0 := by
  let g (m : M) (t : ℝ) := Real.exp (F m t)*p m
  have hg (m : M) : ContDiffAt ℝ (k:ℕ) (g m) 0 := by
    exact ((hF m).rexp'.mul analyticAt_const).contDiffAt
  have he : iteratedDeriv k (fun t => ∑ m, g m t) 0 =
      expect p (fun m => iteratedDeriv k (fun t => Real.exp (F m t)) 0) := by
    rw [iteratedDeriv_fun_sum (fun m _ => hg m)]
    unfold expect
    simp only [g,iteratedDeriv_mul_const_field,Pi.mul_apply]
  rw [← he]
  have hh : (fun t => ∑ m, g m t) =ᶠ[𝓝 (0:ℝ)] (fun _ => (1:ℝ)) := h
  rw [hh.iteratedDeriv_eq k]
  simp [iteratedDeriv_const,hk.ne']

private theorem comparison_derivative_coefficient {M : Type*} [Fintype M]
    (p : M → ℝ) (J : M → ℝ) (v : ℝ) (k : ℕ) :
    let S := PowerSeries.mk (fun j => expect p (fun m => (J m)^j)/(j.factorial:ℝ))
    (expect p (fun m => iteratedDeriv k (fun t => Real.exp (J m*t-(v/2)*t^2)) 0)) /
      (k.factorial:ℝ) = PowerSeries.coeff k (gaussianSeries (-v)*S) := by
  intro S
  have hrow (m : M) : iteratedDeriv k (fun t => Real.exp (J m*t-(v/2)*t^2)) 0 =
      ∑ i ∈ range (k+1), (k.choose i:ℝ)*(J m)^i*gaussianMoment (-v) (k-i) := by
    have he : (fun t => Real.exp (J m*t-(v/2)*t^2)) =
        fun t => Real.exp (J m*t)*Real.exp (((-v)/2)*t^2) := by
      funext t
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he,iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
    simp_rw [iteratedDeriv_exp_const_mul,iteratedDeriv_gaussian_factor]
    simp
  simp_rw [hrow,expect_sum]
  rw [sum_div,mul_comm (gaussianSeries (-v)) S,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i hi
  have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  have hn : (k.choose i:ℝ)*(i.factorial:ℝ)*((k-i).factorial:ℝ) = (k.factorial:ℝ) := by
    exact_mod_cast hc
  have hi' : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Prod.fst,Prod.snd]
  rw [gaussianSeries_coeff,
    show PowerSeries.coeff i S = expect p (fun m => (J m)^i)/(i.factorial:ℝ) from PowerSeries.coeff_mk _ _]
  have he : expect p (fun m => (k.choose i:ℝ)*(J m)^i*gaussianMoment (-v) (k-i)) =
      (k.choose i:ℝ)*gaussianMoment (-v) (k-i)*expect p (fun m => (J m)^i) := by
    rw [← expect_const_mul]
    apply congrArg (expect p)
    funext m
    ring
  rw [he,← hn]
  by_cases hz : k.choose i = 0
  · have hpos := Nat.choose_pos hi'
    omega
  field_simp <;> ring

/-- The final sequence comparison of Appendix C once the compensated exponent
and the Gaussian comparison exponent have the required derivative moments. -/
theorem bilinear_limit_of_compensated_exponent {M : ℕ → Type*} [∀ n, Fintype (M n)]
    (p : ∀ n, M n → ℝ) (hp : ∀ n, IsPMF (p n)) (s : ℕ → ℝ) (hs : ∀ n, 1 ≤ s n)
    (J : ∀ n, M n → ℝ) (v : ℕ → ℝ) (V : ℝ) (hv : ∀ n, v n ∈ Set.Icc 0 V)
    (F : ∀ n, M n → ℝ → ℝ) (hF : ∀ n m, AnalyticAt ℝ (F n m) 0)
    (hF0 : ∀ n m, F n m 0 = 0)
    (hId : ∀ n, ∀ᶠ t in 𝓝 (0:ℝ), expect (p n) (fun m => Real.exp (F n m t)) = 1)
    (hFM : ∀ k, MomentGrowth p s (fun n m => iteratedDeriv k (F n m) 0))
    (hGM : ∀ k, MomentGrowth p s (fun n m =>
      iteratedDeriv k (fun t => J n m*t-(v n/2)*t^2) 0))
    (hDiff : ∀ k, VanishingWeightedMoments p s (fun n m =>
      iteratedDeriv k (F n m) 0 - iteratedDeriv k (fun t => J n m*t-(v n/2)*t^2) 0)) :
    Tendsto (fun n => ‖expectComplex (p n) (fun x => cf (J n x)) -
      Complex.exp (-(v n:ℂ)/2)‖) atTop (𝓝 0) := by
  let G (n : ℕ) (m : M n) (t : ℝ) := J n m*t-(v n/2)*t^2
  have hG (n : ℕ) (m : M n) : AnalyticAt ℝ (G n m) 0 := by unfold G; fun_prop
  have hG0 (n : ℕ) (m : M n) : G n m 0 = 0 := by simp [G]
  have hE := compensated_exponential_moment_stability hp hs F G hF hG hF0 hG0 hFM hGM hDiff
  let moments (n k : ℕ) := expect (p n) (fun m => (J n m)^k)
  apply bilinear_char_error_tendsto_of_moments p hp J v V hv
  refine gaussian_moment_error_tendsto v moments V hv ?_
  intro k
  by_cases h0 : k = 0
  · subst k
    have he (n : ℕ) :
        (PowerSeries.coeff 0 (gaussianSeries (-v n) *
          PowerSeries.mk (fun j => moments n j/(j.factorial:ℝ))-1)) = 0 := by
      have hG1 : PowerSeries.coeff 0 (gaussianSeries (-v n)) = 1 := by
        rw [gaussianSeries_coeff]
        simp [gaussianMoment]
      have hS1 : PowerSeries.coeff 0 (PowerSeries.mk (fun j => moments n j/(j.factorial:ℝ))) = 1 := by
        rw [PowerSeries.coeff_mk]
        simp [moments,expect_const (hp n)]
      have hmul : PowerSeries.coeff 0 (gaussianSeries (-v n)*PowerSeries.mk
          (fun j => moments n j/(j.factorial:ℝ))) =
          PowerSeries.coeff 0 (gaussianSeries (-v n))*
          PowerSeries.coeff 0 (PowerSeries.mk (fun j => moments n j/(j.factorial:ℝ))) := by
        simp only [PowerSeries.coeff_zero_eq_constantCoeff,map_mul]
      rw [map_sub,hmul,hG1,hS1]
      simp
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  · let f (n : ℕ) (m : M n) := iteratedDeriv k (fun t => Real.exp (F n m t)) 0
    let g (n : ℕ) (m : M n) := iteratedDeriv k (fun t => Real.exp (G n m t)) 0
    have hw : Tendsto (fun n => expect (p n) (fun m => |f n m-g n m|)) atTop (𝓝 0) := by
      simpa only [f,g,pow_zero,pow_one,one_mul] using (hE k).2.2 1 (by omega) 0
    have hAbs (n : ℕ) : |expect (p n) (g n)| ≤ expect (p n) (fun m => |f n m-g n m|) := by
      have hz := expected_derivative_zero (p n) (F n) (hF n) (hId n) k (Nat.pos_of_ne_zero h0)
      change expect (p n) (f n) = 0 at hz
      have hd : expect (p n) (fun m => f n m-g n m) = -expect (p n) (g n) := by
        rw [expect_sub,hz,zero_sub]
      rw [← abs_neg (expect (p n) (g n)),← hd]
      unfold expect
      refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      apply sum_congr rfl
      intro m _
      rw [abs_mul,abs_of_nonneg ((hp n).nonneg m)]
    have hlim : Tendsto (fun n => expect (p n) (g n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.2
      simp only [Real.norm_eq_abs]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw (fun _ => abs_nonneg _) hAbs
    have hc (n : ℕ) :
        expect (p n) (g n)/(k.factorial:ℝ) =
          PowerSeries.coeff k (gaussianSeries (-v n) *
            PowerSeries.mk (fun j => moments n j/(j.factorial:ℝ))-1) := by
      rw [map_sub,PowerSeries.coeff_one]
      simp only [h0,↓reduceIte,sub_zero]
      exact comparison_derivative_coefficient (p n) (J n) (v n) k
    simpa only [zero_div,hc] using hlim.div_const (k.factorial:ℝ)

end
end DMMAC
