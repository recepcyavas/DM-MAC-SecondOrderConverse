import DMMACProof.WeightedMomentRates
import DMMACProof.SubgaussianMoments

/-! The scalar rates in the variance and moment estimates of Appendix C. -/
namespace DMMAC
open InfoTheory Filter Topology
noncomputable section

theorem momentGrowth_of_mgf {M : ℕ → Type*} [∀ n, Fintype (M n)]
    (p : ∀ n, M n → ℝ) (hp : ∀ n, IsPMF (p n)) (X : ∀ n, M n → ℝ)
    (s : ℕ → ℝ) (hs : ∀ n, 1 ≤ s n) (C : ℝ) (hC : 0 < C) (j : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      expect (p n) (fun m => Real.exp (t*X n m)) ≤ Real.exp ((C*(s n)^j)^2*t^2)) :
    MomentGrowth p s X := by
  intro k
  refine ⟨(2*Real.exp 1*(k.factorial:ℝ))*C^k,by positivity,j*k,?_⟩
  filter_upwards [h] with n hn
  have hpos : 0 < C*(s n)^j := mul_pos hC (pow_pos (zero_lt_one.trans_le (hs n)) _)
  have hb := subgaussian_abs_moment (hp n) (X n) hpos hn k
  exact hb.trans_eq (by rw [mul_pow,← pow_mul]; ring)

/-- The right side of (theta_var), with raw squared-norm and alphabet-size constants,
is a fixed power of the logarithmic scale times (n^{-1/4}). -/
theorem compensated_variance_rate_numeric
    (n : ℕ) (hn : 1 ≤ n) (ell d L T₀ b₀ R₀ D₀ : ℝ)
    (he : 1 ≤ ell) (hD₀ : 0 ≤ D₀) (hd : 0 ≤ d) (hdn : d ≤ D₀*n)
    (hL : 0 ≤ L) (hT : 0 ≤ T₀) (hb : 0 ≤ b₀) (hR : 0 ≤ R₀) :
    let T := T₀*(n:ℝ)^(3/4:ℝ)
    let B := b₀*ell^5
    let S := R₀*ell^5
    (T*(d*S^2)+(2*T+4*S^2)*(2*B*(L*n)))/(n:ℝ)^2 ≤
      (T₀*D₀*R₀^2+4*T₀*b₀*L+8*R₀^2*b₀*L)*ell^15/(n:ℝ)^(1/4:ℝ) := by
  intro T B S
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp : 0 < (n:ℝ)^(1/4:ℝ) := Real.rpow_pos_of_pos hn' _
  have hs : 0 ≤ ell := zero_le_one.trans he
  have hpow : (n:ℝ)^(3/4:ℝ)*(n:ℝ)^(1/4:ℝ) = (n:ℝ) := by
    rw [← Real.rpow_add hn']
    norm_num
  have hscale : (n:ℝ)^(3/4:ℝ)*(n:ℝ)/(n:ℝ)^2 = 1/(n:ℝ)^(1/4:ℝ) := by
    apply (div_eq_div_iff (sq_pos_of_pos hn').ne' hp.ne').2
    calc _ = (n:ℝ)*((n:ℝ)^(3/4:ℝ)*(n:ℝ)^(1/4:ℝ)) := by ring
         _ = _ := by rw [hpow]; ring
  have hd' : T*(d*S^2) ≤ T*((D₀*n)*S^2) := by
    apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdn (sq_nonneg _))
    dsimp [T]
    positivity
  have hlead : (T*((D₀*n)*S^2)+(2*T+4*S^2)*(2*B*(L*n)))/(n:ℝ)^2 =
      (T₀*D₀*R₀^2)*ell^10/(n:ℝ)^(1/4:ℝ) +
      (4*T₀*b₀*L)*ell^5/(n:ℝ)^(1/4:ℝ) +
      (8*R₀^2*b₀*L)*ell^15/(n:ℝ) := by
    dsimp [T,B,S]
    have h : (1:ℝ)/(n:ℝ)^(1/4:ℝ) = ((n:ℝ)^(3/4:ℝ)*(n:ℝ))/(n:ℝ)^2 := hscale.symm
    rw [show T₀*D₀*R₀^2*ell^10/(n:ℝ)^(1/4:ℝ) = (T₀*D₀*R₀^2*ell^10)*(1/(n:ℝ)^(1/4:ℝ)) by ring,
        show (4*T₀*b₀*L)*ell^5/(n:ℝ)^(1/4:ℝ) = ((4*T₀*b₀*L)*ell^5)*(1/(n:ℝ)^(1/4:ℝ)) by ring,h]
    field_simp
    ring
  refine (div_le_div_of_nonneg_right (add_le_add hd' le_rfl) (sq_nonneg _)).trans ?_
  rw [hlead]
  have hnr : (n:ℝ)^(1/4:ℝ) ≤ n := by
    have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num : (1/4:ℝ) ≤ 1)
    simpa only [Real.rpow_one] using h
  calc
    _ ≤ (T₀*D₀*R₀^2)*ell^15/(n:ℝ)^(1/4:ℝ) +
        (4*T₀*b₀*L)*ell^15/(n:ℝ)^(1/4:ℝ) +
        (8*R₀^2*b₀*L)*ell^15/(n:ℝ)^(1/4:ℝ) := by
      apply add_le_add (add_le_add _ _) (div_le_div_of_nonneg_left (by positivity) hp hnr)
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he (by norm_num)) (by positivity)) hp.le
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he (by norm_num)) (by positivity)) hp.le
    _ = _ := by ring

end
end DMMAC
