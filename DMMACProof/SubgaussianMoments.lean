import DMMACProof.MemorylessMoments

/-! A finite-law sub-Gaussian moment estimate for Appendix C. -/
namespace DMMAC
open InfoTheory
noncomputable section

/-- A two-sided MGF bound supplies moments of every order. The exact numerical
constant is immaterial because each moment order is fixed before taking limits. -/
theorem subgaussian_abs_moment {T : Type*} [Fintype T] {p : T → ℝ} (hp : IsPMF p)
    (f : T → ℝ) {s : ℝ} (hs : 0 < s)
    (h : ∀ t : ℝ, expect p (fun x => Real.exp (t*f x)) ≤ Real.exp (s^2*t^2)) (k : ℕ) :
    expect p (fun x => |f x|^k) ≤ (2*Real.exp 1*(k.factorial:ℝ))*s^k := by
  have hk : 0 < (k.factorial:ℝ) := by exact_mod_cast k.factorial_pos
  have hs' : 0 < s^k := pow_pos hs _
  have hpt (x : T) : |f x|^k ≤ ((k.factorial:ℝ)*s^k)*
      (Real.exp (s⁻¹*f x)+Real.exp (-s⁻¹*f x)) := by
    have hsmall := (div_le_iff₀ hk).1 (Real.pow_div_factorial_le_exp _ (abs_nonneg (s⁻¹*f x)) k)
    have he : |s⁻¹*f x|^k = |f x|^k / s^k := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hs),mul_pow,inv_pow,div_eq_inv_mul]
    rw [he] at hsmall
    have hu := (div_le_iff₀ hs').1 hsmall
    have hev : Real.exp |s⁻¹*f x| ≤ Real.exp (s⁻¹*f x) + Real.exp (-s⁻¹*f x) := by
      by_cases h0 : 0 ≤ s⁻¹*f x
      · rw [abs_of_nonneg h0]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_neg (lt_of_not_ge h0),neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le
    refine hu.trans ?_
    calc
      _ = ((k.factorial:ℝ)*s^k)*Real.exp |s⁻¹*f x| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hev (by positivity)
  have hpos : s^2*(s⁻¹)^2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hs.ne',one_pow]
  have hneg : s^2*(-s⁻¹)^2 = 1 := by rw [neg_sq,hpos]
  have h₁ := h s⁻¹
  have h₂ := h (-s⁻¹)
  rw [hpos] at h₁
  rw [hneg] at h₂
  calc
    _ ≤ expect p _ := expect_mono hp.nonneg hpt
    _ = ((k.factorial:ℝ)*s^k)*(expect p (fun x => Real.exp (s⁻¹*f x))+
      expect p (fun x => Real.exp (-s⁻¹*f x))) := by rw [expect_const_mul,expect_add]
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
        (show 0 ≤ (k.factorial:ℝ)*s^k by positivity)
      linarith only [hm]

end
end DMMAC
