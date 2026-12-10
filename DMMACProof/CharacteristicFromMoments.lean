import DMMACProof.CharacteristicTaylor

/-! The Taylor step from moments to characteristic functions in Appendix C. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section

private theorem expectComplex_taylorSum {M : Type*} [Fintype M] (p : M → ℝ) (J : M → ℝ) (k : ℕ) :
    expectComplex p (fun x => ∑ j ∈ range (k+1), (Complex.I*(J x:ℂ))^j/(j.factorial:ℂ)) =
      ∑ j ∈ range (k+1), Complex.I^j * (expect p (fun x => (J x)^j):ℂ)/(j.factorial:ℂ) := by
  simp only [expectComplex,expect,Complex.ofReal_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,mul_sum,sum_div]
  apply sum_congr rfl
  intro x _
  rw [mul_pow]
  ring

/-- The approximation by the characteristic-function polynomial, with the
absolute moment at the first omitted order controlling the error. -/
theorem characteristic_moment_error {M : Type*} [Fintype M] {p : M → ℝ}
    (hp : IsPMF p) (J : M → ℝ) (k : ℕ) :
    ‖expectComplex p (fun x => cf (J x)) -
      ∑ j ∈ range (k+1), Complex.I^j * (expect p (fun x => (J x)^j):ℂ)/(j.factorial:ℂ)‖ ≤
      expect p (fun x => |J x|^(k+1))/(k.factorial:ℝ) := by
  rw [← expectComplex_taylorSum]
  have hsub : expectComplex p (fun x => cf (J x)) -
      expectComplex p (fun x => ∑ j ∈ range (k+1), (Complex.I*(J x:ℂ))^j/(j.factorial:ℂ)) =
      expectComplex p (fun x => cf (J x) - ∑ j ∈ range (k+1), (Complex.I*(J x:ℂ))^j/(j.factorial:ℂ)) := by
    simp [expectComplex,mul_sub,sum_sub_distrib]
  rw [hsub]
  refine (norm_expectComplex_le hp _).trans ((expect_mono hp.nonneg (fun x => cf_taylor_bound (J x) k)).trans_eq ?_)
  unfold expect
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  ring

/-- Moments of a centered Gaussian with variance v, written in the coefficient
normalization used by Appendix C. -/
def gaussianMoment (v : ℝ) (k : ℕ) : ℝ :=
  if k%2=0 then (k.factorial:ℝ)*(v/2)^(k/2)/((k/2).factorial:ℝ) else 0

theorem gaussianMoment_even (v : ℝ) (k : ℕ) :
    gaussianMoment v (2*k) = ((2*k).factorial:ℝ)*(v/2)^k/(k.factorial:ℝ) := by
  simp [gaussianMoment,Nat.mul_comm]

private theorem gaussianMoment_odd (v : ℝ) (k : ℕ) : gaussianMoment v (2*k+1) = 0 := by
  simp [gaussianMoment,Nat.add_mod,Nat.mul_comm]

private theorem gaussian_taylor_sum (v : ℝ) (K : ℕ) :
    (∑ j ∈ range (2*K), Complex.I^j * (gaussianMoment v j:ℂ) / (j.factorial:ℂ)) =
      ∑ j ∈ range K, (-(v:ℂ)/2)^j/(j.factorial:ℂ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2*(K+1)=2*K+1+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    rw [gaussianMoment_even,gaussianMoment_odd]
    simp only [Complex.ofReal_zero,mul_zero,zero_div,add_zero,add_right_inj,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_ofNat]
    rw [pow_mul,Complex.I_sq]
    rw [show -(v:ℂ)/2 = (-1:ℂ)*((v:ℂ)/2) by ring,mul_pow]
    have h : ((2*K).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (2*K))
    field_simp

/-- At an even truncation order, the Gaussian polynomial and the ordinary
exponential polynomial coincide. The remaining discrepancy is bounded by
the moment errors and the Taylor remainders. -/
theorem bilinear_charFun_of_moments {M : Type*} [Fintype M] {p : M → ℝ} (hp : IsPMF p)
    (J : M → ℝ) (v : ℝ) (K : ℕ) (hK : 0 < K) :
    ‖expectComplex p (fun x => cf (J x)) - Complex.exp (-(v:ℂ)/2)‖ ≤
      expect p (fun x => |J x|^(2*K))/((2*K-1).factorial:ℝ) +
        (∑ j ∈ range (2*K), |expect p (fun x => (J x)^j)-gaussianMoment v j|/(j.factorial:ℝ)) +
        (Real.exp (|v|/2) - ∑ j ∈ range K, (|v|/2)^j/(j.factorial:ℝ)) := by
  let P := ∑ j ∈ range (2*K), Complex.I^j * (expect p (fun x => (J x)^j):ℂ)/(j.factorial:ℂ)
  let Q := ∑ j ∈ range (2*K), Complex.I^j * (gaussianMoment v j:ℂ)/(j.factorial:ℂ)
  let x := expectComplex p (fun y => cf (J y))
  let y := Complex.exp (-(v:ℂ)/2)
  have h1 := characteristic_moment_error hp J (2*K-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*K)] at h1
  change ‖x-P‖ ≤ _ at h1
  have h2 : ‖P-Q‖ ≤ ∑ j ∈ range (2*K), |expect p (fun x => (J x)^j)-gaussianMoment v j|/(j.factorial:ℝ) := by
    unfold P Q
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans_eq
    apply sum_congr rfl
    intro j _
    have h : Complex.I^j * (expect p (fun x => (J x)^j):ℂ)/(j.factorial:ℂ) -
        Complex.I^j * (gaussianMoment v j:ℂ)/(j.factorial:ℂ) =
        Complex.I^j * ((expect p (fun x => (J x)^j)-gaussianMoment v j:ℝ):ℂ)/(j.factorial:ℂ) := by
      push_cast
      ring
    rw [h,norm_div,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs]
    simp
  have h3 : ‖Q-y‖ ≤ Real.exp (|v|/2) - ∑ j ∈ range K, (|v|/2)^j/(j.factorial:ℝ) := by
    rw [norm_sub_rev,show Q = _ from gaussian_taylor_sum v K]
    simpa [y,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs] using
      Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (-(v:ℂ)/2) K
  change ‖x-y‖ ≤ _
  rw [show x-y=(x-P)+(P-Q)+(Q-y) by ring]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)

end
end DMMAC
