import DMMACProof.CompensatedDerivativeRecurrence
import DMMACProof.CharacteristicFromMoments

/-! Derivatives at zero of the comparison Gaussian factor. -/
namespace DMMAC
open Finset
open scoped BigOperators
noncomputable section

private theorem gaussianMoment_step (v : ℝ) (k : ℕ) :
    gaussianMoment v (k+2) = (k+1:ℕ)*(v*gaussianMoment v k) := by
  let j := k/2
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have he : k = 2*j := by dsimp [j]; omega
    rw [he,show 2*j+2=2*(j+1) by omega,gaussianMoment_even,gaussianMoment_even]
    have hn : (2*(j+1)).factorial = (2*j+2)*(2*j+1)*(2*j).factorial := by
      rw [show 2*(j+1)=(2*j+1)+1 by omega, Nat.factorial_succ,Nat.factorial_succ]
      ring
    rw [hn,Nat.factorial_succ j]
    push_cast
    rw [pow_succ]
    have hj : (j:ℝ)+1 ≠ 0 := by positivity
    field_simp <;> ring
  · have he : k = 2*j+1 := by dsimp [j]; omega
    rw [he]
    have h₁ : (2*j+1+2)%2 = 1 := by omega
    have h₂ : (2*j+1)%2 = 1 := by omega
    simp [gaussianMoment,h₁,h₂]

private theorem gaussianFactor_analytic (v t : ℝ) :
    AnalyticAt ℝ (fun y => Real.exp ((v/2)*y^2)) t := by
  exact (analyticAt_const.mul (analyticAt_id.pow 2)).rexp'

/-- The derivative of the quadratic Gaussian factor at zero is the Gaussian moment. -/
theorem iteratedDeriv_gaussian_factor (v : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t => Real.exp ((v/2)*t^2)) 0 = gaussianMoment v k := by
  let g (t : ℝ) := Real.exp ((v/2)*t^2)
  have hderiv : deriv g = fun t => v*(t*g t) := by
    funext t
    have h := (((hasDerivAt_pow 2 t).const_mul (v/2))).exp
    rw [h.deriv]
    ring
  have hzero : iteratedDeriv 0 g 0 = gaussianMoment v 0 := by
    simp [g,gaussianMoment]
  have hone : iteratedDeriv 1 g 0 = gaussianMoment v 1 := by
    simp [iteratedDeriv_one,hderiv,gaussianMoment]
  have hstep (j : ℕ) : iteratedDeriv (j+2) g 0 =
      (j+1:ℕ)*(v*iteratedDeriv j g 0) := by
    rw [show j+2 = (j+1)+1 by omega,iteratedDeriv_succ',hderiv,iteratedDeriv_const_mul_field]
    have hg := (gaussianFactor_analytic v 0).contDiffAt (n := (j+1:ℕ))
    rw [iteratedDeriv_fun_mul (by fun_prop : ContDiffAt ℝ (j+1:ℕ) (fun t : ℝ => t) 0) hg]
    have hi (i : ℕ) : iteratedDeriv i (fun t : ℝ => t) 0 = if i=1 then 1 else 0 := by
      simpa using (iteratedDeriv_fun_pow_zero (n := i) (m := 1) (𝕜 := ℝ))
    simp_rw [hi,mul_ite,ite_mul,mul_one,mul_zero,zero_mul]
    simp [sum_ite_eq']
    norm_num
    ring
  change iteratedDeriv k g 0 = gaussianMoment v k
  induction k using Nat.strong_induction_on with
  | ind k hi =>
    cases k with
    | zero => exact hzero
    | succ k =>
      cases k with
      | zero => exact hone
      | succ k =>
        rw [hstep,gaussianMoment_step,hi k (by omega)]

end
end DMMAC
