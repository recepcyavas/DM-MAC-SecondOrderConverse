import DMMACProof.ConditionalCharacteristic
import Mathlib.Analysis.Calculus.Taylor

/-! Taylor control on the imaginary axis, used in Appendix C. -/
namespace DMMAC
open Complex Set
open scoped BigOperators
noncomputable section

private theorem cfSlope_deriv (a x : ℝ) :
    HasDerivAt (fun t : ℝ => cf (a*t)) (Complex.I*(a:ℂ)*cf (a*x)) x := by
  have hx : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
    simpa only [ofRealCLM_apply,ofReal_one] using! Complex.ofRealCLM.hasDerivAt (x := x)
  have h := (hx.const_mul (Complex.I*(a:ℂ))).cexp
  simpa [cf,Complex.ofReal_mul,mul_assoc,mul_comm,mul_left_comm] using h

private theorem cfSlope_iteratedDeriv (a : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => cf (a*x)) = fun x => (Complex.I*(a:ℂ))^k*cf (a*x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext x
    rw [((cfSlope_deriv a x).const_mul ((Complex.I*(a:ℂ))^k)).deriv]
    ring

/-- Global Taylor remainder for a purely imaginary exponent. The factor
`n!` in the denominator is enough for the even-moment argument. -/
theorem cf_taylor_bound (x : ℝ) (n : ℕ) :
    ‖cf x-∑ k ∈ Finset.range (n+1), (Complex.I*(x:ℂ))^k / (k.factorial:ℂ)‖ ≤
      |x|^(n+1)/(n.factorial:ℝ) := by
  by_cases hx : x = 0
  · subst x
    rw [Finset.sum_range_succ']
    simp [cf]
  let a : ℝ := if 0 ≤ x then 1 else -1
  let t := |x|
  have ha : |a| = 1 := by dsimp [a]; split_ifs <;> norm_num
  have hax : a*t = x := by
    dsimp [a,t]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have ht : 0 < t := abs_pos.mpr hx
  let f := fun y : ℝ => cf (a*y)
  have hf : ContDiff ℝ ⊤ f := by
    have hreal : ContDiff ℝ ⊤ (fun y : ℝ => (a*y:ℝ)) := by fun_prop
    have hinner : ContDiff ℝ ⊤ (fun y : ℝ => Complex.I * (a*y:ℝ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hreal)
    have hExp : ContDiff ℂ ⊤ Complex.exp := Complex.contDiff_exp
    exact (hExp.restrict_scalars ℝ).comp hinner
  have hDeriv (k : ℕ) (y : ℝ) (hy : y ∈ Icc 0 t) :
      iteratedDerivWithin k f (Icc 0 t) y = (Complex.I*(a:ℂ))^k*cf (a*y) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht) (hf.of_le le_top).contDiffAt hy]
    exact congrFun (cfSlope_iteratedDeriv a k) _
  have hn (y : ℝ) (hy : y ∈ Icc 0 t) :
      ‖iteratedDerivWithin (n+1) f (Icc 0 t) y‖ ≤ 1 := by
    rw [hDeriv _ _ hy]
    simp [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,ha,cf,Complex.norm_exp,Complex.mul_re]
  have H := taylor_mean_remainder_bound (hf.of_le le_top).contDiffOn (right_mem_Icc.2 ht.le) hn
  have hT : taylorWithinEval f n (Icc 0 t) 0 t =
      ∑ k ∈ Finset.range (n+1), (Complex.I*(x:ℂ))^k / (k.factorial:ℂ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [hDeriv k _ (left_mem_Icc.2 ht.le)]
    simp only [cf,mul_zero,Complex.ofReal_zero,Complex.exp_zero,mul_one,sub_zero,
      Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,Complex.ofReal_natCast]
    rw [← hax,Complex.ofReal_mul,← mul_assoc Complex.I (a:ℂ) (t:ℂ),mul_pow]
    ring
  rw [hT] at H
  simpa only [f,hax,one_mul,sub_zero] using H

end
end DMMAC
