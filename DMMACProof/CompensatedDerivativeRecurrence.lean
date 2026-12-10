import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A differential recurrence for the finite-order compensated moments. -/
namespace DMMAC
open Filter Topology Finset
noncomputable section

/-- The exponential recurrence uses only derivatives through the given order.
It is an alternative to enumerating the monomials of the coefficient formula. -/
theorem iteratedDeriv_exp_recurrence {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    iteratedDeriv (k+1) (fun t => Real.exp (f t)) 0 =
      ∑ i ∈ range (k+1), (k.choose i:ℝ) *
        iteratedDeriv i (fun t => Real.exp (f t)) 0 * iteratedDeriv (k+1-i) f 0 := by
  let g := fun t => Real.exp (f t)
  have hh : deriv g =ᶠ[𝓝 (0:ℝ)] (fun t => g t * deriv f t) := by
    filter_upwards [hf.eventually_analyticAt] with t ht
    unfold g
    rw [ht.differentiableAt.hasDerivAt.exp.deriv]
  have hga : AnalyticAt ℝ g 0 := hf.rexp'
  have hfa : AnalyticAt ℝ (deriv f) 0 := hf.deriv
  rw [iteratedDeriv_succ', hh.iteratedDeriv_eq k,
    iteratedDeriv_fun_mul hga.contDiffAt hfa.contDiffAt]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ k := Nat.le_of_lt_succ (mem_range.1 hi)
  rw [show k+1-i = k-i+1 by omega,iteratedDeriv_succ']

end
end DMMAC
