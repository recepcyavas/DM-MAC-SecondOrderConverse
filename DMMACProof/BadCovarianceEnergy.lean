import DMMACProof.QuadraticNotation

/-! Sum the good-position bound and pay for each bad row and column. -/
namespace DMMAC
open Finset
open scoped BigOperators
noncomputable section

/-- The finite accounting in (113), for nonnegative block energies. -/
theorem sum_covariance_energy {T : Type*} [Fintype T] [DecidableEq T]
    (bad : Finset T) (K F : T → T → ℝ) (c b : ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hF : ∀ i j, 0 ≤ F i j)
    (hc : 0 ≤ c) (hrow : ∀ i, ∑ j, K i j ≤ b) (hcol : ∀ j, ∑ i, K i j ≤ b)
    (hgood : ∀ i j, i ∉ bad → j ∉ bad → K i j ≤ c * F i j) :
    (∑ i, ∑ j, K i j) ≤ c * (∑ i, ∑ j, F i j) + 2*b*bad.card := by
  let r (i j : T) := if i ∈ bad then K i j else 0
  let s (i j : T) := if j ∈ bad then K i j else 0
  have h (i j : T) : K i j ≤ c*F i j + r i j + s i j := by
    by_cases hi : i ∈ bad <;> by_cases hj : j ∈ bad
    all_goals
      simp only [r,s,hi,hj,↓reduceIte]
      first | exact (hgood i j hi hj).trans_eq (by ring)
            | linarith only [mul_nonneg hc (hF i j),hK i j]
  have hr : ∑ i, ∑ j, r i j ≤ b*bad.card := by
    simp_rw [r, sum_ite_irrel, sum_const_zero, ← sum_filter]
    have he : univ.filter (fun i => i ∈ bad) = bad := by ext; simp
    rw [he]
    calc _ ≤ ∑ _i ∈ bad, b := sum_le_sum fun i _ => hrow i
         _ = _ := by simp [mul_comm]
  have hs : ∑ i, ∑ j, s i j ≤ b*bad.card := by
    rw [sum_comm]
    simp_rw [s, sum_ite_irrel, sum_const_zero, ← sum_filter]
    have he : univ.filter (fun i => i ∈ bad) = bad := by ext; simp
    rw [he]
    calc _ ≤ ∑ _j ∈ bad, b := sum_le_sum fun j _ => hcol j
         _ = _ := by simp [mul_comm]
  calc
    _ ≤ ∑ i, ∑ j, (c*F i j + r i j + s i j) := sum_le_sum fun i _ =>
      sum_le_sum fun j _ => h i j
    _ = c*(∑ i, ∑ j, F i j)+(∑ i, ∑ j, r i j)+(∑ i, ∑ j, s i j) := by
      simp only [sum_add_distrib,← mul_sum]
    _ ≤ _ := by linarith only [hr,hs]

end
end DMMAC
