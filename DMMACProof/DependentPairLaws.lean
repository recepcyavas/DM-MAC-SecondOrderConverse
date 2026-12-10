import DMMACProof.DependentMAC

/-! The two correlated input laws and their uniform pair of outputs. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
noncomputable section

def binarySign (a : Bool) : ℝ := if a then -1 else 1

/-- A uniform-marginal binary pair with the specified sign correlation. -/
def binaryPairLaw (ρ : ℝ) (x : Bool × Bool) : ℝ :=
  (1 + ρ * binarySign x.1 * binarySign x.2)/4

theorem binaryPairLaw_marginals {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    HasTwoMarginals (binaryPairLaw ρ) binaryUniform := by
  obtain ⟨hmin,hmax⟩ := abs_le.mp hρ
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> simp [binaryPairLaw,binarySign] <;> linarith
  · simp [binaryPairLaw,binarySign,Fintype.sum_prod_type] <;> ring
  · intro a
    cases a <;> simp [binaryPairLaw,binarySign] <;> ring
  · intro b
    cases b <;> simp [binaryPairLaw,binarySign] <;> ring

theorem binaryPairLaw_pos {ρ : ℝ} (hρ : |ρ| < 1) (x : Bool × Bool) :
    0 < binaryPairLaw ρ x := by
  obtain ⟨hmin,hmax⟩ := abs_lt.mp hρ
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> simp [binaryPairLaw,binarySign] <;> linarith

theorem binaryPairLaw_correlation (ρ : ℝ) :
    expect (binaryPairLaw ρ) (fun x => binarySign x.1 * binarySign x.2) = ρ := by
  simp [expect,binaryPairLaw,binarySign,Fintype.sum_prod_type] <;> ring

theorem binaryPairLaw_ne_product {ρ : ℝ} (hρ : ρ ≠ 0) :
    binaryPairLaw ρ ≠ prodDist binaryUniform binaryUniform := by
  intro h
  apply hρ
  have he := congrFun h (false,false)
  norm_num [binaryPairLaw,binarySign,prodDist] at he
  linarith

theorem dependentMAC_transition_sign (q : Set.Ioo (0 : ℝ) (1/2)) (a b y : Bool) :
    (dependentMAC q).transition (a,b) y =
      (1 + (1-2*q.1)/2 * binarySign y * (binarySign a + binarySign b))/2 := by
  cases a <;> cases b <;> cases y <;> simp [binarySign] <;> ring

set_option maxHeartbeats 900000 in
/-- The two sign correlations enter the output law through their sum. -/
theorem dependentMAC_pair_output (q : Set.Ioo (0 : ℝ) (1/2)) (ρ₁ ρ₂ : ℝ) (y y' : Bool) :
    twoUseOutput (dependentMAC q) (binaryPairLaw ρ₁) (binaryPairLaw ρ₂) (y,y') =
      (1 + (1-2*q.1)^2/4 * binarySign y * binarySign y' * (ρ₁+ρ₂))/4 := by
  rw [twoUseOutput_eq_sum]
  cases y <;> cases y' <;> simp [binaryPairLaw,binarySign] <;> ring

theorem dependentMAC_pair_output_uniform (q : Set.Ioo (0 : ℝ) (1/2)) (ρ : ℝ) :
    twoUseOutput (dependentMAC q) (binaryPairLaw (-ρ)) (binaryPairLaw ρ) =
      prodDist binaryUniform binaryUniform := by
  funext yy
  obtain ⟨y,y'⟩ := yy
  rw [dependentMAC_pair_output]
  norm_num [prodDist]

theorem dependentMAC_twoUse_fails (q : Set.Ioo (0 : ℝ) (1/2)) :
    ¬ twoUseCondition (dependentMAC q) binaryUniform binaryUniform := by
  intro h
  let ρ : ℝ := 1/2
  have h₁ : HasTwoMarginals (binaryPairLaw (-ρ)) binaryUniform :=
    binaryPairLaw_marginals (by norm_num [ρ])
  have h₂ : HasTwoMarginals (binaryPairLaw ρ) binaryUniform :=
    binaryPairLaw_marginals (by norm_num [ρ])
  have hOutput := dependentMAC_pair_output_uniform q ρ
  have h' := h _ _ h₁ h₂ (by simpa only [dependentMAC_output_uniform] using hOutput)
  exact binaryPairLaw_ne_product (by norm_num [ρ]) h'.2

/-- The endpoint laws specify a complement for user 1 and a repetition for user 2. -/
theorem binaryPairLaw_endpoint (a b : Bool) :
    (binaryPairLaw (-1) (a,b) = if b = !a then (1:ℝ)/2 else 0) ∧
    (binaryPairLaw 1 (a,b) = if b = a then (1:ℝ)/2 else 0) := by
  cases a <;> cases b <;> norm_num [binaryPairLaw,binarySign]

theorem paired_agreement_count_at_endpoint (a b : Bool) :
    (if a = b then (1:ℕ) else 0) + (if (!a) = b then 1 else 0) = 1 := by
  cases a <;> cases b <;> decide

end
end DMMAC
