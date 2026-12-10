import DMMACProof.BadPositions

/-! Count positions whose cell marginals are outside the two-use neighborhood. -/
namespace DMMAC
open Finset
open scoped BigOperators
noncomputable section

theorem shifted_bad_count {T : Type*} [Fintype T] [DecidableEq T]
    (B : Finset T) (r : ℝ) (hr : 0 < r) (e₁ e₂ : T → ℝ) (D : Finset T)
    (h : ∀ t ∈ D, t ∉ B → r/2 < e₁ t ∨ r/2 < e₂ t) :
    (D.card:ℝ) ≤ (B.card:ℝ) + (4/r^2)*(∑ t, ((e₁ t)^2 + (e₂ t)^2)) := by
  let C := D \ B
  have hC (t : T) (ht : t ∈ C) : (r/2)^2 ≤ (e₁ t)^2 + (e₂ t)^2 := by
    have hy := mem_sdiff.mp ht
    rcases h t hy.1 hy.2 with h₁ | h₂
    · have hs := pow_le_pow_left₀ (show 0 ≤ r/2 by positivity) h₁.le 2
      linarith only [hs,sq_nonneg (e₂ t)]
    · have hs := pow_le_pow_left₀ (show 0 ≤ r/2 by positivity) h₂.le 2
      linarith only [hs,sq_nonneg (e₁ t)]
  have hcount : (C.card:ℝ)*(r/2)^2 ≤ ∑ t, ((e₁ t)^2+(e₂ t)^2) := by
    calc
      _ = ∑ _t ∈ C, (r/2)^2 := by simp
      _ ≤ ∑ t ∈ C, ((e₁ t)^2+(e₂ t)^2) := sum_le_sum hC
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  have hcard : D.card ≤ B.card + C.card := by
    calc
      _ ≤ (B ∪ C).card := card_le_card (by
        intro t ht
        by_cases hin : t ∈ B
        · exact mem_union_left _ hin
        · exact mem_union_right _ (mem_sdiff.2 ⟨ht,hin⟩))
      _ ≤ _ := card_union_le _ _
  have hreal : (D.card:ℝ) ≤ (B.card:ℝ)+(C.card:ℝ) := by exact_mod_cast hcard
  have hc : (C.card:ℝ) ≤ (4/r^2)*(∑ t, ((e₁ t)^2+(e₂ t)^2)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hr)]
    nlinarith only [hcount]
  exact hreal.trans (add_le_add le_rfl hc)

end
end DMMAC
