import DMMACProof.FirstOrderLimit
import DMMACProof.WeightedCapacity

/-! The fixed-average-error first-order expansion in v6.8, equation (10). -/

namespace DMMAC

open Filter Topology Asymptotics

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- For fixed error tolerance and weight, the normalized finite optimum converges to
the weighted capacity. The regional strong converse is the single literature premise. -/
theorem normalizedCStar_tendsto_weightedCapacity (W : Channel X₁ X₂ Y)
    (ε : Set.Ioo (0 : ℝ) 1) (α : Set.Ioc (0 : ℝ) 1)
    (hstrong : FixedErrorStrongConverse W ε) :
    Tendsto (fun k : ℕ => cStar W ⟨k+1, Nat.succ_pos k⟩ ε α / ((k+1 : ℕ) : ℝ))
      atTop (𝓝 (weightedCapacity W α)) :=
  tendsto_normalizedCStar_of_strongConverse W ε α (weightedCapacity_isGreatest W α) hstrong

/-- Equation (10). Indexing by k+1 ranges over every positive blocklength. -/
theorem cStar_sub_mul_weightedCapacity_isLittleO (W : Channel X₁ X₂ Y)
    (ε : Set.Ioo (0 : ℝ) 1) (α : Set.Ioc (0 : ℝ) 1)
    (hstrong : FixedErrorStrongConverse W ε) :
    (fun k : ℕ => cStar W ⟨k+1,Nat.succ_pos k⟩ ε α -
      ((k+1 : ℕ) : ℝ) * weightedCapacity W α) =o[atTop] (fun k => ((k+1 : ℕ) : ℝ)) := by
  apply (isLittleO_iff_tendsto (fun k h => False.elim ((Nat.cast_ne_zero.mpr
    (Nat.succ_ne_zero k)) h))).2
  have h := (normalizedCStar_tendsto_weightedCapacity W ε α hstrong).sub_const (weightedCapacity W α)
  simp only [sub_self] at h
  refine h.congr (fun k => ?_)
  rw [sub_div, mul_div_cancel_left₀ _ (by exact_mod_cast Nat.succ_ne_zero k)]

end DMMAC
