import DMMACProof.Model
import DMMACProof.Counting

namespace DMMAC

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The decoder counting bound confines both message sizes to a finite range. -/
theorem achievableValues_finite (W : Channel X₁ X₂ Y) (n : ℕ) (ε α : ℝ) :
    (achievableValues W n ε α).Finite := by
  classical
  obtain ⟨B, hB⟩ := exists_nat_gt ((Fintype.card (Fin n → Y) : ℝ) / (1 - ε))
  let value (p : Fin B × Fin B) := weightedLogSize α p.1.val p.2.val
  refine (Set.finite_range value).subset ?_
  rintro r ⟨M₁, M₂, c, hc, hr⟩
  have hcount := card_mul_one_sub_le W.stochastic c hc.first_size_pos hc.second_size_pos
    hc.error_le
  have hprod : ((M₁ * M₂ : ℕ) : ℝ) ≤ (Fintype.card (Fin n → Y) : ℝ) / (1 - ε) := by
    rw [Nat.cast_mul, le_div_iff₀ (sub_pos.mpr hc.error_lt_one), mul_comm _ (1 - ε)]
    exact hcount
  have hprodB : M₁ * M₂ < B := Nat.cast_lt.mp (lt_of_le_of_lt hprod hB)
  have hfirst := (Nat.le_mul_of_pos_right M₁ hc.second_size_pos).trans_lt hprodB
  have hsecond := (Nat.le_mul_of_pos_left M₂ hc.first_size_pos).trans_lt hprodB
  exact ⟨(⟨M₁, hfirst⟩, ⟨M₂, hsecond⟩), hr.symm⟩

/-- Sending one message per user always attains an admissible value. -/
theorem achievableValues_nonempty (W : Channel X₁ X₂ Y) {n : ℕ} {ε : ℝ} (α : ℝ)
    (hn : 0 < n) (hε₀ : 0 < ε) (hε₁ : ε < 1) : (achievableValues W n ε α).Nonempty := by
  obtain ⟨c, hz⟩ := exists_oneMessageCode W.transition n
  refine ⟨weightedLogSize α 1 1, 1, 1, c, ⟨hn, Nat.one_pos, Nat.one_pos, hε₀, hε₁, ?_⟩,
    rfl⟩
  rw [hz]
  exact hε₀.le

/-- The maximum weighted log message size in Definition 2. -/
noncomputable def cStar (W : Channel X₁ X₂ Y) (n : {n : ℕ // 0 < n})
    (ε : Set.Ioo (0 : ℝ) 1) (α : Set.Ioc (0 : ℝ) 1) : ℝ :=
  sSup (achievableValues W n.1 ε.1 α.1)

/-- The supremum defining `cStar` is attained by an admissible code. -/
theorem cStar_isGreatest (W : Channel X₁ X₂ Y) (n : {n : ℕ // 0 < n})
    (ε : Set.Ioo (0 : ℝ) 1) (α : Set.Ioc (0 : ℝ) 1) :
    IsGreatest (achievableValues W n.1 ε.1 α.1) (cStar W n ε α) :=
  (achievableValues_nonempty W α.1 n.2 ε.2.1 ε.2.2).isGreatest_csSup
    (achievableValues_finite W n.1 ε.1 α.1)

end DMMAC
