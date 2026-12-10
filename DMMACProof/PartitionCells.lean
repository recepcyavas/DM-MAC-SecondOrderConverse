import DMMACProof.PartitionCellDefinitions
namespace DMMAC
open Finset
open scoped BigOperators
noncomputable section
variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem cellWeight_nonneg (C D : Finset Ω) : 0 ≤ cellWeight C D := by
  unfold cellWeight
  positivity

theorem cellWeight_pos {C D : Finset Ω} (hC : C.Nonempty) (hD : D.Nonempty) :
    0 < cellWeight C D := div_pos (by exact_mod_cast hD.card_pos) (by exact_mod_cast hC.card_pos)

theorem cellMean_apply {ι : Type*} [Fintype ι] (C : Finset Ω)
    (A : Ω → EuclideanSpace ℝ ι) (i : ι) :
    cellMean C A i = cellAvg C (fun x => A x i) := by
  simp [cellMean, cellAvg, div_eq_mul_inv, mul_comm]

variable [DecidableEq Ω]

theorem partAvg_const {C : Finset Ω} (P : Finpartition C) (hC : C.Nonempty) (b : ℝ) :
    partAvg P (fun _ => b) = b := by
  have hc : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  unfold partAvg cellWeight
  rw [← sum_mul, ← sum_div, ← Nat.cast_sum, P.sum_card_parts, div_self hc, one_mul]

theorem partAvg_nonneg {C : Finset Ω} (P : Finpartition C) {f : Finset Ω → ℝ}
    (h : ∀ D ∈ P.parts, 0 ≤ f D) : 0 ≤ partAvg P f :=
  sum_nonneg fun D hD => mul_nonneg (cellWeight_nonneg _ _) (h D hD)

theorem partAvg_mono {C : Finset Ω} (P : Finpartition C) {f g : Finset Ω → ℝ}
    (h : ∀ D ∈ P.parts, f D ≤ g D) : partAvg P f ≤ partAvg P g :=
  sum_le_sum fun D hD => mul_le_mul_of_nonneg_left (h D hD) (cellWeight_nonneg _ _)

theorem partAvg_add {C : Finset Ω} (P : Finpartition C) (f g : Finset Ω → ℝ) :
    partAvg P (fun D => f D + g D) = partAvg P f + partAvg P g := by
  simp [partAvg, mul_add, sum_add_distrib]

theorem partAvg_cellAvg {C : Finset Ω} (P : Finpartition C) (hC : C.Nonempty) (f : Ω → ℝ) :
    partAvg P (fun D => cellAvg D f) = cellAvg C f := by
  classical
  have hden : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  unfold partAvg cellWeight cellAvg
  have hsum : (∑ x ∈ C, f x) = ∑ D ∈ P.parts, ∑ x ∈ D, f x := by
    calc _ = ∑ x ∈ P.parts.biUnion id, f x := congrArg (fun s : Finset Ω => ∑ x ∈ s, f x) P.biUnion_parts.symm
         _ = _ := sum_biUnion P.supIndep.pairwiseDisjoint
  rw [hsum, sum_div]
  apply sum_congr rfl
  intro D hD
  have h : (D.card : ℝ) ≠ 0 := by exact_mod_cast (P.nonempty_of_mem_parts hD).card_pos.ne'
  field_simp

end
end DMMAC

