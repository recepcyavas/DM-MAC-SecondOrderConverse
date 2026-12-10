import DMMACProof.BlockMatrices

/-! The operator-norm estimate after deleting complete diagonal time blocks. -/
namespace DMMAC
open Finset Matrix
open scoped BigOperators InnerProductSpace
noncomputable section
variable {D T I : Type*} [Fintype D] [Fintype T] [Fintype I]

theorem abs_quadEval_le_opNorm [DecidableEq D] (Q : Matrix D D ℝ) (v : EuclideanSpace ℝ D) :
    |quadEval Q v| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖v‖^2 := by
  rw [quadEval_eq_dotProduct_mulVec, ← Matrix.inner_toEuclideanCLM]
  calc _ ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q v‖ := abs_real_inner_le_norm _ _
       _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖v‖) :=
         mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
       _ = _ := by ring

theorem opNorm_le_of_quadBounds [DecidableEq D] {Q : Matrix D D ℝ} (hs : Q.IsSymm)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ v : EuclideanSpace ℝ D, |quadEval Q v| ≤ b*‖v‖^2) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ ≤ b := by
  have hsym : (Matrix.toEuclideanCLM (𝕜 := ℝ) Q).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hs)
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hsym]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simp [hx, ContinuousLinearMap.rayleighQuotient, hb]
  have hn : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    abs_div, abs_of_pos hn, div_le_iff₀ hn]
  change |⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Q x,x⟫_ℝ| ≤ _
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM, ← quadEval_eq_dotProduct_mulVec]
  exact h x

private def timeComponent [DecidableEq T] (s : T) (v : EuclideanSpace ℝ (T × I)) :
    EuclideanSpace ℝ (T × I) := WithLp.toLp 2 fun a => if s = a.1 then v a else 0

private theorem quadEval_timeComponent [DecidableEq T] (Q : Matrix (T × I) (T × I) ℝ)
    (v : EuclideanSpace ℝ (T × I)) (s : T) :
    quadEval Q (timeComponent s v) = blockTerm Q v s s := by
  rw [quadEval_blocks]
  calc
    _ = ∑ x : T, ∑ y : T, if s = x ∧ s = y then blockTerm Q v s s else 0 := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases hx : s=x <;> by_cases hy : s=y <;> simp_all [blockTerm,timeComponent]
    _ = _ := by simp [ite_and]

private theorem sum_timeComponent_norm [DecidableEq T] (v : EuclideanSpace ℝ (T × I)) :
    ∑ s, ‖timeComponent s v‖^2 = ‖v‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  trans ∑ t : T, if s=t then ∑ i, (v (s,i))^2 else 0
  · apply sum_congr rfl
    intro t _
    by_cases h : s=t <;> simp_all [timeComponent]
  · simp

/-- A positive quadratic form bounded by b times the squared norm retains a two-sided
bound with the same b when its diagonal time blocks are removed. -/
theorem offBlock_opNorm_le [DecidableEq T] [DecidableEq I] {Q : Matrix (T × I) (T × I) ℝ}
    (hs : Q.IsSymm) {b : ℝ} (hb : 0 ≤ b)
    (hpos : ∀ v, 0 ≤ quadEval Q v) (hcap : ∀ v, quadEval Q v ≤ b * ‖v‖^2) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (offBlock Q)‖ ≤ b := by
  apply opNorm_le_of_quadBounds (offBlock_symm hs) hb
  intro v
  have hsplit : quadEval (offBlock Q) v + ∑ s, quadEval Q (timeComponent s v) = quadEval Q v := by
    rw [quadEval_offBlock_eq_sum, quadEval_blocks Q v, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    rw [quadEval_timeComponent, sum_erase_add _ _ (mem_univ s)]
  have hlo : 0 ≤ ∑ s, quadEval Q (timeComponent s v) := sum_nonneg fun _ _ => hpos _
  have hhi : ∑ s, quadEval Q (timeComponent s v) ≤ b * ‖v‖^2 := by
    rw [← sum_timeComponent_norm v, mul_sum]
    exact sum_le_sum (fun s _ => hcap _)
  exact abs_le.mpr ⟨by linarith only [hsplit,hhi,hpos v], by linarith only [hsplit,hlo,hcap v]⟩

end
end DMMAC
