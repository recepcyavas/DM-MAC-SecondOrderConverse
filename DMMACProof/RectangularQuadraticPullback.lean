import DMMACProof.QuadraticNotation

/-! Pull back a bilinear form through an arbitrary rectangular matrix. -/
namespace DMMAC
open Matrix
open Finset
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace
open Classical
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The linear image with the usual Euclidean norms on both coordinate spaces. -/
def matrixImage (C : Matrix I J ℝ) (x : EuclideanSpace ℝ J) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (C.mulVec (fun j => x j))

theorem matrixImage_norm_le (C : Matrix I J ℝ) (x : EuclideanSpace ℝ J) :
    ‖matrixImage C x‖ ≤ ‖C‖*‖x‖ :=
  Matrix.l2_opNorm_mulVec C x

theorem matrixImage_adj (C : Matrix I J ℝ) (x : EuclideanSpace ℝ J) (v : EuclideanSpace ℝ I) :
    ⟪v,matrixImage C x⟫_ℝ = ⟪matrixImage Cᵀ v,x⟫_ℝ := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  change (C *ᵥ (fun j => x j)) ⬝ᵥ (fun i => v i) = (fun j => x j) ⬝ᵥ (Cᵀ *ᵥ (fun i => v i))
  rw [dotProduct_comm,dotProduct_mulVec,dotProduct_comm (fun j => x j)]
  rw [show (fun i => v i) ᵥ* C = Cᵀ *ᵥ (fun i => v i) by rw [← vecMul_transpose,transpose_transpose]]

theorem matrixImage_quad (C : Matrix I J ℝ) (Q : Matrix I I ℝ) (x : EuclideanSpace ℝ J) :
    quadEval Q (matrixImage C x) = quadEval (Cᵀ*Q*C) x := by
  simp only [quadEval_eq_dotProduct_mulVec]
  let v : J → ℝ := fun j => x j
  change (C *ᵥ v) ⬝ᵥ (Q *ᵥ (C *ᵥ v)) = v ⬝ᵥ ((Cᵀ*Q*C) *ᵥ v)
  calc
    _ = (v ᵥ* Cᵀ) ⬝ᵥ (Q *ᵥ (C *ᵥ v)) := by rw [vecMul_transpose]
    _ = v ⬝ᵥ (Cᵀ *ᵥ (Q *ᵥ (C *ᵥ v))) := (dotProduct_mulVec _ _ _).symm
    _ = _ := by rw [mulVec_mulVec,mulVec_mulVec]

private def rectangularFrobSq {T U : Type*} [Fintype T] [Fintype U] (A : Matrix T U ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j)^2

private theorem rectangularFrobSq_transpose {T U : Type*} [Fintype T] [Fintype U] (A : Matrix T U ℝ) :
    rectangularFrobSq Aᵀ = rectangularFrobSq A := sum_comm

private theorem quadFrobSq_rectangular {T : Type*} [Fintype T] (A : Matrix T T ℝ) :
    quadFrobSq A = rectangularFrobSq A := Fintype.sum_prod_type _

theorem opNorm_transpose_real (C : Matrix I J ℝ) : ‖Cᵀ‖ = ‖C‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose C

private theorem rectangularFrobSq_right_mul {T : Type*} [Fintype T]
    (C : Matrix I J ℝ) (A : Matrix T I ℝ) :
    rectangularFrobSq (A*C) ≤ ‖C‖^2*rectangularFrobSq A := by
  unfold rectangularFrobSq
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  let v : EuclideanSpace ℝ I := WithLp.toLp 2 (A t)
  have hm : ‖matrixImage Cᵀ v‖ ≤ ‖C‖*‖v‖ := by
    simpa only [opNorm_transpose_real] using matrixImage_norm_le Cᵀ v
  have h := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at h
  have hRow (j : J) : (A*C) t j = matrixImage Cᵀ v j := by
    change (∑ i, A t i*C i j) = ∑ i, C i j*A t i
    apply sum_congr rfl
    intro i _
    rw [mul_comm]
  simpa only [hRow,v] using h

theorem matrixImage_frob_pullback (C : Matrix I J ℝ) (Q : Matrix I I ℝ) :
    quadFrobSq (Cᵀ*Q*C) ≤ ‖C‖^4*quadFrobSq Q := by
  have hleft : rectangularFrobSq (Cᵀ*Q) ≤ ‖C‖^2*rectangularFrobSq Q := by
    have h := rectangularFrobSq_right_mul C Qᵀ
    rw [show Qᵀ*C = (Cᵀ*Q)ᵀ by rw [transpose_mul,transpose_transpose],
      rectangularFrobSq_transpose,rectangularFrobSq_transpose] at h
    exact h
  rw [quadFrobSq_rectangular,quadFrobSq_rectangular]
  refine (rectangularFrobSq_right_mul C (Cᵀ*Q)).trans ?_
  have h := mul_le_mul_of_nonneg_left hleft (sq_nonneg ‖C‖)
  exact h.trans_eq (by ring)

end
end DMMAC
