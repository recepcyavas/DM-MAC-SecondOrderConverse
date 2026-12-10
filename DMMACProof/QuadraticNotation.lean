import DMMACProof.QuadraticAlgebra

/-! Coordinate conventions for the quadratic bound in Lemma 4. -/
namespace DMMAC
open Finset Matrix
open scoped BigOperators Matrix.Norms.Frobenius
variable {d : Type*} [Fintype d]

theorem quadFrobSq_eq_frobenius_norm_sq (Q : Matrix d d ℝ) : quadFrobSq Q = ‖Q‖^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [quadFrobSq,Fintype.sum_prod_type,Real.norm_eq_abs]

theorem quadEval_eq_dotProduct_mulVec (Q : Matrix d d ℝ) (v : EuclideanSpace ℝ d) :
    quadEval Q v = dotProduct (fun i => v i) (Q.mulVec (fun i => v i)) := by
  simp only [quadEval,quadPair,quadOuter,Matrix.of_apply,Fintype.sum_prod_type,dotProduct,
    Matrix.mulVec,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun _ _ => by ring

end DMMAC
