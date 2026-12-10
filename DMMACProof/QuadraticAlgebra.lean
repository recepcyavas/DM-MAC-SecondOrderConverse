module
public import Mathlib

/-! Finite Euclidean algebra for the quadratic split in Appendix A. -/
@[expose] public section
namespace DMMAC
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {d : Type*} [Fintype d]

/-- Squared Frobenius norm in the coordinate basis of the codeword. -/
def quadFrobSq (Q : Matrix d d ℝ) : ℝ := ∑ ij : d × d, Q ij.1 ij.2 ^ 2

def quadPair (Q K : Matrix d d ℝ) : ℝ := ∑ ij : d × d, Q ij.1 ij.2 * K ij.1 ij.2

def quadOuter (v : EuclideanSpace ℝ d) : Matrix d d ℝ := Matrix.of fun i j => v i * v j

/-- The quadratic statistic zᵀQz. -/
def quadEval (Q : Matrix d d ℝ) (v : EuclideanSpace ℝ d) : ℝ := quadPair Q (quadOuter v)

theorem quadFrobSq_nonneg (Q : Matrix d d ℝ) : 0 ≤ quadFrobSq Q :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem quadPair_sq_le (Q K : Matrix d d ℝ) : (quadPair Q K)^2 ≤ quadFrobSq Q * quadFrobSq K :=
  sum_mul_sq_le_sq_mul_sq univ _ _

theorem quadFrobSq_outer (v : EuclideanSpace ℝ d) : quadFrobSq (quadOuter v) = (‖v‖^2)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sq (∑ i, (v i)^2)]
  simp only [quadFrobSq, quadOuter, Matrix.of_apply, Fintype.sum_prod_type, mul_pow,
    Finset.sum_mul, Finset.mul_sum]
  exact sum_comm

theorem abs_quadEval_le (Q : Matrix d d ℝ) (v : EuclideanSpace ℝ d) (hQ : quadFrobSq Q = 1) :
    |quadEval Q v| ≤ ‖v‖^2 := by
  have h := quadPair_sq_le Q (quadOuter v)
  rw [hQ,one_mul,quadFrobSq_outer] at h
  exact abs_le_of_sq_le_sq h (sq_nonneg _)

theorem quadPair_add_right (Q K M : Matrix d d ℝ) : quadPair Q (K+M) = quadPair Q K + quadPair Q M := by
  simp [quadPair,mul_add,sum_add_distrib]

theorem quadPair_sub_right (Q K M : Matrix d d ℝ) : quadPair Q (K-M) = quadPair Q K - quadPair Q M := by
  simp [quadPair,mul_sub,sum_sub_distrib]

theorem quadFrobSq_sub (K H : Matrix d d ℝ) :
    quadFrobSq (K-H) = quadFrobSq K - 2 * quadPair H K + quadFrobSq H := by
  unfold quadFrobSq quadPair
  rw [mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro _ _
  simp only [Matrix.sub_apply]
  ring

theorem quadPair_self (Q : Matrix d d ℝ) : quadPair Q Q = quadFrobSq Q := by
  simp [quadPair,quadFrobSq,pow_two]

theorem quadPair_smul_left (c : ℝ) (Q K : Matrix d d ℝ) : quadPair (c • Q) K = c * quadPair Q K := by
  simp [quadPair,Finset.mul_sum,mul_assoc]

theorem quadFrobSq_smul (c : ℝ) (Q : Matrix d d ℝ) : quadFrobSq (c • Q) = c^2 * quadFrobSq Q := by
  simp [quadFrobSq,Finset.mul_sum,mul_pow]

/-- Young's inequality bounds a scalar Frobenius contrast directly by the
squared fluctuation; it also works for a singular covariance. -/
theorem quadPair_young {a : ℝ} (ha : 0 < a) {Q K : Matrix d d ℝ} (hQ : quadFrobSq Q = 1) :
    quadPair Q K ≤ a/2 + quadFrobSq K/(2*a) := by
  have h := quadPair_sq_le Q K
  rw [hQ,one_mul] at h
  have hd : 0 < 2*a := by positivity
  have hstep : quadPair Q K - a/2 ≤ quadFrobSq K/(2*a) := (le_div_iff₀ hd).2 (by
    nlinarith [sq_nonneg (quadPair Q K - a)])
  linarith

end
end DMMAC
