import DMMACProof.CompensatedVariance
import DMMACProof.BilinearSecondMoment

/-! Means of the compensated covariance and the bilinear square. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section
variable {M N I : Type*} [Fintype M] [Fintype N] [Fintype I]

def meanMatrix (p : M → ℝ) (A : M → Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => expect p (fun m => A m i j)

/-- Total covariance for a finite mixture with a prescribed marginal second moment.
The conditional means may be vectors from a discrete input law. -/
theorem compensated_covariance_mean {p : M → ℝ} (hp : IsPMF p)
    (Z : M → I → ℝ) (second : M → Matrix I I ℝ) (K : Matrix I I ℝ)
    (hK : ∀ i j, K i j = expect p (fun m => second m i j) -
      expect p (fun m => Z m i)*expect p (fun m => Z m j)) :
    meanMatrix p (fun m => Matrix.of fun i j => K i j - (second m i j - Z m i*Z m j)) =
      finiteCovariance p Z := by
  ext i j
  simp only [meanMatrix,finiteCovariance,Matrix.of_apply,expect_sub,expect_const hp]
  linarith only [hK i j]

/-- Expectation of the random quadratic test, after the row mean matrix is taken. -/
theorem compensated_quadratic_mean {p : M → ℝ} {q : N → ℝ}
    (A : M → Matrix I I ℝ) (Z : N → EuclideanSpace ℝ I)
    (hz : ∀ i, expect q (fun z => Z z i) = 0) :
    expect (prodDist p q) (fun z => quadEval (A z.1) (Z z.2)) =
      quadPair (meanMatrix p A) (finiteCovariance q (fun z i => Z z i)) := by
  rw [expect_prod_fst]
  have h0 : (WithLp.toLp 2 (fun i => expect q (fun z => Z z i)) : EuclideanSpace ℝ I) = 0 := by
    ext i
    exact hz i
  simp_rw [expect_quadEval,h0]
  have hzero (Q : Matrix I I ℝ) : quadEval Q (0 : EuclideanSpace ℝ I) = 0 := by
    simp [quadEval,quadPair,quadOuter]
  simp only [hzero,add_zero,quadPair,meanMatrix,Matrix.of_apply]
  rw [expect_sum]
  apply sum_congr rfl
  intro ij _
  rw [show (fun m => A m ij.1 ij.2 * finiteCovariance q (fun z i => Z z i) ij.1 ij.2) =
      (fun m => finiteCovariance q (fun z i => Z z i) ij.1 ij.2 * A m ij.1 ij.2) by
        funext m; ring,expect_const_mul,mul_comm]

end
end DMMAC
