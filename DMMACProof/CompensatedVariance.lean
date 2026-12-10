import DMMACProof.FiniteCovarianceBounds
import DMMACProof.OutputCorrelation

/-! The total-variance calculation for the compensated quadratic term in Appendix C. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section
variable {M N I : Type*} [Fintype M] [Fintype N] [Fintype I]

private theorem variance_two_stage {p : M → ℝ} {q : N → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (g : M × N → ℝ) :
    variance (prodDist p q) g =
      expect p (fun m => variance q (fun n => g (m,n))) +
      variance p (fun m => expect q (fun n => g (m,n))) := by
  rw [variance_eq (hp.prodDist hq),expect_prod_fst,expect_prod_fst,variance_eq hp]
  simp_rw [variance_eq hq,expect_sub]
  ring

/-- The variance calculation in (theta_var), before substituting the bounds on
the conditional covariance and its averaged quadratic projections. -/
theorem compensated_quadratic_variance {p : M → ℝ} {q : N → ℝ}
    (hp : IsPMF p) (hq : IsPMF q)
    (A : M → Matrix I I ℝ) (Z : N → EuclideanSpace ℝ I)
    (hA : ∀ m, (A m).IsSymm) (hZ : ∀ i, expect q (fun n => Z n i) = 0)
    {B T K : ℝ} (hB : ∀ m, quadFrobSq (A m) ≤ B) (hT : 0 ≤ T)
    (hquad : ∀ Q : Matrix I I ℝ, Q.IsSymm →
      variance q (fun n => quadEval Q (Z n)) ≤ T*quadFrobSq Q)
    (htrace : ∀ Q : Matrix I I ℝ, Q.IsSymm →
      variance p (fun m => quadPair Q (A m)) ≤ K*quadFrobSq Q) :
    variance (prodDist p q) (fun z => quadEval (A z.1) (Z z.2)) ≤
      T*B + K*quadFrobSq (finiteCovariance q (fun n i => Z n i)) := by
  let S := finiteCovariance q (fun n i => Z n i)
  have hS : S.IsSymm := by
    ext i j
    simp only [S,finiteCovariance,Matrix.transpose_apply,Matrix.of_apply]
    simp_rw [mul_comm]
  have hv (m : M) : variance q (fun n => quadEval (A m) (Z n)) ≤ T*B :=
    (hquad (A m) (hA m)).trans (mul_le_mul_of_nonneg_left (hB m) hT)
  have hm (m : M) : expect q (fun n => quadEval (A m) (Z n)) = quadPair S (A m) := by
    rw [expect_quadEval,quadPair_comm (A m) S]
    have h0 : (WithLp.toLp 2 (fun i => expect q (fun n => Z n i)) :
        EuclideanSpace ℝ I) = 0 := by
      ext i
      exact hZ i
    rw [h0]
    simp [quadEval,quadPair,quadOuter]
  rw [variance_two_stage hp hq]
  simp_rw [hm]
  apply add_le_add
  · exact (expect_mono hp.nonneg hv).trans_eq (expect_const hp _)
  · exact htrace S hS

end
end DMMAC
