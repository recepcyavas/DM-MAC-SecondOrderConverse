import DMMACProof.LinearCellBounds
import DMMACProof.QuadraticPotential
import DMMACProof.QuadraticNotation

/-! Covariance handoff from the linear projection estimate, Appendix A (255). -/
namespace DMMAC
open Finset Matrix
open scoped InnerProductSpace
noncomputable section
variable {Ω d : Type*} [Fintype d]

private theorem covHermitian (C : Finset Ω) (A : Ω → EuclideanSpace ℝ d) :
    (cellCov C A).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial,cellCov,Matrix.of_apply]
  congr 1
  funext x
  ring

private theorem covDot (C : Finset Ω) (A : Ω → EuclideanSpace ℝ d) (x : d → ℝ) :
    dotProduct x ((cellCov C A).mulVec x) =
      cellAvg C (fun z => (centeredProj C A (WithLp.toLp 2 x) z)^2) := by
  by_cases hc : C.Nonempty
  · exact (quadEval_eq_dotProduct_mulVec (cellCov C A) (WithLp.toLp 2 x)).symm.trans
      (quadEval_cov C hc A _)
  · rw [not_nonempty_iff_eq_empty.mp hc]
    simp [cellAvg,cellCov,dotProduct,mulVec]

theorem cellCov_posSemidef (C : Finset Ω) (A : Ω → EuclideanSpace ℝ d) :
    (cellCov C A).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (covHermitian C A)
  intro x
  rw [star_trivial,covDot]
  unfold cellAvg
  positivity

/-- A bound on all centered projection second moments gives K ≤ 2βI in the
positive-semidefinite order. -/
theorem cellCov_le_two_beta [DecidableEq d] (C : Finset Ω) (A : Ω → EuclideanSpace ℝ d) {β : ℝ}
    (h : CellCovBound β C A) :
    ((2*β) • (1 : Matrix d d ℝ) - cellCov C A).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isHermitian_one.smul (show IsSelfAdjoint (2*β) from star_trivial _)).sub (covHermitian C A))
  intro x
  rw [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,covDot]
  apply sub_nonneg.mpr
  have hnorm : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ d)‖ ^2 = dotProduct x x := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct,pow_two]
  exact (h (WithLp.toLp 2 x)).trans_eq (congrArg (fun t => (2*β)*t) hnorm)

end
end DMMAC
