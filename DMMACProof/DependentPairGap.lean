import DMMACProof.DependentPairLaws
import DMMACProof.PairedChannel
import DMMACProof.ConditionalGapMinor
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The conditional dependence of the inputs for one use and for a pair of uses. -/
namespace DMMAC

open InfoTheory
open scoped Kronecker
noncomputable section

private theorem dependentMAC_minor_ne_zero (q : Set.Ioo (0 : ℝ) (1/2)) (y : Bool) :
    (dependentMAC q).transition (false,false) y * (dependentMAC q).transition (true,true) y -
      (dependentMAC q).transition (false,true) y * (dependentMAC q).transition (true,false) y ≠ 0 := by
  rw [dependentMAC_minor]
  have h : 0 < 1-2*q.1 := by linarith [q.2.2]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h.ne')) (by norm_num)

theorem dependentMAC_positiveGap (q : Set.Ioo (0 : ℝ) (1/2)) :
    positiveGap (dependentMAC q) binaryUniform binaryUniform :=
  positiveGap_of_channel_minor (dependentMAC q) binaryUniform_isPMF binaryUniform_isPMF
    (fun _ => by norm_num) (fun _ => by norm_num) (dependentMAC_pos q)
    false true false true false (sub_ne_zero.mp (dependentMAC_minor_ne_zero q false))

private def dependentSlice (q : Set.Ioo (0 : ℝ) (1/2)) (y : Bool) : Matrix Bool Bool ℝ :=
  fun a b => (dependentMAC q).transition (a,b) y

private theorem dependentSlice_det (q : Set.Ioo (0 : ℝ) (1/2)) (y : Bool) :
    (dependentSlice q y).det = -(1-2*q.1)^2/4 := by
  rw [← Matrix.det_reindex_self finTwoEquiv.symm, Matrix.det_fin_two]
  exact dependentMAC_minor q y

/-- Each output slice of the paired channel is a rank-four Kronecker product. -/
theorem dependentPair_slice_rank (q : Set.Ioo (0 : ℝ) (1/2)) (y : Bool × Bool) :
    Matrix.rank (fun a b => (dependentMAC q).paired.transition (a,b) y :
      Matrix (Bool × Bool) (Bool × Bool) ℝ) = 4 := by
  let A : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
    fun a b => (dependentMAC q).paired.transition (a,b) y
  have he : A = dependentSlice q y.1 ⊗ₖ dependentSlice q y.2 := rfl
  have hdet (z : Bool) : (dependentSlice q z).det ≠ 0 := by
    rw [dependentSlice_det, ← dependentMAC_minor q z]
    exact dependentMAC_minor_ne_zero q z
  have ha : A.det ≠ 0 := by
    rw [he, Matrix.det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ (hdet _)) (pow_ne_zero _ (hdet _))
  change A.rank = _
  rw [Matrix.rank_of_det_ne_zero ha]
  decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
/-- The paired distributions have full support when the correlations are
strictly inside the endpoint, and one output slice has a nonzero minor. -/
theorem dependentPair_positiveGap (q : Set.Ioo (0 : ℝ) (1/2)) (ρ : ℝ) (hρ : |ρ| < 1) :
    positiveGap (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) := by
  have hn : |(-ρ)| < 1 := by simpa using hρ
  apply positiveGap_of_channel_minor (dependentMAC q).paired (p₁ := binaryPairLaw (-ρ)) (p₂ := binaryPairLaw ρ)
    (binaryPairLaw_marginals hn.le).pmf (binaryPairLaw_marginals hρ.le).pmf
    (binaryPairLaw_pos hn) (binaryPairLaw_pos hρ) ((dependentMAC q).paired_pos (dependentMAC_pos q))
    (false,false) (true,false) (false,false) (true,false) (false,false)
  apply sub_ne_zero.mp
  let w := fun a b => (dependentMAC q).transition (a,b) false
  have hw : 0 < w false false := dependentMAC_pos q _ _
  change (w false false*w false false)*(w true true*w false false) -
    (w false true*w false false)*(w true false*w false false) ≠ 0
  rw [show (w false false*w false false)*(w true true*w false false) -
      (w false true*w false false)*(w true false*w false false) =
        (w false false*w true true - w false true*w true false) * (w false false)^2 by ring]
  exact mul_ne_zero (dependentMAC_minor_ne_zero q false) (pow_ne_zero _ hw.ne')

end
end DMMAC
