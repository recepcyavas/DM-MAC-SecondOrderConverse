import DMMACProof.AdderTripleMoments
import DMMACProof.PartBInteractionVarianceAverage

/-! Binary covariance blocks reduce to a single scalar covariance.
This is the link from Lemma 14 to the projected interaction variance. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
open Classical

noncomputable section

def binaryIndicatorDirection (a : Bool) : ℝ := if a then 1 else -1

theorem binary_centered_indicator {p : Bool → ℝ} (hp : IsPMF p) (a x : Bool) :
    (if x = a then (1:ℝ) else 0)-p a =
      (binaryValue x-p true)*binaryIndicatorDirection a := by
  have h := hp.sum_eq_one
  rw [Fintype.sum_bool] at h
  cases a <;> cases x <;> simp [binaryValue,binaryIndicatorDirection] <;> linarith

variable {M : Type*} [Fintype M] {n : ℕ}

def binaryCenteredCellWord (J : Finset M) (word : M → Fin n → Bool) (m : M) (t : Fin n) : ℝ :=
  binaryValue (word m t)-cellSymbolPMF J word t true

theorem binaryCenteredCellWord_mean (J : Finset M) (hJ : J.Nonempty)
    (word : M → Fin n → Bool) (t : Fin n) :
    expect (cellUniform J) (fun m => binaryCenteredCellWord J word m t) = 0 := by
  unfold binaryCenteredCellWord
  rw [expect_sub,expect_const (cellUniform_isPMF J hJ),expect_cellUniform]
  apply sub_eq_zero.mpr
  unfold cellSymbolPMF
  apply congrArg (cellAvg J)
  funext m
  cases hk : word m t <;> simp [binaryValue,hk]

def binaryCellCov (J : Finset M) (word : M → Fin n → Bool) (s t : Fin n) : ℝ :=
  centeredScalarCov (cellUniform J) (binaryCenteredCellWord J word) s t

/-- The covariance block is the scalar covariance times the common rank-one
matrix of the binary indicator direction. -/
theorem interactionCellBlock_binary (J : Finset M) (hJ : J.Nonempty)
    (word : M → Fin n → Bool) (s t : Fin n) (a b : Bool) :
    interactionCellBlock J word (s,t) (a,b) =
      binaryCellCov J word s t*binaryIndicatorDirection a*binaryIndicatorDirection b := by
  let p : Fin n → Bool → ℝ := fun _ _ => 0
  rw [interactionCellBlock,← cellCov_block J hJ word p]
  simp only [cellCov,Matrix.of_apply]
  change cellAvg J (fun m => (centeredIndicatorStack word p m-cellMean J (centeredIndicatorStack word p)) (s,a)*
    (centeredIndicatorStack word p m-cellMean J (centeredIndicatorStack word p)) (t,b)) = _
  simp_rw [centered_residual_eq J hJ]
  rw [← expect_cellUniform]
  have hcoord (m : M) (j : Fin n) (x : Bool) :
      centeredIndicatorStack word (cellSymbolPMF J word) m (j,x) =
        (binaryValue (word m j)-cellSymbolPMF J word j true)*binaryIndicatorDirection x := by
    have hv := binary_centered_indicator (cellSymbolPMF_isPMF hJ word j) x (word m j)
    by_cases hx : word m j = x <;>
      simpa only [centeredIndicatorStack,WithLp.ofLp_toLp,hx,if_true,if_false] using hv
  simp_rw [hcoord]
  have he : (fun m => ((binaryValue (word m s)-cellSymbolPMF J word s true)*binaryIndicatorDirection a)*
     ((binaryValue (word m t)-cellSymbolPMF J word t true)*binaryIndicatorDirection b)) =
      fun m => (binaryIndicatorDirection a * binaryIndicatorDirection b) *
        (binaryCenteredCellWord J word m s * binaryCenteredCellWord J word m t) := by
    funext m
    unfold binaryCenteredCellWord
    ring
  rw [he,expect_const_mul]
  unfold binaryCellCov centeredScalarCov
  ring

def binaryInteractionCoefficient {I : Type*} (H : I → Bool → Bool → ℝ) (t : I) : ℝ :=
  ∑ a, ∑ b, H t a b*binaryIndicatorDirection a*binaryIndicatorDirection b

/-- Equation (sigma_term) before its division by the blocklength. -/
theorem interactionPairTerm_binary {I : Type*} (H : I → Bool → Bool → ℝ)
    (k l : I → I → ℝ) (st : I × I) :
    interactionPairTerm H
      (fun st a => k st.1 st.2*binaryIndicatorDirection a.1*binaryIndicatorDirection a.2)
      (fun st b => l st.1 st.2*binaryIndicatorDirection b.1*binaryIndicatorDirection b.2) st =
      binaryInteractionCoefficient H st.1 * binaryInteractionCoefficient H st.2 *
        k st.1 st.2 * l st.1 st.2 := by
  simp [interactionPairTerm,binaryInteractionCoefficient,Fintype.sum_prod_type,Fintype.sum_bool,
    binaryIndicatorDirection] <;> ring

end
end DMMAC
