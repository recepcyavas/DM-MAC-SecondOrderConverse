import DMMACProof.SubmissionComplexSlice
import DMMACProof.SubmissionIncidenceDerivative
import DMMACProof.SubmissionTwoUseCharts

/-! Embedding a real two-use cancellation equation into the complex calculation. -/
namespace DMMAC.Genericity.Congruence
open Matrix Finset Set
open scoped Kronecker
noncomputable section

def complexMatrix {A B : Type*} (M : Matrix A B ℝ) : Matrix A B ℂ :=
  fun i j => (M i j : ℂ)

theorem rank_le_complex {A B : Type*} [Fintype A] [Fintype B] (M : Matrix A B ℝ) :
    M.rank ≤ (complexMatrix M).rank := by
  apply real_dimension_le_complex
  rintro _ ⟨v,rfl⟩
  use fun j => (v j : ℂ)
  ext i
  simp [complexMatrix,Matrix.mulVec,dotProduct]

theorem real_cancellation {A B : Type*} [Fintype A] [Fintype B]
    (z : ℕ) (K : Matrix ((A ⊕ B) ⊕ Fin z) (A × B) ℝ)
    (R : Matrix A A ℝ) (S : Matrix B B ℝ)
    (h : K*(R ⊗ₖ S)*Kᵀ = -fromBlocks (fromBlocks R 0 0 S) 0 0 (0 : Matrix (Fin z) (Fin z) ℝ)) :
    equation (complexMatrix R ⊗ₖ complexMatrix S)
      (paddedSum (complexMatrix R) (complexMatrix S) z) (embedReal _ (fun ij => K ij.1 ij.2)) = 0 := by
  ext ij
  obtain ⟨i,j⟩ := ij
  have he := congrArg (fun T : Matrix _ _ ℝ => (T i j : ℂ)) h
  change (∑ b, (∑ a, (K i a : ℂ) * ((R a.1 b.1 : ℂ)*(S a.2 b.2 : ℂ))) * (K j b : ℂ)) +
      paddedSum (complexMatrix R) (complexMatrix S) z i j = 0
  have hs : (paddedSum (complexMatrix R) (complexMatrix S) z i j) =
      ((fromBlocks (fromBlocks R 0 0 S) 0 0 (0 : Matrix (Fin z) (Fin z) ℝ) i j : ℝ) : ℂ) := by
    cases i with
    | inr i => cases j <;> simp [paddedSum]
    | inl i =>
      cases j with
      | inr j => simp [paddedSum]
      | inl j => cases i <;> cases j <;> simp [paddedSum,complexMatrix]
  rw [hs]
  have hentry (x y : A × B) : (R ⊗ₖ S) x y = R x.1 y.1 * S x.2 y.2 := rfl
  simp only [Matrix.mul_apply, hentry, Matrix.transpose_apply,Matrix.neg_apply,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_neg] at he
  exact add_eq_zero_iff_eq_neg.mpr he

end
end DMMAC.Genericity.Congruence

