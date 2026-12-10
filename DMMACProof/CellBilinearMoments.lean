import DMMACProof.BilinearVectorBounds
import DMMACProof.CodebookPartitionBounds
import DMMACProof.PairCellObservation
import DMMACProof.FiniteCovarianceBounds

/-! Apply the bilinear vector hypotheses to actual messages in one cell. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section
variable {M X : Type*} [Fintype M] [Fintype X] {n : ℕ}

theorem uniform_cell_subtype_positive (J : Finset M) (m : J) :
    0 < uniformPMF J m := by
  have hJ : Nonempty J := ⟨m⟩
  unfold uniformPMF
  positivity

/-- The uniform law on the cell subtype agrees with the finite cell average
on tests lifted from the ambient messages. -/
theorem expect_uniform_cell_subtype (J : Finset M) (f : M → ℝ) :
    expect (uniformPMF J) (fun m => f m.val) = cellAvg J f := by
  unfold expect uniformPMF cellAvg
  simp only [Fintype.card_coe, one_div, div_eq_mul_inv, one_mul, ← sum_mul]
  rw [Finset.sum_coe_sort]

def centeredCellWord (J : Finset M) (word : M → Fin n → X) (m : J) :
    EuclideanSpace ℝ (Fin n × X) :=
  centeredIndicatorStack word (cellSymbolPMF J word) m.val

/-- The cell retains every projection bound of Part A after restriction to its
positive support, with covariance written for the actual centered vectors. -/
theorem centeredCellWord_bounds (J : Finset M) (hJ : J.Nonempty)
    (word : M → Fin n → X) (p : Fin n → X → ℝ) {β T : ℝ}
    (hmgf : CellMGF β J (centeredIndicatorStack word p))
    (hquad : quadStable T J (centeredIndicatorStack word p))
    (hcov : CellCovBound β J (centeredIndicatorStack word p)) :
    BilinearVectorBounds (uniformPMF J) (centeredCellWord J word) (2*n) β T ∧
    (∀ v, variance (uniformPMF J) (fun m => ⟪v,centeredCellWord J word m⟫_ℝ) ≤
      2*β*‖v‖^2) := by
  let Z := centeredIndicatorStack word (cellSymbolPMF J word)
  let A := centeredIndicatorStack word p
  let : Nonempty J := hJ.coe_sort
  have hz (m : M) : Z m = A m-cellMean J A := (centered_residual_eq J hJ word p m).symm
  have h0 (i : Fin n × X) : expect (uniformPMF J) (fun m => centeredCellWord J word m i) = 0 := by
    change expect (uniformPMF J) (fun m => Z m.val i) = 0
    rw [expect_uniform_cell_subtype J (fun m => Z m i)]
    change cellAvg J (fun m => (if word m i.1 = i.2 then (1:ℝ) else 0)-cellSymbolPMF J word i.1 i.2) = _
    change QCalc.avgL J _ = _
    rw [QCalc.lin_sub]
    change cellSymbolPMF J word i.1 i.2 - cellAvg J (fun _ => cellSymbolPMF J word i.1 i.2) = 0
    rw [QCalc.avg_const hJ,sub_self]
  have hp : IsPMF (uniformPMF J) := uniformPMF_isPMF
  have hm : meanVec (uniformPMF J) (centeredCellWord J word) = 0 := by
    ext i
    exact h0 i
  refine ⟨⟨h0,?_,?_,?_⟩,?_⟩
  · intro m
    change ‖Z m.val‖^2 ≤ _
    exact codeVector_norm_sq_le word (cellSymbolPMF_isPMF hJ word) _
  · intro v
    change expect (uniformPMF J) (fun m => Real.exp ⟪v,Z m.val⟫_ℝ) ≤ _
    rw [expect_uniform_cell_subtype J (fun m => Real.exp ⟪v,Z m⟫_ℝ)]
    simp_rw [hz]
    exact hmgf v
  · intro Q hQ
    change variance (uniformPMF J) (fun m => quadEval Q (Z m.val)) ≤ _
    unfold variance
    rw [expect_uniform_cell_subtype J (fun m => quadEval Q (Z m))]
    rw [expect_uniform_cell_subtype J
      (fun m => (quadEval Q (Z m)-cellAvg J (fun j => quadEval Q (Z j)))^2)]
    simp_rw [hz]
    exact hquad Q hQ
  · intro v
    have he : expect (uniformPMF J) (fun m => ⟪v,centeredCellWord J word m⟫_ℝ) = 0 := by
      rw [expect_innerVec,hm,inner_zero_right]
    unfold variance
    simp only [he,sub_zero]
    change expect (uniformPMF J) (fun m => (⟪v,Z m.val⟫_ℝ)^2) ≤ _
    rw [expect_uniform_cell_subtype J (fun m => (⟪v,Z m⟫_ℝ)^2)]
    simp_rw [hz]
    exact hcov v

end
end DMMAC
