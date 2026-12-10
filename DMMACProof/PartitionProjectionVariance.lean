import DMMACProof.CodebookPartitionBounds
import DMMACProof.PairCellObservation
import DMMACProof.FiniteCovarianceBounds

/-! Unconditional projection control from the Part A partitions. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section
variable {M I : Type*} [Fintype M] [Nonempty M] [Fintype I]

private theorem cell_inner_mean (D : Finset M) (A : M → EuclideanSpace ℝ I) (v : EuclideanSpace ℝ I) :
    expect (cellUniform D) (fun m => ⟪v,A m⟫_ℝ) = ⟪v,cellMean D A⟫_ℝ := by
  rw [expect_innerVec]
  congr 1
  ext i
  change expect (cellUniform D) (fun m => A m i) = cellMean D A i
  rw [expect_cellUniform,cellMean_apply]

/-- Variance of a full retained codeword projection, including the variation
of the cell mean. -/
theorem partition_projection_variance (P : Finpartition (univ : Finset M))
    (A : M → EuclideanSpace ℝ I) {b : ℝ}
    (hb : ∀ D ∈ P.parts, CellCovBound b D A) (v : EuclideanSpace ℝ I) :
    variance (uniformPMF M) (fun m => ⟪v,A m⟫_ℝ) ≤ (2*b+partPhi P A)*‖v‖^2 := by
  let f := fun m => ⟪v,A m⟫_ℝ
  let p := uniformPMF M
  have hμ : IsPMF p := uniformPMF_isPMF
  have hu : cellUniform (univ : Finset M) = p := by
    funext m
    simp [cellUniform,p,uniformPMF]
  have hs (D : Finset M) (hD : D ∈ P.parts) :
      cellAvg D (fun m => (f m)^2) ≤ 2*b*‖v‖^2 + ‖cellMean D A‖^2*‖v‖^2 := by
    let r := cellUniform D
    have hr : IsPMF r := cellUniform_isPMF D (P.nonempty_of_mem_parts hD)
    have hvar : variance r f ≤ 2*b*‖v‖^2 := by
      unfold variance
      rw [show expect r f = ⟪v,cellMean D A⟫_ℝ from cell_inner_mean D A v,expect_cellUniform]
      have h := hb D hD v
      unfold centeredProj at h
      simp only [inner_sub_right] at h
      exact h
    have hn := abs_real_inner_le_norm v (cellMean D A)
    have hn' := pow_le_pow_left₀ (abs_nonneg _) hn 2
    rw [sq_abs,mul_pow] at hn'
    rw [variance_eq hr,show expect r f = ⟪v,cellMean D A⟫_ℝ from cell_inner_mean D A v,
      expect_cellUniform] at hvar
    nlinarith only [hvar,hn']
  have h := partAvg_mono P hs
  rw [partAvg_cellAvg P univ_nonempty,← expect_cellUniform,hu,partAvg_add,partAvg_const P univ_nonempty] at h
  have hf : partAvg P (fun D => ‖cellMean D A‖^2*‖v‖^2) = partPhi P A*‖v‖^2 := by
    simp [partPhi,partAvg,sum_mul,mul_assoc]
  rw [hf] at h
  rw [variance_eq hμ]
  nlinarith only [h,sq_nonneg (expect p f)]

/-- Equation (table_var) can use the full retained codeword covariance with
the linear bound and the mean-energy budget from the same partition. -/
theorem codebook_projection_variance {X : Type*} [Fintype X] {n : ℕ}
    (P : Finpartition (univ : Finset M)) (w : M → Fin n → X) (p : Fin n → X → ℝ)
    {L : M → Fin 2 → ℝ} {KH KΦ : ℝ}
    (h : CodebookPartitionBounds n w p L KH KΦ P) (v : EuclideanSpace ℝ (Fin n × X)) :
    variance (uniformPMF M) (fun m => ⟪v,centeredIndicatorStack w p m⟫_ℝ) ≤
      (2*rectBeta n+KΦ*rectDelta n)*‖v‖^2 := by
  apply (partition_projection_variance P _ h.covariance_bound v).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [partPhi_as_message_expect]
  have hmean₂ := h.mean_le
  simp_rw [uniform_cell_conditional_mean] at hmean₂
  exact add_le_add le_rfl hmean₂

end
end DMMAC
