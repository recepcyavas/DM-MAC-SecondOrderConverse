import DMMACProof.InputPairCovariance
import DMMACProof.CovarianceColumnEnergy
import DMMACProof.CovarianceHandoff

/-! Uniform squared energy in any one row or column of time blocks. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section
variable {M X : Type*} [Fintype M] [Fintype X] {n : ℕ}

/-- The sum of the same-position indicator variances is at most one. -/
private theorem cellCov_diag_sum_le (J : Finset M) (hJ : J.Nonempty)
    (x : M → Fin n → X) (p : Fin n → X → ℝ) (t : Fin n) :
    (∑ a, cellCov J (centeredIndicatorStack x p) (t,a) (t,a)) ≤ 1 := by
  have hs (a : X) : cellInputPair J x t t (a,a) = cellSymbolPMF J x t a := by
    rw [← dist_cellUniform_symbol J x t]
    simp [cellInputPair,InfoTheory.dist]
  have hp := cellSymbolPMF_isPMF hJ x t
  simp only [cellCov_block _ hJ, pairResidual, Pi.sub_apply, prodDist, cellInputPair_first,
    cellInputPair_second, hs]
  exact (sum_le_sum fun a _ => sub_le_self _ (mul_self_nonneg _)).trans_eq hp.sum_eq_one

private theorem cellCov_uniform (J : Finset M) (hJ : J.Nonempty) {I : Type*} [Fintype I]
    (V : M → EuclideanSpace ℝ I) :
    finiteCovariance (cellUniform J) (fun m i => V m i) = cellCov J V := by
  ext i j
  rw [cellCov_eq_raw hJ]
  simp only [finiteCovariance,Matrix.of_apply,expect_cellUniform,cellMean_apply]

/-- The column bound (112), including its diagonal time block. -/
theorem cellCov_column_blocks (J : Finset M) (hJ : J.Nonempty) (x : M → Fin n → X)
    (p : Fin n → X → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hcap : CellCovBound β J (centeredIndicatorStack x p)) (t : Fin n) :
    let K := cellCov J (centeredIndicatorStack x p)
    (∑ s, quadFrobSq (timeBlock K s t)) ≤ 2*β := by
  intro K
  let U := centeredIndicatorStack x p
  have hμ := cellUniform_isPMF J hJ
  have hf := cellCov_uniform J hJ U
  have hv (v : EuclideanSpace ℝ (Fin n × X)) :
      variance (cellUniform J) (fun m => ⟪v,U m⟫_ℝ) ≤ (2*β)*‖v‖^2 := by
    rw [← quadEval_finiteCovariance hμ U v,hf,quadEval_cov J hJ U v]
    exact hcap v
  have hc (a : X) : (∑ j : Fin n × X, (K j (t,a))^2) ≤ (2*β)*K (t,a) (t,a) := by
    have h := covariance_column_energy hμ U (show 0 ≤ 2*β by positivity) hv (t,a)
    dsimp only at h
    rwa [hf] at h
  have he : (∑ s, quadFrobSq (timeBlock K s t)) = ∑ a : X, ∑ j : Fin n × X, (K j (t,a))^2 := by
    simp only [quadFrobSq,timeBlock,Matrix.of_apply,Fintype.sum_prod_type]
    calc
      _ = ∑ s : Fin n, ∑ b : X, ∑ a : X, (K (s,a) (t,b))^2 := by
        apply sum_congr rfl
        intro s _
        exact sum_comm
      _ = _ := sum_comm
  rw [he]
  calc
    _ ≤ ∑ a : X, (2*β)*K (t,a) (t,a) := sum_le_sum fun a _ => hc a
    _ = (2*β)*∑ a, K (t,a) (t,a) := (mul_sum ..).symm
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (cellCov_diag_sum_le J hJ x p t)

theorem cellCov_row_blocks (J : Finset M) (hJ : J.Nonempty) (x : M → Fin n → X)
    (p : Fin n → X → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (hcap : CellCovBound β J (centeredIndicatorStack x p)) (t : Fin n) :
    let K := cellCov J (centeredIndicatorStack x p)
    (∑ s, quadFrobSq (timeBlock K t s)) ≤ 2*β := by
  intro K
  have hsym (i j : Fin n × X) : K i j = K j i := by simp [K,cellCov,mul_comm]
  have he (s : Fin n) : quadFrobSq (timeBlock K t s) = quadFrobSq (timeBlock K s t) := by
    simp only [quadFrobSq,timeBlock,Matrix.of_apply,Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    rw [hsym]
  simp_rw [he]
  exact cellCov_column_blocks J hJ x p hβ hcap t

end
end DMMAC
