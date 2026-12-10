import DMMACProof.MACBilinearMatrix
import DMMACProof.CellBilinearExpectation
import DMMACProof.PartBInteractionVarianceAverage
import DMMACProof.WeightedMomentRates

/-! Finite data for the interaction approximation on a pair of cells. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped InnerProductSpace Matrix.Norms.L2Operator
open Classical
noncomputable section

universe u
variable {X₁ X₂ : Type u} [Fintype X₁] [Fintype X₂]

/-- One pair of centered finite inputs and its normalized bilinear statistic. -/
structure CellBilinearExperiment (X₁ X₂ : Type u) [Fintype X₁] [Fintype X₂]
    (n : ℕ) (cH v₀ : ℝ) where
  Left : Type
  Right : Type
  [leftFinite : Fintype Left]
  [rightFinite : Fintype Right]
  [leftNonempty : Nonempty Left]
  [rightNonempty : Nonempty Right]
  U : Left → EuclideanSpace ℝ (Fin n × X₁)
  Z : Right → EuclideanSpace ℝ (Fin n × X₂)
  H : Matrix (Fin n × X₁) (Fin n × X₂) ℝ
  matrixNorm : ‖H‖ ≤ cH
  leftBounds : BilinearVectorBounds (uniformPMF Left) U
    (2*n) ((logScale n)^5) ((n:ℝ)^(3/4:ℝ))
  rightBounds : BilinearVectorBounds (uniformPMF Right) Z
    (2*n) ((logScale n)^5) ((n:ℝ)^(3/4:ℝ))
  covariance : ∀ v, InfoTheory.variance (uniformPMF Right)
    (fun z => ⟪v,Z z⟫_ℝ) ≤ 2*(logScale n)^5*‖v‖^2
  momentBound : expect (prodDist (uniformPMF Left) (uniformPMF Right))
    (fun z => (⟪matrixImage H (Z z.2),U z.1⟫_ℝ/Real.sqrt n)^2) ≤ v₀

attribute [instance] CellBilinearExperiment.leftFinite CellBilinearExperiment.rightFinite
  CellBilinearExperiment.leftNonempty CellBilinearExperiment.rightNonempty

namespace CellBilinearExperiment

variable {n : ℕ} {cH v₀ : ℝ}

def statistic (E : CellBilinearExperiment X₁ X₂ n cH v₀) (z : E.Left × E.Right) : ℝ :=
  ⟪matrixImage E.H (E.Z z.2),E.U z.1⟫_ℝ/Real.sqrt n

def secondMoment (E : CellBilinearExperiment X₁ X₂ n cH v₀) : ℝ :=
  expect (prodDist (uniformPMF E.Left) (uniformPMF E.Right)) (fun z => (E.statistic z)^2)

def error (E : CellBilinearExperiment X₁ X₂ n cH v₀) : ℝ :=
  ‖expectComplex (prodDist (uniformPMF E.Left) (uniformPMF E.Right)) (fun z => cf (E.statistic z)) -
    gaussianCF E.secondMoment‖

theorem error_bounds (E : CellBilinearExperiment X₁ X₂ n cH v₀) : 0 ≤ E.error ∧ E.error ≤ 2 := by
  let μ := prodDist (uniformPMF E.Left) (uniformPMF E.Right)
  have hμ : IsPMF μ := uniformPMF_isPMF.prodDist uniformPMF_isPMF
  have hv : 0 ≤ E.secondMoment := expect_nonneg hμ.nonneg (fun _ => sq_nonneg _)
  have hφ : ‖expectComplex μ (fun z => cf (E.statistic z))‖ ≤ 1 :=
    (norm_expectComplex_le hμ _).trans_eq (by simp [norm_cf,expect_const hμ])
  exact ⟨norm_nonneg _, (norm_sub_le _ _).trans
    (by linarith only [hφ,gaussianCF_norm_le hv])⟩

private theorem zeroVectorBounds {D : Type*} [Fintype D] (n : ℕ) :
    BilinearVectorBounds (uniformPMF Unit) (fun _ => (0 : EuclideanSpace ℝ D))
    (2*n) ((logScale n)^5) ((n:ℝ)^(3/4:ℝ)) := by
  have hμ : IsPMF (uniformPMF Unit) := uniformPMF_isPMF
  have hT : 0 ≤ (n:ℝ)^(3/4:ℝ) := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    simp [expect_const hμ]
  · intro _
    simp
  · intro v
    simp [expect_const hμ]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (logScale_ge_one n)) _) (sq_nonneg _)
  · intro Q _
    simp only [InfoTheory.variance,expect_const hμ,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hT (quadFrobSq_nonneg _)

/-- The zero experiment fills empty selections and blocklength zero. -/
def zero (n : ℕ) {cH v₀ : ℝ} (hcH : 0 ≤ cH) (hv₀ : 0 ≤ v₀) :
    CellBilinearExperiment X₁ X₂ n cH v₀ where
  Left := Unit
  Right := Unit
  leftFinite := inferInstance
  rightFinite := inferInstance
  leftNonempty := inferInstance
  rightNonempty := inferInstance
  U := fun _ => 0
  Z := fun _ => 0
  H := 0
  matrixNorm := by simpa using hcH
  leftBounds := zeroVectorBounds n
  rightBounds := zeroVectorBounds n
  covariance := by
    intro v
    have hμ : IsPMF (uniformPMF Unit) := uniformPMF_isPMF
    simp only [inner_zero_right, InfoTheory.variance,expect_const hμ,sub_self,
      zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg
      (zero_le_one.trans (logScale_ge_one n)) _)) (sq_nonneg _)
  momentBound := by
    have hμ : IsPMF (prodDist (uniformPMF Unit) (uniformPMF Unit)) :=
      uniformPMF_isPMF.prodDist uniformPMF_isPMF
    simpa [inner_zero_right, expect_const hμ] using hv₀

theorem zero_error (n : ℕ) (hcH : 0 ≤ cH) (hv₀ : 0 ≤ v₀) :
    (zero (X₁ := X₁) (X₂ := X₂) n hcH hv₀).error = 0 := by
  let μ := prodDist (uniformPMF Unit) (uniformPMF Unit)
  have hμ : IsPMF μ := uniformPMF_isPMF.prodDist uniformPMF_isPMF
  have he : expectComplex μ (fun _ => 1) = 1 := by
    unfold expectComplex
    simp only [mul_one, ← Complex.ofReal_sum, hμ.sum_eq_one, Complex.ofReal_one]
  let E := zero (X₁ := X₁) (X₂ := X₂) n hcH hv₀
  have hz (z : Unit × Unit) : E.statistic z = 0 := by
    simp [E,statistic,zero]
  change ‖expectComplex μ (fun z => cf (E.statistic z)) -
    gaussianCF (expect μ (fun z => (E.statistic z)^2))‖ = 0
  simp [hz,cf,gaussianCF,expect_const hμ,he]

end CellBilinearExperiment

variable {Y : Type*} [Fintype Y] [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
  {n M₁ M₂ : ℕ} {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def cellBilinearMatrixBound (W : Channel X₁ X₂ Y) (u : Fin 2 → ℝ) : ℝ :=
  max 1 (Real.sqrt ((Fintype.card X₁:ℝ)*Fintype.card X₂*
    (densityLogBound W*(∑ k, |u k|))^2))

theorem cellBilinearMatrixBound_ge_one (W : Channel X₁ X₂ Y) (u : Fin 2 → ℝ) :
    1 ≤ cellBilinearMatrixBound W u := le_max_left _ _

def cellBilinearError (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (u : Fin 2 → ℝ) : ℝ :=
  ‖expectComplex (prodDist (cellUniform J) (cellUniform K))
    (fun m => cf (projectedCellInteraction W c J K u m)) -
    gaussianCF (interactionCellVariance W c J K u)‖

private theorem rectBeta_le_logScale (hn : 0 < n) : rectBeta n ≤ (logScale n)^5 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact pow_le_pow_left₀ (Real.log_nonneg hn') (le_max_right 1 (Real.log n)) 5

set_option maxHeartbeats 1100000 in
/-- The two conditional input laws and the matrix appearing in Lemma 10. -/
def cellBilinearExperiment (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hW : ∀ x y, 0 < W.transition x y) (hn : 0 < n)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ}
    {KH KΦ : ℝ}
    (h₁ : CodebookPartitionBounds n (fun i => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P)
    (h₂ : CodebookPartitionBounds n (fun j => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S)
    (l : P.parts × S.parts) (u : Fin 2 → ℝ) {v₀ : ℝ}
    (hv : interactionCellVariance W c l.1.val l.2.val u ≤ v₀) :
    CellBilinearExperiment X₁ X₂ n (cellBilinearMatrixBound W u) v₀ := by
  let J := l.1.val
  let K := l.2.val
  have hJ : J.Nonempty := P.nonempty_of_mem_parts l.1.property
  have hK : K.Nonempty := S.nonempty_of_mem_parts l.2.property
  let U := centeredCellWord J (fun i => c.enc₁ i.val)
  let Z := centeredCellWord K (fun j => c.enc₂ j.val)
  let H := projectedDensityMeanMatrix W c A B u
  have hU := centeredCellWord_bounds J hJ _ (rectInput₁ c A)
    (h₁.mgf_bound J l.1.property) (h₁.variance_bound J l.1.property)
    (h₁.covariance_bound J l.1.property)
  have hZ := centeredCellWord_bounds K hK _ (rectInput₂ c B)
    (h₂.mgf_bound K l.2.property) (h₂.variance_bound K l.2.property)
    (h₂.covariance_bound K l.2.property)
  have hβ := rectBeta_le_logScale hn
  refine
    { Left := ↥J
      Right := ↥K
      leftFinite := inferInstance
      rightFinite := inferInstance
      leftNonempty := hJ.coe_sort
      rightNonempty := hK.coe_sort
      U := U
      Z := Z
      H := H
      matrixNorm := ?_
      leftBounds := ?_
      rightBounds := ?_
      covariance := ?_
      momentBound := ?_ }
  · exact (projectedDensityMeanMatrix_bound W c hW hA hB u).trans (le_max_right _ _)
  · exact hU.1.mono le_rfl hβ le_rfl
  · exact hZ.1.mono le_rfl hβ le_rfl
  · intro v
    exact (hZ.2 v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hβ (by norm_num)) (sq_nonneg _))
  · change expect (prodDist (uniformPMF J) (uniformPMF K))
      (fun z => (⟪matrixImage H (Z z.2),U z.1⟫_ℝ/Real.sqrt n)^2) ≤ v₀
    let f (m : A × B) := (projectedCellInteraction W c J K u m)^2
    calc
      _ = expect (prodDist (uniformPMF J) (uniformPMF K)) (fun z => f (z.1.val,z.2.val)) := by
        apply congrArg (expect (prodDist (uniformPMF J) (uniformPMF K)))
        funext z
        exact congrArg (fun x : ℝ => x^2) (projectedCellInteraction_eq_matrix W c J K u z.1 z.2).symm
      _ ≤ v₀ := (expect_cell_subtypes J K f).trans_le hv

set_option maxHeartbeats 800000 in
theorem cellBilinearExperiment_error_eq (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hW : ∀ x y, 0 < W.transition x y) (hn : 0 < n)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ}
    {KH KΦ : ℝ}
    (h₁ : CodebookPartitionBounds n (fun i => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P)
    (h₂ : CodebookPartitionBounds n (fun j => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S)
    (l : P.parts × S.parts) (u : Fin 2 → ℝ) {v₀ : ℝ}
    (hv : interactionCellVariance W c l.1.val l.2.val u ≤ v₀) :
    (cellBilinearExperiment W c hW hn hA hB P S h₁ h₂ l u hv).error =
      cellBilinearError W c l.1.val l.2.val u := by
  let J := l.1.val
  let K := l.2.val
  let μ := prodDist (uniformPMF J) (uniformPMF K)
  let Jfun := projectedCellInteraction W c J K u
  let E := cellBilinearExperiment W c hW hn hA hB P S h₁ h₂ l u hv
  have hs (z : J × K) : E.statistic z = Jfun (z.1.val,z.2.val) :=
    (projectedCellInteraction_eq_matrix W c J K u z.1 z.2).symm
  have hv' : E.secondMoment = interactionCellVariance W c J K u := by
    change expect μ (fun z => (E.statistic z)^2) = _
    simp_rw [hs]
    exact expect_cell_subtypes J K (fun z => (Jfun z)^2)
  change ‖expectComplex μ (fun z => cf (E.statistic z)) - gaussianCF E.secondMoment‖ = _
  rw [hv']
  simp_rw [hs]
  rw [expectComplex_cell_subtypes J K (fun z => cf (Jfun z))]
  rfl

end
end DMMAC

