import DMMACProof.QuadraticMoments

/-! The covariance potential of a whole group of refinements. -/
namespace DMMAC
open Finset QCalc
open scoped BigOperators InnerProductSpace
noncomputable section
variable {Ω d : Type*} [Fintype d]

theorem quadPair_comm (Q K : Matrix d d ℝ) : quadPair Q K = quadPair K Q :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem quadEval_outer (v z : EuclideanSpace ℝ d) : quadEval (quadOuter v) z = ⟪v,z⟫_ℝ ^2 := by
  simp only [quadEval,quadPair,quadOuter,Matrix.of_apply,Fintype.sum_prod_type,PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  rw [pow_two, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- Directional covariance estimates and the squared coordinate projection
moments are the same quantity. -/
theorem quadEval_cov (C : Finset Ω) (hC : C.Nonempty) (A : Ω → EuclideanSpace ℝ d)
    (v : EuclideanSpace ℝ d) :
    quadEval (cellCov C A) v = cellAvg C (fun x => ⟪v,A x-cellMean C A⟫_ℝ^2) := by
  simp_rw [← quadEval_outer]
  rw [cellAvg_quad_center hC]
  exact quadPair_comm _ _

/-- Centering identity, also for the probability measure on the children of a cell. -/
private theorem norm_center {ι : Type*} (L : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hconst : ∀ c : ℝ, L (fun _ => c) = c) (f : ι → EuclideanSpace ℝ d) (m : EuclideanSpace ℝ d)
    (hm : ∀ i, L (fun x => f x i) = m i) :
    L (fun x => ‖f x-m‖^2) = L (fun x => ‖f x‖^2) - ‖m‖^2 := by
  rw [lin_norm_sq,lin_norm_sq,EuclideanSpace.real_norm_sq_eq, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h := lin_centered_mul L hconst (fun x => f x i) (fun x => f x i) (m i) (m i)
  simp only [hm,←sq] at h
  change L (fun x => (f x i - m i)^2) = _
  linarith only [h]

theorem cellAvg_norm_center {C : Finset Ω} (hC : C.Nonempty) (A : Ω → EuclideanSpace ℝ d) :
    cellAvg C (fun x => ‖A x-cellMean C A‖^2) = cellAvg C (fun x => ‖A x‖^2) - ‖cellMean C A‖^2 :=
  norm_center (avgL C) (avg_const hC) A (cellMean C A) (fun i => (cellMean_apply C A i).symm)

theorem cellPsi_nonneg {C : Finset Ω} (β : ℝ) (hβ : 0 ≤ β) (A : Ω → EuclideanSpace ℝ d) :
    0 ≤ cellPsi β C A := add_nonneg (quadFrobSq_nonneg _) (by positivity)

theorem cellPsi_cap {C : Finset Ω} (hC : C.Nonempty) (A : Ω → EuclideanSpace ℝ d)
    {β : ℝ} (hβ : 0 ≤ β)
    (hcap : ∀ v : EuclideanSpace ℝ d,
      cellAvg C (fun m => ⟪v,A m-cellMean C A⟫_ℝ^2) ≤ 2*β*‖v‖^2) :
    cellPsi β C A ≤ 4*β*cellAvg C (fun x => ‖A x‖^2) := by
  let K := cellCov C A
  have hineq : cellAvg C (fun x => quadEval K (A x-cellMean C A)) ≤
      cellAvg C (fun x => 2*β*‖A x-cellMean C A‖^2) := by
    apply avg_mono
    intro x _
    exact (quadEval_cov C hC A _).trans_le (hcap _)
  rw [cellAvg_quad_center hC, quadPair_self, show cellAvg C (fun x => 2*β*‖A x-cellMean C A‖^2) =
    2*β*cellAvg C (fun x => ‖A x-cellMean C A‖^2) from lin_mul (avgL C) _ _] at hineq
  have hpos : 0 ≤ cellAvg C (fun x => ‖A x-cellMean C A‖^2) := by
    unfold cellAvg
    positivity
  have hn := cellAvg_norm_center hC A
  unfold cellPsi
  change quadFrobSq K + _ ≤ _
  nlinarith only [hineq,hn,mul_nonneg hβ hpos,congrArg (fun t => β*t) hn]

variable [DecidableEq Ω]

theorem partAvg_congrOn {C : Finset Ω} (P : Finpartition C) {f g : Finset Ω → ℝ}
    (h : ∀ D ∈ P.parts, f D = g D) : partAvg P f = partAvg P g :=
  sum_congr rfl fun D hD => congrArg (cellWeight C D * ·) (h D hD)

theorem partPhi_center {C : Finset Ω} (hC : C.Nonempty) (P : Finpartition C)
    (A : Ω → EuclideanSpace ℝ d) :
    partAvg P (fun D => ‖cellMean D A-cellMean C A‖^2) = partPhi P A - ‖cellMean C A‖^2 := by
  apply norm_center (mixL P) (partAvg_const P hC)
  intro i
  simp only [cellMean_apply]
  exact partAvg_cellAvg P hC _

/-- A quadratic test's mean decomposes into the child covariance and the
quadratic form of the child mean measured relative to the parent. -/
theorem partAvg_quad_decomp {C : Finset Ω} (hC : C.Nonempty) (P : Finpartition C)
    (A : Ω → EuclideanSpace ℝ d) (Q : Matrix d d ℝ) :
    partAvg P (fun D => quadPair Q (cellCov D A)) +
    partAvg P (fun D => quadEval Q (cellMean D A-cellMean C A)) = quadPair Q (cellCov C A) := by
  rw [← partAvg_add, ← cellAvg_quad_center hC, ← partAvg_cellAvg P hC]
  exact partAvg_congrOn P fun D hD => (cellAvg_quad_shift (P.nonempty_of_mem_parts hD) A _ Q).symm

/-- Squared covariance differences about the *parent* are bounded by the
potential increment. This includes the squared mean correction that would
arise if the covariance differences were centered on their own average. -/
theorem quad_potential_increment {C : Finset Ω} (hC : C.Nonempty) (P : Finpartition C)
    (A : Ω → EuclideanSpace ℝ d) {β : ℝ}
    (hcap : ∀ v : EuclideanSpace ℝ d,
      cellAvg C (fun m => ⟪v,A m-cellMean C A⟫_ℝ^2) ≤ 2*β*‖v‖^2) :
    partAvg P (fun D => quadFrobSq (cellCov D A - cellCov C A)) ≤
      partAvg P (fun D => cellPsi β D A) - cellPsi β C A := by
  let K := cellCov C A
  let g := fun D => ‖cellMean D A - cellMean C A‖^2
  have h1 := partAvg_quad_decomp hC P A K
  rw [show quadPair K (cellCov C A) = quadFrobSq K from quadPair_self K] at h1
  have h2 : partAvg P (fun D => quadEval K (cellMean D A-cellMean C A)) ≤
      2*β*partAvg P g := by
    change _ ≤ 2*β*mixL P g
    rw [← (lin_mul (mixL P) (2*β) g)]
    exact partAvg_mono P fun D _ => (quadEval_cov C hC A _).trans_le (hcap _)
  have h3 : partAvg P g = partPhi P A - ‖cellMean C A‖^2 := partPhi_center hC P A
  have h4 : partAvg P (fun D => quadFrobSq (cellCov D A-K)) =
      partAvg P (fun D => quadFrobSq (cellCov D A)) -
        2*partAvg P (fun D => quadPair K (cellCov D A)) + quadFrobSq K := by
    change mixL P _ = _
    simp_rw [quadFrobSq_sub]
    rw [lin_add,lin_sub,lin_mul]
    change _ - _ + partAvg P _ = _
    rw [partAvg_const P hC]
    rfl
  have h5 : partAvg P (fun D => cellPsi β D A) =
      partAvg P (fun D => quadFrobSq (cellCov D A)) + 4*β*partPhi P A := by
    unfold cellPsi
    rw [partAvg_add]
    exact congrArg (_ + ·) (lin_mul (mixL P) _ _)
  change partAvg P (fun D => quadFrobSq (cellCov D A-K)) ≤ _
  rw [h4,h5]
  change _ ≤ _ - (quadFrobSq K + 4*β*‖cellMean C A‖^2)
  rw [h3] at h2
  nlinarith only [h1,h2]

end
end DMMAC
