import DMMACProof.PartitionCells
import DMMACProof.QuadraticAlgebra

/-! First and second moment identities for finite refinements. -/
namespace DMMAC
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {Ω d : Type*} [Fintype d]

namespace QCalc

def avgL (C : Finset Ω) : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun := cellAvg C
  map_add' f g := by simp [cellAvg,sum_add_distrib,add_div]
  map_smul' c f := by simp [cellAvg,← mul_sum,mul_div_assoc]

def mixL [DecidableEq Ω] {C : Finset Ω} (P : Finpartition C) : (Finset Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun := partAvg P
  map_add' f g := partAvg_add P f g
  map_smul' c f := by
    unfold partAvg
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem avg_const {C : Finset Ω} (hC : C.Nonempty) (c : ℝ) : cellAvg C (fun _ => c) = c := by
  simp [cellAvg, nsmul_eq_mul, mul_div_cancel_left₀, Nat.cast_ne_zero.mpr hC.card_pos.ne']

theorem avg_mono {C : Finset Ω} {f g : Ω → ℝ} (h : ∀ i ∈ C, f i ≤ g i) :
    cellAvg C f ≤ cellAvg C g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

theorem avg_congr {C : Finset Ω} {f g : Ω → ℝ} (h : ∀ i ∈ C, f i = g i) :
    cellAvg C f = cellAvg C g := congrArg (· / (C.card:ℝ)) (sum_congr rfl h)

theorem avg_indicator {C T : Finset Ω} [DecidableEq Ω] (ht : T ⊆ C) :
    cellAvg C (fun i => if i ∈ T then 1 else 0) = cellWeight C T := by
  unfold cellAvg cellWeight
  rw [← sum_filter]
  simp [filter_mem_eq_inter, inter_eq_right.mpr ht]

theorem lin_sum {α I : Type*} [Fintype I] (E : (α → ℝ) →ₗ[ℝ] ℝ) (f : I → α → ℝ) :
    E (fun x => ∑ i, f i x) = ∑ i, E (f i) := by
  rw [← map_sum]
  congr 1
  funext x
  simp

theorem lin_mul {α : Type*} (E : (α → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (f : α → ℝ) :
    E (fun x => c * f x) = c * E f := E.map_smul c f

theorem lin_add {α : Type*} (E : (α → ℝ) →ₗ[ℝ] ℝ) (f g : α → ℝ) :
    E (fun x => f x + g x) = E f + E g := E.map_add f g

theorem lin_sub {α : Type*} (E : (α → ℝ) →ₗ[ℝ] ℝ) (f g : α → ℝ) :
    E (fun x => f x - g x) = E f - E g := E.map_sub f g

theorem lin_centered_mul {α : Type*} (E : (α → ℝ) →ₗ[ℝ] ℝ)
    (hE : ∀ c : ℝ, E (fun _ => c) = c) (f g : α → ℝ) (a b : ℝ) :
    E (fun x => (f x-a)*(g x-b)) = E (fun x => f x*g x) - b*E f - a*E g + a*b := by
  have e : (fun x => (f x-a)*(g x-b)) =
      (fun x => ((f x*g x-b*f x)-a*g x)+a*b) := funext fun x => by ring
  rw [e,lin_add,lin_sub,lin_sub,lin_mul,lin_mul,hE]

theorem lin_pair {α : Type*} (E : (α → ℝ) →ₗ[ℝ] ℝ) (K : α → Matrix d d ℝ) (Q : Matrix d d ℝ) :
    E (fun x => quadPair Q (K x)) = quadPair Q (Matrix.of fun i j => E (fun x => K x i j)) := by
  simp only [quadPair,Matrix.of_apply]
  rw [lin_sum]
  exact sum_congr rfl fun _ _ => lin_mul ..

theorem lin_norm_sq {α : Type*} (E : (α → ℝ) →ₗ[ℝ] ℝ) (f : α → EuclideanSpace ℝ d) :
    E (fun x => ‖f x‖^2) = ∑ i, E (fun x => (f x i)^2) := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact lin_sum E _

end QCalc
open QCalc

/-- The covariance of A under the uniform distribution on the indicated cell. -/
def cellCov (C : Finset Ω) (A : Ω → EuclideanSpace ℝ d) : Matrix d d ℝ :=
  Matrix.of fun i j => cellAvg C (fun x => (A x i - cellMean C A i)*(A x j - cellMean C A j))

def cellPsi (β : ℝ) (C : Finset Ω) (A : Ω → EuclideanSpace ℝ d) : ℝ :=
  quadFrobSq (cellCov C A) + 4*β*‖cellMean C A‖^2

/-- The variance control on all centered quadratic forms. -/
def quadStable (T : ℝ) (C : Finset Ω) (A : Ω → EuclideanSpace ℝ d) : Prop :=
  ∀ Q : Matrix d d ℝ, Q.IsSymm →
    cellAvg C (fun x => (quadEval Q (A x - cellMean C A) -
      cellAvg C (fun y => quadEval Q (A y - cellMean C A)))^2) ≤ T * quadFrobSq Q

theorem cellCov_eq_raw {C : Finset Ω} (hC : C.Nonempty) (A : Ω → EuclideanSpace ℝ d) (i j : d) :
    cellCov C A i j = cellAvg C (fun x => A x i * A x j) - cellMean C A i*cellMean C A j := by
  have h := lin_centered_mul (avgL C) (avg_const hC) (fun x => A x i) (fun x => A x j)
    (cellMean C A i) (cellMean C A j)
  change cellAvg C _ = cellAvg C _ - _ * cellAvg C _ - _ * cellAvg C _ + _ at h
  change cellAvg C _ = _
  rw [← cellMean_apply, ← cellMean_apply] at h
  linarith only [h]

/-- Recenter around an arbitrary vector while averaging within one cell. -/
theorem cellAvg_quad_shift {C : Finset Ω} (hC : C.Nonempty) (A : Ω → EuclideanSpace ℝ d)
    (m : EuclideanSpace ℝ d) (Q : Matrix d d ℝ) :
    cellAvg C (fun x => quadEval Q (A x - m)) = quadPair Q (cellCov C A) +
      quadEval Q (cellMean C A - m) := by
  unfold quadEval
  change avgL C _ = _
  rw [lin_pair, ← quadPair_add_right]
  congr 1
  ext i j
  change cellAvg C (fun x => (A x i-m i)*(A x j-m j)) =
    cellCov C A i j + (cellMean C A i-m i)*(cellMean C A j-m j)
  rw [cellCov_eq_raw hC]
  have h := lin_centered_mul (avgL C) (avg_const hC) (fun x => A x i) (fun x => A x j) (m i) (m j)
  change cellAvg C _ = cellAvg C _ - _ * cellAvg C _ - _ * cellAvg C _ + _ at h
  simp only [cellMean_apply] at *
  linarith only [h]

theorem cellAvg_quad_center {C : Finset Ω} (hC : C.Nonempty) (A : Ω → EuclideanSpace ℝ d)
    (Q : Matrix d d ℝ) :
    cellAvg C (fun x => quadEval Q (A x-cellMean C A)) = quadPair Q (cellCov C A) := by
  rw [cellAvg_quad_shift hC, sub_self]
  simp [quadEval,quadPair,quadOuter]

end
end DMMAC
