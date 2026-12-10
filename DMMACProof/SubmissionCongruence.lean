import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! Complex congruence orbits in the two-use argument of the sharp-alphabet note.
The pair terms below follow De Terán and Dopico, *The solution of the equation
XA + AXᵀ = 0 and its application to the theory of orbits*, Theorem 2, items 4–9.
Sizes are recorded minus one so that every block has positive size. -/
namespace DMMAC.Genericity.Congruence
open Finset Matrix
open scoped Classical
noncomputable section

inductive Block where
  | nilpotent (n : ℕ)
  | gamma (n : ℕ)
  | hyperbolic (n : ℕ) (z : ℂ)

namespace Block

def size : Block → ℕ
  | .nilpotent n | .gamma n => n+1
  | .hyperbolic n _ => 2*(n+1)

def nullity : Block → ℕ
  | .nilpotent _ => 1
  | _ => 0

def nonzeroRank : Block → ℕ
  | .nilpotent 0 => 0
  | _ => 1

def freeParameter : Block → ℕ
  | .hyperbolic _ z => if z = 1 ∨ z = -1 then 0 else 1
  | _ => 0

/-- The type-0/type-0 interaction, with the smaller block determining the first branch. -/
private def nilPair (p q : ℕ) := if min p q % 2 = 0 then min p q
  else if p = q then p+1 else max p q

/-- Dimension lost to an off-diagonal block pair in the stabilizer equation. -/
def interaction : Block → Block → ℕ
  | .nilpotent n, .nilpotent m => nilPair (n+1) (m+1)
  | .nilpotent n, .gamma m | .gamma m, .nilpotent n =>
    if (n+1)%2 = 1 then m+1 else 0
  | .nilpotent n, .hyperbolic m _ | .hyperbolic m _, .nilpotent n =>
    if (n+1)%2 = 1 then 2*(m+1) else 0
  | .gamma n, .gamma m => if n%2 = m%2 then min (n+1) (m+1) else 0
  | .gamma n, .hyperbolic m z | .hyperbolic m z, .gamma n =>
    if z = (-1:ℂ)^(n+2) then 2*min (n+1) (m+1) else 0
  | .hyperbolic n z, .hyperbolic m w =>
    if z = w ∧ (z = 1 ∨ z = -1) then 4*min (n+1) (m+1)
    else if (z ≠ w ∧ z*w = 1) ∨ (z = w ∧ z ≠ 1 ∧ z ≠ -1)
      then 2*min (n+1) (m+1) else 0

private theorem bound_min (n m : ℕ) : min (n+1) (m+1) ≤ (n+1)*(m+1) :=
  (min_le_left _ _).trans (by nlinarith)

/-- Each pair supplies the ordinary off-diagonal rank count. A moving Type II block
supplies a further direction whenever the other block has nonzero rank. -/
theorem interaction_bound (P Q : Block) :
    interaction P Q + freeParameter P * nonzeroRank Q + freeParameter Q * nonzeroRank P ≤
      size P * size Q + nullity P * nullity Q := by
  classical
  cases P with
  | nilpotent n =>
    cases Q with
    | nilpotent m =>
      simp [interaction,nilPair,freeParameter,size,nullity,min_def,max_def]
      split_ifs <;> nlinarith
    | gamma m =>
      simp [interaction,freeParameter,size,nullity]
      split_ifs <;> nlinarith
    | hyperbolic m z =>
      cases n <;> simp [interaction,freeParameter,nonzeroRank,size,nullity]
      split_ifs <;> nlinarith
  | gamma n =>
    cases Q with
    | nilpotent m =>
      simp [interaction,freeParameter,size,nullity]
      split_ifs <;> nlinarith
    | gamma m =>
      simp [interaction,freeParameter,size,nullity,min_def]
      split_ifs <;> nlinarith
    | hyperbolic m z =>
      simp [interaction,freeParameter,nonzeroRank,size,nullity,min_def]
      have hs : (-1:ℂ)^(n+2) = 1 ∨ (-1:ℂ)^(n+2) = -1 := neg_one_pow_eq_or ℂ _
      rcases hs with hs | hs <;> rw [hs] <;> split_ifs <;> first | omega | nlinarith | tauto
  | hyperbolic n z =>
    cases Q with
    | nilpotent m =>
      cases m <;> simp [interaction,freeParameter,nonzeroRank,size,nullity]
      split_ifs <;> nlinarith
    | gamma m =>
      simp [interaction,freeParameter,nonzeroRank,size,nullity,min_def]
      have hs : (-1:ℂ)^(m+2) = 1 ∨ (-1:ℂ)^(m+2) = -1 := neg_one_pow_eq_or ℂ _
      rcases hs with hs | hs <;> rw [hs] <;> split_ifs <;> first | omega | nlinarith | tauto
    | hyperbolic m w =>
      simp [interaction,freeParameter,nonzeroRank,size,nullity,min_def]
      split_ifs <;> first | nlinarith | grind

end Block

/-- Summation over the two canonical decompositions. The two counts of free
parameters are paid for using at least one nonzero block on the opposite side. -/
theorem sum_interactions {I J : Type*} [Fintype I] [Fintype J]
    (P : I → Block) (Q : J → Block) (hp : 0 < ∑ i, (P i).nonzeroRank)
    (hq : 0 < ∑ j, (Q j).nonzeroRank) :
    (∑ i, ∑ j, (P i).interaction (Q j)) + (∑ i, (P i).freeParameter) +
        (∑ j, (Q j).freeParameter) ≤
      (∑ i, (P i).size)*(∑ j, (Q j).size) + (∑ i, (P i).nullity)*(∑ j, (Q j).nullity) := by
  have hu := sum_le_sum (s := (univ : Finset I)) fun i _ =>
    sum_le_sum (s := (univ : Finset J)) fun j _ => (P i).interaction_bound (Q j)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at hu
  have h₁ := Nat.mul_le_mul_left (∑ i, (P i).freeParameter) hq
  have h₂ := Nat.mul_le_mul_right (∑ j, (Q j).freeParameter) hp
  simp only [Nat.mul_one, Nat.one_mul] at h₁ h₂
  nlinarith only [hu,h₁,h₂]

/-- The actual block in complex coordinates. Transposes are ordinary transposes throughout. -/
def Block.entry (P : Block) (i j : ℕ) : ℂ :=
  match P with
  | .nilpotent _ => if i+1 = j then 1 else 0
  | .gamma n => if i+j = n ∨ i+j = n+1 then (-1:ℂ)^(n-i) else 0
  | .hyperbolic n z =>
      let h := n+1
      if i < h then (if j = h+i then 1 else 0)
      else if h ≤ j then 0 else if i = h+j then z
      else if i+1 = h+j then 1 else 0

def Block.matrix (P : Block) : Matrix (Fin P.size) (Fin P.size) ℂ := fun i j => P.entry i.val j.val

def Block.allowed : Block → Prop
  | .hyperbolic n z => z ≠ 0 ∧ z ≠ (-1:ℂ)^(n+2)
  | _ => True

/-- A family from the canonical form under congruence. The last equality records the
rank of its direct sum: a nilpotent Jordan block loses one dimension and the other
two types are invertible. -/
structure CanonicalFamily {D : Type*} [Fintype D] {k : ℕ}
    (M : Matrix D D ℂ) (P : Fin k → Block) : Prop where
  allowed : ∀ i, (P i).allowed
  congruent : ∃ (e : D ≃ Σ i, Fin (P i).size) (S : Matrix D D ℂ),
    IsUnit S.det ∧ S * M * S.transpose = (blockDiagonal' fun i => (P i).matrix).submatrix e e
  rank_count : M.rank + (∑ i, (P i).nullity) = Fintype.card D

def tangent {D : Type*} [Fintype D] (M : Matrix D D ℂ) :
    Matrix D D ℂ →ₗ[ℂ] Matrix D D ℂ where
  toFun X := X*M + M*X.transpose
  map_add' X Y := by simp [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' c X := by simp [smul_add]

def orbitDimension {D : Type*} [Fintype D] (M : Matrix D D ℂ) :=
  Module.finrank ℂ (LinearMap.range (tangent M))

def stabilizerDimension {D : Type*} [Fintype D] (M : Matrix D D ℂ) :=
  Module.finrank ℂ (LinearMap.ker (tangent M))

private theorem dim_id {D : Type*} [Fintype D] (M : Matrix D D ℂ) :
    orbitDimension M + stabilizerDimension M = Fintype.card D * Fintype.card D := by
  simpa [orbitDimension,stabilizerDimension,Module.finrank_matrix] using
    (tangent M).finrank_range_add_finrank_ker

def paddedSum {A B : Type*} (M : Matrix A A ℂ) (N : Matrix B B ℂ) (z : ℕ) :
    Matrix ((A ⊕ B) ⊕ Fin z) ((A ⊕ B) ⊕ Fin z) ℂ :=
  fromBlocks (fromBlocks M 0 0 N) 0 0 0

end
end DMMAC.Genericity.Congruence

namespace DMMAC.Literature
open Finset DMMAC.Genericity.Congruence

/-- Horn and Sergeichuk, *Canonical forms for complex matrix congruence and
starcongruence*, Theorem 1(a), arXiv:0709.2473. The Jordan blocks at zero
each have nullity one; the Gamma and H blocks are nonsingular. -/
axiom hornCanonical {D : Type*} [Fintype D] (M : Matrix D D ℂ) :
    ∃ k : ℕ, ∃ P : Fin k → Block, CanonicalFamily M P

/-- De Terán and Dopico, LAA 434 (2011), Theorem 2, applied to the union of
two canonical block lists and z copies of the 1-by-1 zero block. Internal
terms of the two original lists are their stabilizer dimensions. All internal
terms for the zero matrix sum to z². The remaining pairs are precisely the
three kinds in the displayed sum. -/
axiom deTeranDopico {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) {k l : ℕ}
    (P : Fin k → Block) (Q : Fin l → Block) (hP : CanonicalFamily M P)
    (hQ : CanonicalFamily N Q) (z : ℕ) :
    stabilizerDimension (paddedSum M N z) = stabilizerDimension M + stabilizerDimension N +
      z*z + (∑ i, ∑ j, (P i).interaction (Q j)) +
      z*((∑ i, (P i).interaction (.nilpotent 0)) + (∑ j, (Q j).interaction (.nilpotent 0)))

end DMMAC.Literature

namespace DMMAC.Genericity.Congruence
open Finset Matrix
noncomputable section

private theorem padInteraction (P : Block) :
    P.interaction (.nilpotent 0) ≤ P.size + P.nullity := by
  cases P with
  | nilpotent n => cases n <;> simp [Block.interaction,Block.nilPair,Block.size,Block.nullity]
  | gamma n => simp [Block.interaction,Block.size,Block.nullity]
  | hyperbolic n z => simp [Block.interaction,Block.size,Block.nullity]

theorem CanonicalFamily.width {D : Type*} [Fintype D] {M : Matrix D D ℂ}
    {k : ℕ} {P : Fin k → Block} (hP : CanonicalFamily M P) :
    ∑ i, (P i).size = Fintype.card D := by
  obtain ⟨e,_,_,_⟩ := hP.congruent
  simpa [Fintype.card_sigma] using (Fintype.card_congr e).symm

private theorem has_nonzero_block {D : Type*} [Fintype D] {M : Matrix D D ℂ}
    {k : ℕ} {P : Fin k → Block} (hP : CanonicalFamily M P) (hr : 0 < M.rank) :
    0 < ∑ i, (P i).nonzeroRank := by
  by_contra! hs
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (P i).nonzeroRank)).mp
    (Nat.eq_zero_of_le_zero hs)
  have he (i : Fin k) : (P i).size = (P i).nullity := by
    have hz := hzero i (mem_univ i)
    cases hb : P i with
    | nilpotent n => cases n <;> simp_all [Block.nonzeroRank,Block.size,Block.nullity]
    | gamma n => simp [hb,Block.nonzeroRank] at hz
    | hyperbolic n z => simp [hb,Block.nonzeroRank] at hz
  have hw := hP.width
  simp_rw [he] at hw
  have := hP.rank_count
  omega

/-- Lower bound for the orbit dimension in the sharp-threshold note, with
no symmetry imposed on either temporal covariance matrix. Both the number
of moving canonical blocks and the zero padding are included. -/
theorem padded_orbit_bound {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) {k l : ℕ}
    (P : Fin k → Block) (Q : Fin l → Block) (hP : CanonicalFamily M P)
    (hQ : CanonicalFamily N Q) (hM : 0 < M.rank) (hN : 0 < N.rank) (z : ℕ) :
    orbitDimension M + orbitDimension N + (∑ i, (P i).freeParameter) +
        (∑ j, (Q j).freeParameter) + Fintype.card A * N.rank + Fintype.card B * M.rank +
        z*(M.rank + N.rank) ≤ orbitDimension (paddedSum M N z) + M.rank*N.rank := by
  have hc := sum_interactions P Q (has_nonzero_block hP hM) (has_nonzero_block hQ hN)
  rw [hP.width,hQ.width] at hc
  have hpad (t : ℕ) (R : Fin t → Block) :
      (∑ i, (R i).interaction (.nilpotent 0)) ≤ (∑ i, (R i).size) + ∑ i, (R i).nullity := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => padInteraction _
  have hp := add_le_add (hpad k P) (hpad l Q)
  rw [hP.width,hQ.width] at hp
  have h₁ := dim_id M
  have h₂ := dim_id N
  have h₃ := dim_id (paddedSum M N z)
  simp only [Fintype.card_sum,Fintype.card_fin] at h₃
  rw [Literature.deTeranDopico M N P Q hP hQ z] at h₃
  rw [← hP.rank_count, ← hQ.rank_count] at *
  nlinarith only [h₁,h₂,h₃,hc,Nat.mul_le_mul_left z hp]

end
end DMMAC.Genericity.Congruence

