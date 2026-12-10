import DMMACProof.SubmissionCongruence
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Discrete canonical block patterns and their continuous parameters. -/
namespace DMMAC.Genericity.Congruence
open Matrix Set Finset
open scoped Matrix.Norms.Elementwise Classical
noncomputable section

inductive Tag where
  | nilpotent (n : ℕ)
  | gamma (n : ℕ)
  | pos (n : ℕ)
  | neg (n : ℕ)
  | moving (n : ℕ)
  deriving DecidableEq, Countable

def Block.tag : Block → Tag
  | .nilpotent n => .nilpotent n
  | .gamma n => .gamma n
  | .hyperbolic n z => if z = 1 then .pos n else if z = -1 then .neg n else .moving n

def Tag.free : Tag → Bool
  | .moving _ => true
  | _ => false

def Tag.block : Tag → ℂ → Block
  | .nilpotent n, _ => .nilpotent n
  | .gamma n, _ => .gamma n
  | .pos n, _ => .hyperbolic n 1
  | .neg n, _ => .hyperbolic n (-1)
  | .moving n, z => .hyperbolic n z

def Tag.size (t : Tag) := (t.block 2).size

variable {k : ℕ}

abbrev Slots (p : Fin k → Tag) := {i : Fin k // (p i).free = true}
abbrev Index (p : Fin k → Tag) := Σ i : Fin k, Fin (p i).size

def value (p : Fin k → Tag) (v : Slots p → ℂ) (i : Fin k) : ℂ :=
  if h : (p i).free = true then v ⟨i,h⟩ else 2

def blocks (p : Fin k → Tag) (v : Slots p → ℂ) (i : Fin k) := (p i).block (value p v i)

/-- Excluding 0 and both signs of 1 on moving slots keeps their discrete type fixed. -/
def validSlots (p : Fin k → Tag) (v : Slots p → ℂ) : Prop :=
  (∀ i, (blocks p v i).allowed) ∧ ∀ i, v i ≠ 1 ∧ v i ≠ -1

theorem blocks_size (p : Fin k → Tag) (v : Slots p → ℂ) (i : Fin k) :
    (blocks p v i).size = (p i).size := by cases ht : p i <;> simp [blocks,ht,Tag.size,Tag.block,Block.size]

def indexEquiv (p : Fin k → Tag) (v : Slots p → ℂ) :
    Index p ≃ Σ i, Fin (blocks p v i).size :=
  Equiv.sigmaCongrRight fun i => finCongr (blocks_size p v i).symm

def baseMatrix {A : Type*} (p : Fin k → Tag) (e : A ≃ Index p) (v : Slots p → ℂ) : Matrix A A ℂ :=
  fun i j => if (e i).1 = (e j).1 then (blocks p v (e i).1).entry (e i).2.val (e j).2.val else 0

private theorem val_cast_fin {n m : ℕ} (h : Fin n = Fin m) (x : Fin n) :
    (cast h x).val = x.val := by
  have he : n = m := by simpa using Fintype.card_congr (Equiv.cast h)
  subst m
  rfl

theorem baseMatrix_eq {A : Type*} (p : Fin k → Tag) (e : A ≃ Index p) (v : Slots p → ℂ) :
    baseMatrix p e v = (blockDiagonal' (fun i => (blocks p v i).matrix)).submatrix
      (e.trans (indexEquiv p v)) (e.trans (indexEquiv p v)) := by
  ext i j
  rcases h : e i with ⟨a,u⟩
  rcases h' : e j with ⟨b,w⟩
  by_cases hab : a = b
  · subst b
    simp [baseMatrix,Matrix.submatrix,Equiv.trans_apply,h,h',indexEquiv,
      Equiv.sigmaCongrRight,Matrix.blockDiagonal',Block.matrix,val_cast_fin]
  · simp [baseMatrix,Matrix.submatrix,Equiv.trans_apply,h,h',indexEquiv,
      Equiv.sigmaCongrRight,Matrix.blockDiagonal',hab]

private theorem blockEntry_analytic (p : Fin k → Tag) (a : Fin k) (i j : ℕ)
    (v : Slots p → ℂ) : AnalyticAt ℂ (fun w => (blocks p w a).entry i j) v := by
  have hv : AnalyticAt ℂ (fun w => value p w a) v := by
    unfold value
    split
    · exact (ContinuousLinearMap.proj (R := ℂ) _).analyticAt v
    · exact analyticAt_const
  unfold blocks
  cases h : p a <;> simp only [Tag.block,Block.entry] <;>
    split_ifs <;> first | exact analyticAt_const | exact hv

theorem baseMatrix_analytic {A : Type*} (p : Fin k → Tag) (e : A ≃ Index p)
    (i j : A) (v : Slots p → ℂ) : AnalyticAt ℂ (fun w => baseMatrix p e w i j) v := by
  by_cases hij : (e i).1 = (e j).1
  · simp only [baseMatrix,hij,↓reduceIte]
    apply blockEntry_analytic
  · simp only [baseMatrix,if_neg hij]
    exact analyticAt_const

def originalValues (P : Fin k → Block) (i : Slots (fun j => (P j).tag)) : ℂ :=
  match P i.val with | .hyperbolic _ z => z | _ => 2

theorem original_blocks (P : Fin k → Block) :
    blocks (fun i => (P i).tag) (originalValues P) = P := by
  funext i
  cases h : P i with
  | nilpotent n => simp [blocks,h,Block.tag,Tag.block]
  | gamma n => simp [blocks,h,Block.tag,Tag.block]
  | hyperbolic n z =>
    by_cases hp : z = 1
    · simp [blocks,h,Block.tag,hp,Tag.block]
    by_cases hn : z = -1
    · have hneg : (-1 : ℂ) ≠ 1 := by norm_num
      simp [blocks,h,Block.tag,hn,Tag.block,hneg]
    · simp [blocks,value,Block.tag,h,hp,hn,Tag.free,Tag.block,originalValues]

theorem valid_original {A : Type*} [Fintype A] {M : Matrix A A ℂ}
    (P : Fin k → Block) (hP : CanonicalFamily M P) :
    validSlots (fun i => (P i).tag) (originalValues P) := by
  refine ⟨fun i => by rw [original_blocks]; exact hP.allowed i,?_⟩
  rintro ⟨i,hi⟩
  cases h : P i with
  | nilpotent n => simp [h,Block.tag,Tag.free] at hi
  | gamma n => simp [h,Block.tag,Tag.free] at hi
  | hyperbolic n z =>
    change (P i).tag.free = true at hi
    simp [h,Block.tag,Tag.free] at hi
    split_ifs at hi <;> simp_all [originalValues]

theorem freeSlots_count (p : Fin k → Tag) (v : Slots p → ℂ) (hv : validSlots p v) :
    ∑ i, (blocks p v i).freeParameter = Fintype.card (Slots p) := by
  classical
  change _ = Fintype.card {i : Fin k // (p i).free = true}
  rw [Fintype.card_subtype]
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  cases h : p i with
  | nilpotent n => simp [blocks,h,Tag.block,Tag.free,Block.freeParameter]
  | gamma n => simp [blocks,h,Tag.block,Tag.free,Block.freeParameter]
  | pos n => simp [blocks,h,Tag.block,Tag.free,Block.freeParameter]
  | neg n => simp [blocks,h,Tag.block,Tag.free,Block.freeParameter]
  | moving n =>
    have hi : (p i).free = true := by simp [h,Tag.free]
    obtain ⟨h₁,h₂⟩ := hv.2 ⟨i,hi⟩
    simp [blocks,value,h,Tag.block,Tag.free,Block.freeParameter]
    exact ⟨h₁,h₂⟩

theorem validSlots_open (p : Fin k → Tag) : IsOpen {v | validSlots p v} := by
  classical
  have hval (i : Fin k) : Continuous (fun v => value p v i) := by
    unfold value
    split <;> first | exact continuous_apply _ | exact continuous_const
  have htag (t : Tag) : IsOpen {z : ℂ | (t.block z).allowed} := by
    cases t <;> simp only [Tag.block,Block.allowed]
    all_goals first | exact isOpen_const | exact
      (isOpen_ne_fun continuous_id continuous_const).inter (isOpen_ne_fun continuous_id continuous_const)
  change IsOpen ({v | ∀ i, (blocks p v i).allowed} ∩ {v | ∀ i, v i ≠ 1 ∧ v i ≠ -1})
  apply IsOpen.inter
  · simp only [Set.setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact (htag (p i)).preimage (hval i)
  · simp only [Set.setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_ne_fun (continuous_apply i) continuous_const).inter
      (isOpen_ne_fun (continuous_apply i) continuous_const)

theorem blocks_nullity (p : Fin k → Tag) (v : Slots p → ℂ) (i : Fin k) :
    (blocks p v i).nullity = ((p i).block 2).nullity := by
  cases h : p i <;> simp [blocks,h,Tag.block,Block.nullity]

structure Pattern (A : Type*) [Fintype A] where
  count : ℕ
  tags : Fin count → Tag
  index : A ≃ Index tags
  rank : ℕ
  deriving Countable

def Pattern.realizes {A : Type*} [Fintype A] (p : Pattern A) : Prop :=
  2 ≤ p.rank ∧ p.rank + (∑ i, ((p.tags i).block 2).nullity) = Fintype.card A

private theorem cancel_congruence {A : Type*} [Fintype A] [DecidableEq A]
    (G M : Matrix A A ℂ) (hG : IsUnit G.det) :
    G⁻¹ * (G*M*Gᵀ) * G⁻¹ᵀ = M := by
  have h := Matrix.nonsing_inv_mul G hG
  have ht : Gᵀ * G⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul,h,Matrix.transpose_one]
  calc
    _ = (G⁻¹*G)*M*(Gᵀ*G⁻¹ᵀ) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [h,ht,Matrix.one_mul,Matrix.mul_one]

theorem canonical_at_parameters {A : Type*} [Fintype A] [dA : DecidableEq A]
    (p : Pattern A) (hpat : p.realizes) (v : Slots p.tags → ℂ) (hv : validSlots p.tags v)
    (G : Matrix A A ℂ) (hG : IsUnit G.det)
    (hr : (G*baseMatrix p.tags p.index v*Gᵀ).rank = p.rank) :
    CanonicalFamily (G*baseMatrix p.tags p.index v*Gᵀ) (blocks p.tags v) := by
  have hinst : dA = Classical.decEq A := Subsingleton.elim _ _
  subst dA
  refine ⟨hv.1,⟨p.index.trans (indexEquiv p.tags v), G⁻¹,?_,?_⟩,?_⟩
  · exact G.isUnit_nonsing_inv_det hG
  · rw [cancel_congruence G _ hG,baseMatrix_eq]
  · simpa only [blocks_nullity,hr] using hpat.2

theorem exists_parameters {A : Type*} [Fintype A] [dA : DecidableEq A] (M : Matrix A A ℂ)
    (hr : 2 ≤ M.rank) :
    ∃ p : Pattern A, p.realizes ∧ ∃ v : Slots p.tags → ℂ, validSlots p.tags v ∧
      ∃ G : Matrix A A ℂ, IsUnit G.det ∧ M = G*baseMatrix p.tags p.index v*Gᵀ ∧ M.rank = p.rank := by
  have hinst : dA = Classical.decEq A := Subsingleton.elim _ _
  subst dA
  obtain ⟨k,P,hP⟩ := Literature.hornCanonical M
  let t (i : Fin k) := (P i).tag
  let v := originalValues P
  have he : blocks t v = P := original_blocks P
  have hP' : CanonicalFamily M (blocks t v) := he ▸ hP
  obtain ⟨e,G,hG,hform⟩ := hP'.congruent
  let e₀ := e.trans (indexEquiv t v).symm
  let pat : Pattern A := ⟨k,t,e₀,M.rank⟩
  have hmat : baseMatrix t e₀ v = G * M * Gᵀ := by
    have hback : e₀.trans (indexEquiv t v) = e :=
      Equiv.ext fun a => (indexEquiv t v).apply_symm_apply (e a)
    rw [baseMatrix_eq,hback]
    exact hform.symm
  refine ⟨pat,⟨hr,?_⟩,v,valid_original P hP,G⁻¹,?_,?_,rfl⟩
  · simpa only [blocks_nullity] using hP'.rank_count
  · exact G.isUnit_nonsing_inv_det hG
  · change M = G⁻¹ * baseMatrix t e₀ v * G⁻¹ᵀ
    rw [hmat,cancel_congruence G M hG]

end
end DMMAC.Genericity.Congruence

