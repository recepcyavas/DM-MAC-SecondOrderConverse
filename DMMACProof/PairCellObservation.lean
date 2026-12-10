import DMMACProof.CellPair
import DMMACProof.DensityTransfer

/-! The conditional observation law within one pair of retained cells.
Conditioning here precedes correct decoding. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

private theorem dist_tag_id {Ω U : Type*} [Fintype Ω] [Fintype U]
    (μ : Ω → ℝ) (tag : Ω → U) (u : U) (x : Ω) :
    InfoTheory.dist μ (pair tag id) (u,x) = if tag x = u then μ x else 0 := by
  classical
  unfold InfoTheory.dist
  calc
    _ = ∑ a : Ω, if a = x then (if tag x = u then μ x else 0) else 0 := by
      apply sum_congr rfl
      intro a _
      by_cases hx : a = x
      · subst a; simp [pair]
      · simp [pair,hx]
    _ = _ := by simp

/-- The channel law given a message is preserved by a label of that message. -/
theorem condJoint_by_messageTag {M Y U : Type*} [Fintype M] [Fintype Y] [Fintype U]
    (p : M → ℝ) (K : M → Y → ℝ) (hK : IsChannel K)
    (tag : M → U) (l : U) (m : M) (y : Y) :
    condDist (jointOf p K) id (tag ∘ Prod.fst) l (m,y) =
      condDist (jointOf p K) Prod.fst (tag ∘ Prod.fst) l m * K m y := by
  have hpush : InfoTheory.dist (jointOf p K) (pair (tag ∘ Prod.fst) Prod.fst) =
      InfoTheory.dist p (pair tag id) := by
    rw [show pair (tag ∘ Prod.fst) Prod.fst = (pair tag id) ∘ Prod.fst from rfl,
      dist_comp_eq, dist_jointOf_fst hK]
  unfold condDist
  rw [hpush, dist_tag_id, dist_tag_id]
  by_cases h : tag m = l <;> simp [h,jointOf]
  ring

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

def retainedPairTags {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (z : RectangleObservation A B Y n) : P.parts × S.parts :=
  (cellLabel P z.1.1, cellLabel S z.1.2)

def pairCellLaw (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) : RectangleObservation A B Y n → ℝ :=
  condDist (retainedJoint W c A B) id (retainedPairTags P S) l

theorem retainedPairTags_mass (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) :
    InfoTheory.dist (retainedJoint W c A B) (retainedPairTags P S) l =
      cellWeight univ l.1.val * cellWeight univ l.2.val := by
  have hf : InfoTheory.dist (retainedJoint W c A B) Prod.fst =
      prodDist (uniformPMF A) (uniformPMF B) :=
    dist_jointOf_fst (fun m => W.blockLaw_isPMF (c.enc₁ m.1.val) (c.enc₂ m.2.val))
  change InfoTheory.dist _ ((fun m : A × B => (cellLabel P m.1,cellLabel S m.2)) ∘ Prod.fst) l = _
  rw [dist_comp_eq, hf]
  exact (dist_prodDist_pair _ _ _ _ l.1 l.2).trans (by rw [cellLabel_mass, cellLabel_mass])

theorem pairCellLaw_isPMF (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) : IsPMF (pairCellLaw W c A B P S l) := by
  apply condDist_isPMF (retainedJoint_isPMF W c hA hB) id (retainedPairTags P S)
  rw [retainedPairTags_mass]
  let : Nonempty A := hA.coe_sort
  let : Nonempty B := hB.coe_sort
  exact (mul_pos (cellWeight_pos univ_nonempty (P.nonempty_of_mem_parts l.1.2))
    (cellWeight_pos univ_nonempty (S.nonempty_of_mem_parts l.2.2))).ne'

/-- Uniform on the two selected cells, followed by the original block channel. -/
theorem pairCellLaw_apply (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (m : A × B) (y : Fin n → Y) :
    pairCellLaw W c A B P S l (m,y) =
      ((if m.1 ∈ l.1.val then (1:ℝ)/l.1.val.card else 0) *
       (if m.2 ∈ l.2.val then (1:ℝ)/l.2.val.card else 0)) *
       W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val) y := by
  let tag := fun m : A × B => (cellLabel P m.1,cellLabel S m.2)
  let K := fun m : A × B => W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val)
  let p := prodDist (uniformPMF A) (uniformPMF B)
  calc
    _ = condDist (jointOf p K) Prod.fst (tag ∘ Prod.fst) l m * K m y :=
      condJoint_by_messageTag p K (fun m => W.blockLaw_isPMF _ _) tag l m y
    _ = _ := congrArg (fun t => t * K m y) (pairOfCells_uniform W c A B hA hB P S l.1 l.2 m.1 m.2)

/-- A uniform cell law on the ambient finite message alphabet. -/
def cellUniform {M : Type*} [Fintype M] (J : Finset M) (i : M) : ℝ :=
  if i ∈ J then 1 / (J.card : ℝ) else 0

theorem expect_cellUniform {M : Type*} [Fintype M] (J : Finset M) (g : M → ℝ) :
    expect (cellUniform J) g = cellAvg J g := by
  classical
  unfold cellUniform expect cellAvg
  rw [sum_div]
  calc
    _ = ∑ i, if i ∈ J then g i / (J.card : ℝ) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ J <;> simp [h, div_eq_mul_inv]
    _ = _ := by rw [← sum_filter]; simp

theorem cellUniform_isPMF {M : Type*} [Fintype M] (J : Finset M) (hJ : J.Nonempty) :
    IsPMF (cellUniform J) := by
  classical
  refine ⟨fun i => by unfold cellUniform; split_ifs <;> positivity, ?_⟩
  have h := expect_cellUniform J (fun _ => 1)
  simpa [expect, cellAvg, hJ.card_pos.ne'] using h

theorem dist_cellUniform_symbol {M X : Type*} [Fintype M] [Fintype X]
    (J : Finset M) (word : M → Fin n → X) (t : Fin n) :
    InfoTheory.dist (cellUniform J) (fun m => word m t) = cellSymbolPMF J word t := by
  funext a
  rw [cellSymbolPMF, ← expect_cellUniform]
  unfold InfoTheory.dist expect
  apply sum_congr rfl
  intro i _
  by_cases h : word i t = a <;> simp [h]

theorem pairCellLaw_eq_joint (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) :
    pairCellLaw W c A B P S l = jointOf (prodDist (cellUniform l.1.val) (cellUniform l.2.val))
      (fun m => W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val)) := by
  funext z
  obtain ⟨m,y⟩ := z
  rw [pairCellLaw_apply W c A B hA hB P S l m y]
  by_cases hi : m.1 ∈ l.1.val <;> by_cases hj : m.2 ∈ l.2.val <;>
    simp [jointOf, prodDist, cellUniform, hi, hj]

theorem pairCell_expect_rows (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (g : RectangleObservation A B Y n → ℝ) :
    expect (pairCellLaw W c A B P S l) g =
      cellAvg l.1.val (fun i => cellAvg l.2.val (fun j =>
        expect (W.blockLaw (c.enc₁ i.val) (c.enc₂ j.val)) (fun y => g ((i,j),y)))) := by
  let f := fun m : A × B => expect (W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val)) (fun y => g (m,y))
  rw [pairCellLaw_eq_joint W c A B hA hB, finite_joint_expect]
  change expect (prodDist _ _) f = cellAvg _ (fun i => cellAvg _ (fun j => f (i,j)))
  simp_rw [← expect_cellUniform]
  simp only [expect, prodDist, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The conditional output symbol is the channel applied to the two cell input marginals. -/
theorem pairCell_output_dist (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (t : Fin n) :
    InfoTheory.dist (pairCellLaw W c A B P S l) (fun z => z.2 t) =
      outputLaw W (cellSymbolPMF l.1.val (fun i => c.enc₁ i.val) t)
        (cellSymbolPMF l.2.val (fun j => c.enc₂ j.val) t) := by
  rw [pairCellLaw_eq_joint W c A B hA hB]
  let q := prodDist (cellUniform l.1.val) (cellUniform l.2.val)
  let xs := fun (m : A × B) => zipSeq (c.enc₁ m.1.val) (c.enc₂ m.2.val)
  let obs := fun z : RectangleObservation A B Y n => ((c.enc₁ z.1.1.val t, c.enc₂ z.1.2.val t), z.2 t)
  let F := fun m : A × B => (c.enc₁ m.1.val t, c.enc₂ m.2.val t)
  have hletter : InfoTheory.dist (codeLaw q W.transition xs) obs =
      jointOf (prodDist (cellSymbolPMF l.1.val (fun i => c.enc₁ i.val) t)
        (cellSymbolPMF l.2.val (fun j => c.enc₂ j.val) t)) W.transition := by
    funext z
    obtain ⟨⟨a,b⟩,y⟩ := z
    have h := dist_codeLaw_letter (ν := q) (x := xs) W.stochastic F id t (fun _ => rfl) (a,b) y
    rw [dist_codeLaw_comp_fst W.stochastic] at h
    change _ = InfoTheory.dist q F (a,b) * W.transition (a,b) y at h
    refine h.trans ?_
    exact congrArg (fun r => r * W.transition (a,b) y)
      ((dist_prodDist_pair (cellUniform l.1.val) (cellUniform l.2.val)
        (fun i : A => c.enc₁ i.val t) (fun j : B => c.enc₂ j.val t) a b).trans
        (by rw [dist_cellUniform_symbol l.1.val (fun i => c.enc₁ i.val) t,
          dist_cellUniform_symbol l.2.val (fun j => c.enc₂ j.val) t]; rfl))
  change InfoTheory.dist (codeLaw q W.transition xs) (Prod.snd ∘ obs) = _
  rw [dist_comp_eq, hletter, dist_jointOf_snd]
  rfl

end
end DMMAC
