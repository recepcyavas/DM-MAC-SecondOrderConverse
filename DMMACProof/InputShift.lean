import DMMACProof.DensityTransfer
import DMMACProof.RowInverse

/-! A label belongs to one user. The change of an output marginal is
therefore the conditional channel applied to that user's input change. -/
namespace DMMAC
open InfoTheory Finset
open scoped BigOperators
noncomputable section

variable {I J X Z Y Γ : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Z] [Fintype Y]

open Classical in
private theorem gated_sum (p : I → ℝ) (label : I → Γ) (x : I → X) (l : Γ) (g : X → ℝ) :
    ∑ a, InfoTheory.dist p (pair label x) (l,a) * g a =
      ∑ i, if label i = l then p i * g (x i) else 0 := by
  classical
  simp only [InfoTheory.dist, pair, Prod.mk.injEq, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : label i = l <;> simp [h,ite_mul]

private theorem first_joint_formula (p : I → ℝ) (q : J → ℝ) (x : I → X) (z : J → Z)
    (K : X → Z → Y → ℝ) (L : I → Γ) (l : Γ) (y : Y) :
    InfoTheory.dist (jointOf (prodDist p q) (fun m => K (x m.1) (z m.2)))
      (fun t => (L t.1.1,t.2)) (l,y) =
      ∑ a, InfoTheory.dist p (pair L x) (l,a) * (∑ b, InfoTheory.dist q z b * K a b y) := by
  classical
  rw [gated_sum]
  simp_rw [sum_dist_mul]
  simp only [InfoTheory.dist, Fintype.sum_prod_type, Prod.mk.injEq,jointOf,prodDist]
  apply sum_congr rfl
  intro i _
  by_cases h : L i = l <;> simp [h,mul_sum,mul_assoc]

private theorem second_joint_formula (p : I → ℝ) (q : J → ℝ) (x : I → X) (z : J → Z)
    (K : X → Z → Y → ℝ) (L : J → Γ) (l : Γ) (y : Y) :
    InfoTheory.dist (jointOf (prodDist p q) (fun m => K (x m.1) (z m.2)))
      (fun t => (L t.1.2,t.2)) (l,y) =
      ∑ b, InfoTheory.dist q (pair L z) (l,b) * (∑ a, InfoTheory.dist p x a * K a b y) := by
  classical
  rw [gated_sum]
  simp_rw [sum_dist_mul]
  simp only [InfoTheory.dist,Fintype.sum_prod_type,Prod.mk.injEq,jointOf,prodDist]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : L j = l
  · simp [h,mul_sum,mul_assoc,mul_left_comm]
  · simp [h]

variable {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂] [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
  [Fintype Γ] {n M₁ M₂ : ℕ}

private theorem message_dist (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) {U : Type*} [Fintype U] (g : A × B → U) :
    InfoTheory.dist (retainedJoint W c A B) (fun z => g z.1) =
      InfoTheory.dist (prodDist (uniformPMF A) (uniformPMF B)) g :=
  dist_codeLaw_comp_fst W.stochastic (ν := prodDist (uniformPMF A) (uniformPMF B))
    (x := fun m => zipSeq (c.enc₁ m.1.val) (c.enc₂ m.2.val)) g

private theorem message_letter_dist (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (t : Fin n) :
    InfoTheory.dist (retainedJoint W c A B) (fun z => (z.1,z.2 t)) =
      jointOf (prodDist (uniformPMF A) (uniformPMF B))
        (fun m => W.transition (c.enc₁ m.1.val t,c.enc₂ m.2.val t)) := by
  let q := prodDist (uniformPMF A) (uniformPMF B)
  let xs := fun m : A × B => zipSeq (c.enc₁ m.1.val) (c.enc₂ m.2.val)
  funext my
  obtain ⟨m,y⟩ := my
  have h := dist_codeLaw_letter (ν := q) (x := xs) W.stochastic id (fun i => xs i t) t (fun _ => rfl) m y
  rw [dist_codeLaw_comp_fst W.stochastic, dist_id] at h
  exact h

theorem first_output_shift (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hB : B.Nonempty)
    (L : A → Γ) (l : Γ) (t : Fin n) (y : Y) :
    let μ := retainedJoint W c A B
    let label := fun z : RectangleObservation A B Y n => L z.1.1
    let x := fun z : RectangleObservation A B Y n => c.enc₁ z.1.1.val t
    let yt := fun z : RectangleObservation A B Y n => z.2 t
    let u := fun a => condDist μ x label l a - rectInput₁ c A t a
    condDist μ yt label l y - outputLaw W (rectInput₁ c A t) (rectInput₂ c B t) y =
      rowShift (fun a b => W.transition (a,b)) (rectInput₂ c B t) u y := by
  intro μ label x yt u
  let base := fun z : RectangleObservation A B Y n => (z.1,z.2 t)
  let readout := fun z : (A × B) × Y => (L z.1.1,z.2)
  let enc := fun i : A => c.enc₁ i.val t
  let qm := prodDist (uniformPMF A) (uniformPMF B)
  let ql := pair L enc
  have hbase : InfoTheory.dist μ (pair label yt) =
      InfoTheory.dist (InfoTheory.dist μ base) readout := dist_comp_eq μ base readout
  have hip : InfoTheory.dist μ (pair label x) = InfoTheory.dist (uniformPMF A) ql := by
    rw [show pair label x = (fun z => (ql ∘ Prod.fst) z.1) from rfl,
      message_dist W c A B (ql ∘ Prod.fst), dist_comp_eq qm Prod.fst ql]
    let : Nonempty B := hB.coe_sort
    rw [dist_prodDist_fst uniformPMF_isPMF]
  have hout : InfoTheory.dist μ (pair label yt) (l,y) =
      ∑ a, InfoTheory.dist μ (pair label x) (l,a) * outputGivenFirst W (rectInput₂ c B t) a y := by
    rw [hbase, message_letter_dist W c A B t, hip]
    exact first_joint_formula (uniformPMF A) (uniformPMF B) enc (fun j : B => c.enc₂ j.val t)
      (fun a b => W.transition (a,b)) L l y
  have hcond : condDist μ yt label l y = ∑ a, condDist μ x label l a *
      outputGivenFirst W (rectInput₂ c B t) a y := by
    unfold condDist
    rw [hout, sum_div]
    apply sum_congr rfl
    intro a _
    ring
  rw [hcond, ← first_rows_average W (rectInput₁ c A t) (rectInput₂ c B t), ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by dsimp [rowShift,u,outputGivenFirst,outDist]; ring

theorem second_output_shift (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty)
    (L : B → Γ) (l : Γ) (t : Fin n) (y : Y) :
    let μ := retainedJoint W c A B
    let label := fun z : RectangleObservation A B Y n => L z.1.2
    let x := fun z : RectangleObservation A B Y n => c.enc₂ z.1.2.val t
    let yt := fun z : RectangleObservation A B Y n => z.2 t
    let u := fun b => condDist μ x label l b - rectInput₂ c B t b
    condDist μ yt label l y - outputLaw W (rectInput₁ c A t) (rectInput₂ c B t) y =
      rowShift (fun b a => W.transition (a,b)) (rectInput₁ c A t) u y := by
  intro μ label x yt u
  let base := fun z : RectangleObservation A B Y n => (z.1,z.2 t)
  let readout := fun z : (A × B) × Y => (L z.1.2,z.2)
  let enc := fun j : B => c.enc₂ j.val t
  let qm := prodDist (uniformPMF A) (uniformPMF B)
  let ql := pair L enc
  have hbase : InfoTheory.dist μ (pair label yt) =
      InfoTheory.dist (InfoTheory.dist μ base) readout := dist_comp_eq μ base readout
  have hip : InfoTheory.dist μ (pair label x) = InfoTheory.dist (uniformPMF B) ql := by
    rw [show pair label x = (fun z => (ql ∘ Prod.snd) z.1) from rfl,
      message_dist W c A B (ql ∘ Prod.snd), dist_comp_eq qm Prod.snd ql]
    let : Nonempty A := hA.coe_sort
    rw [dist_prodDist_snd uniformPMF_isPMF]
  have hout : InfoTheory.dist μ (pair label yt) (l,y) =
      ∑ b, InfoTheory.dist μ (pair label x) (l,b) * outputGivenSecond W (rectInput₁ c A t) b y := by
    rw [hbase, message_letter_dist W c A B t, hip]
    exact second_joint_formula (uniformPMF A) (uniformPMF B) (fun i : A => c.enc₁ i.val t) enc
      (fun a b => W.transition (a,b)) L l y
  have hcond : condDist μ yt label l y = ∑ b, condDist μ x label l b *
      outputGivenSecond W (rectInput₁ c A t) b y := by
    unfold condDist
    rw [hout, sum_div]
    apply sum_congr rfl
    intro b _
    ring
  rw [hcond, ← second_rows_average W (rectInput₁ c A t) (rectInput₂ c B t), ← sum_sub_distrib]
  exact sum_congr rfl fun b _ => by dsimp [rowShift,u,outputGivenSecond,outDist]; ring

end
end DMMAC
