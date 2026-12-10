import DMMACProof.RetainedPartitionLaw
import DMMACProof.PartitionCodeword

/-! A conditioning label names an actual cell of a retained codebook. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

/-- Every block of the retained indicator vector is centered under the
unconditional uniform message law. -/
theorem empiricalStack_centered {M X : Type*} [Fintype M] [Nonempty M] [Fintype X]
    {n : ℕ} (word : M → Fin n → X) :
    cellMean univ (centeredIndicatorStack word (fun t => InfoTheory.dist (uniformPMF M) (fun m => word m t))) = 0 := by
  classical
  ext i
  rw [cellMean_apply]
  have hM : (Fintype.card M:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : InfoTheory.dist (uniformPMF M) (fun m => word m i.1) i.2 =
      (∑ m, (if word m i.1 = i.2 then (1:ℝ) else 0)) / Fintype.card M := by
    unfold InfoTheory.dist uniformPMF
    rw [sum_div]
    apply sum_congr rfl
    intro m _
    by_cases h : word m i.1 = i.2 <;> simp [h, one_div]
  simp only [cellAvg, centeredIndicatorStack, WithLp.ofLp_toLp, sum_sub_distrib, sum_const,
    nsmul_eq_mul, card_univ,he]
  field_simp
  simp

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

/-- Given a pair of the two message labels, the messages are independent and
uniform on their respective cells. The conditioning here is before decoding. -/
theorem pairOfCells_uniform (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (J : P.parts) (K : S.parts) (i : A) (j : B) :
    let μ := retainedJoint W c A B
    let labels := fun z : RectangleObservation A B Y n => (cellLabel P z.1.1, cellLabel S z.1.2)
    condDist μ Prod.fst labels (J,K) (i,j) =
      (if i ∈ J.val then (1:ℝ)/J.val.card else 0) *
      (if j ∈ K.val then (1:ℝ)/K.val.card else 0) := by
  let : Nonempty A := hA.coe_sort
  let : Nonempty B := hB.coe_sort
  let μ := retainedJoint W c A B
  let tag := fun m : A × B => (cellLabel P m.1, cellLabel S m.2)
  have hm : InfoTheory.dist μ Prod.fst = prodDist (uniformPMF A) (uniformPMF B) :=
    dist_jointOf_fst fun m => W.blockLaw_isPMF (c.enc₁ m.1.val) (c.enc₂ m.2.val)
  have htag : InfoTheory.dist μ (tag ∘ Prod.fst) (J,K) =
      cellWeight univ J.val * cellWeight univ K.val := by
    rw [dist_comp_eq,hm]
    change InfoTheory.dist (prodDist (uniformPMF A) (uniformPMF B))
      (fun m => (cellLabel P m.1,cellLabel S m.2)) (J,K) = _
    rw [dist_prodDist_pair,cellLabel_mass,cellLabel_mass]
  have hboth : InfoTheory.dist μ (pair (tag ∘ Prod.fst) Prod.fst) ((J,K),(i,j)) =
      if tag (i,j) = (J,K) then uniformPMF A i * uniformPMF B j else 0 := by
    rw [show pair (tag ∘ Prod.fst) Prod.fst = (pair tag id) ∘ Prod.fst from rfl, dist_comp_eq, hm]
    classical
    unfold InfoTheory.dist
    calc _ = ∑ x : A × B, (if x = (i,j) then
              (if tag (i,j) = (J,K) then uniformPMF A i*uniformPMF B j else 0) else 0) := by
                apply sum_congr rfl
                intro x _
                by_cases hx : x = (i,j)
                · subst x; simp [pair,prodDist]
                · simp [pair,hx]
         _ = _ := by simp
  have hJA : (J.val.card:ℝ) ≠ 0 := by exact_mod_cast (P.nonempty_of_mem_parts J.property).card_pos.ne'
  have hKB : (K.val.card:ℝ) ≠ 0 := by exact_mod_cast (S.nonempty_of_mem_parts K.property).card_pos.ne'
  have han : (Fintype.card A:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hbn : (Fintype.card B:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change InfoTheory.dist μ (pair (tag ∘ Prod.fst) Prod.fst) ((J,K),(i,j)) /
    InfoTheory.dist μ (tag ∘ Prod.fst) (J,K) = _
  rw [hboth,htag]
  simp only [tag,Prod.mk.injEq,cellLabel_eq_iff,uniformPMF,cellWeight,card_univ]
  by_cases hi : i ∈ J.val <;> by_cases hj : j ∈ K.val <;> simp [hi,hj]
  field_simp

end
end DMMAC
