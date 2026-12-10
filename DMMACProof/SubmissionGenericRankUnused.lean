import DMMACProof.SubmissionGenericRankProjection
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi

/-! Completing the inactive channel rows. The maximizing product law on a
support rectangle is fixed before the remaining rows are chosen. -/
namespace DMMAC.Genericity
open MeasureTheory Real Filter Topology
open Finset hiding expect
open Classical
noncomputable section

abbrev UnusedRows {A B : Type*} (S : Finset A) (T : Finset B) :=
  {r : A × B // ¬(r.1 ∈ S ∧ r.2 ∈ T)}
abbrev Remaining {A B : Type*} (S : Finset A) (T : Finset B) (O : Type*) := UnusedRows S T × O → ℝ
abbrev Parts {A B : Type*} (S : Finset A) (T : Finset B) (O : Type*) :=
  Coordinates S T O × Remaining S T O

def stitch {A B O : Type*} (S : Finset A) (T : Finset B) (v : Parts S T O) : Coordinates A B O :=
  fun k => if h : k.1.1 ∈ S ∧ k.1.2 ∈ T then v.1 ((⟨k.1.1,h.1⟩,⟨k.1.2,h.2⟩),k.2)
    else v.2 (⟨k.1,h⟩,k.2)

def breakRows {A B O : Type*} (S : Finset A) (T : Finset B) (x : Coordinates A B O) : Parts S T O :=
  (fun k => x ((k.1.1.1,k.1.2.1),k.2),fun k => x (k.1.1,k.2))

theorem stitch_break {A B O : Type*} (S : Finset A) (T : Finset B) (x : Coordinates A B O) :
    stitch S T (breakRows S T x)=x := by
  funext k
  by_cases h : k.1.1∈S ∧ k.1.2∈T <;> simp [stitch,breakRows,h]

private def rowIndices {A B O : Type*} (S : Finset A) (T : Finset B) :
    (A × B) × O ≃ ((S × T) × O) ⊕ (UnusedRows S T × O) where
  toFun k := if h : k.1.1∈S ∧ k.1.2∈T then .inl ((⟨k.1.1,h.1⟩,⟨k.1.2,h.2⟩),k.2)
    else .inr (⟨k.1,h⟩,k.2)
  invFun := Sum.elim (fun k => ((k.1.1.1,k.1.2.1),k.2)) (fun k => (k.1.1,k.2))
  left_inv k := by by_cases h : k.1.1∈S ∧ k.1.2∈T <;> simp [h]
  right_inv k := by
    cases k with
    | inl k => simp [k.1.1.property,k.1.2.property]
    | inr k => simp [k.1.property]

theorem breakRows_preserves_volume {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]
    (S : Finset (Option I)) (T : Finset (Option J)) : MeasurePreserving (breakRows (O := O) S T) volume volume := by
  let e := rowIndices (O := O) S T
  let f := MeasurableEquiv.piCongrLeft (fun _ : ((S × T) × O) ⊕ (UnusedRows S T × O) => ℝ) e
  let g := MeasurableEquiv.sumPiEquivProdPi (fun _ : ((S × T) × O) ⊕ (UnusedRows S T × O) => ℝ)
  have hf (x : Coordinates (Option I) (Option J) O) (j) : f x j = x (e.symm j) := by
    obtain ⟨v,rfl⟩ := e.surjective j
    simp [f,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
  have he : breakRows (O := O) S T = g ∘ f := by
    funext x
    apply Prod.ext
    · funext j; exact (hf x (.inl j)).symm
    · funext j; exact (hf x (.inr j)).symm
  rw [he]
  exact (volume_measurePreserving_sumPiEquivProdPi _).comp (volume_measurePreserving_piCongrLeft _ e)

variable {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]

def outsideKernel (S : Finset (Option I)) (T : Finset (Option J))
    (a : Coordinates S T O) (m : MarginalCoords I J) (k : I ⊕ J)
    (z : Remaining S T O × ({l : I ⊕ J // l≠k} → ℝ)) (o : O) : ℝ :=
  ∑ r, jointTangent m (normalizedDirection k z.2) r * stitch S T (a,z.1) (r,o)

private def addUnused (S : Finset (Option I)) (T : Finset (Option J))
    {k : I ⊕ J} (z : Remaining S T O × ({l : I ⊕ J // l≠k} → ℝ)) (r : UnusedRows S T) (h : O → ℝ) :
    Remaining S T O × ({l : I ⊕ J // l≠k} → ℝ) := (fun j => z.1 j+if j.1=r then h j.2 else 0,z.2)

private theorem outside_smooth (S : Finset (Option I)) (T : Finset (Option J))
    (a : Coordinates S T O) (m : MarginalCoords I J) (k : I ⊕ J) :
    ContDiff ℝ 1 (outsideKernel S T a m k) := by
  apply contDiff_pi.mpr
  intro o
  apply ContDiff.sum
  intro r _
  have hdir (i : I ⊕ J) : ContDiff ℝ 1 (fun z : Remaining S T O × ({l : I ⊕ J // l≠k} → ℝ) => normalizedDirection k z.2 i) := by
    by_cases he : i=k <;> simp [normalizedDirection,he] <;> fun_prop
  apply ContDiff.mul
  · obtain ⟨i,j⟩ := r
    cases i <;> cases j <;> simp only [jointTangent,leftMarginal,rightMarginal,fillMarginal,Option.elim',
      zero_sub] <;> fun_prop
  · by_cases h : r.1∈S ∧ r.2∈T
    · simp [stitch,h.1,h.2]; exact contDiff_const
    · simp only [stitch,dite_eq_right h]; fun_prop

private theorem outside_regular (S : Finset (Option I)) (T : Finset (Option J))
    (a : Coordinates S T O) (m : MarginalCoords I J) (k : I ⊕ J)
    (z : Remaining S T O × ({l : I ⊕ J // l≠k} → ℝ)) (r : UnusedRows S T)
    (hne : jointTangent m (normalizedDirection k z.2) r.1 ≠ 0) :
    Function.Surjective (fderiv ℝ (outsideKernel S T a m k) z) := by
  let F := outsideKernel S T a m k
  let g := addUnused S T z r
  let c := jointTangent m (normalizedDirection k z.2) r.1
  have h0 : g 0=z := by simp [g,addUnused]
  have hg : Differentiable ℝ g := by
    unfold g addUnused
    apply Differentiable.prodMk _ (differentiable_const _)
    apply differentiable_pi.mpr
    intro j
    split_ifs <;> fun_prop
  have he : F ∘ g = fun h : O → ℝ => F z+c • h := by
    funext h o
    have hrow (i : Option I × Option J) : stitch S T (a,(g h).1) (i,o) =
        stitch S T (a,z.1) (i,o) + if i=r.1 then h o else 0 := by
      by_cases hi : i=r.1
      · subst i; simp [stitch,g,addUnused,r.property]
      · by_cases hmem : i.1∈S ∧ i.2∈T <;> simp [stitch,g,addUnused,hi,hmem,Subtype.ext_iff]
    change (∑ i, jointTangent m (normalizedDirection k z.2) i * stitch S T (a,(g h).1) (i,o)) = _
    simp only [hrow,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    rfl
  have hchain := fderiv_comp (0:O → ℝ) (((outside_smooth S T a m k).differentiable (by norm_num)) (g 0)) (hg 0)
  rw [h0] at hchain
  have hlin : fderiv ℝ (F ∘ g) 0 = c • ContinuousLinearMap.id ℝ (O → ℝ) := by
    rw [he]
    exact ((hasFDerivAt_id (0:O → ℝ)).const_smul c |>.const_add (F z)).fderiv
  intro v
  refine ⟨fderiv ℝ g 0 (c⁻¹ • v),?_⟩
  have hh := DFunLike.congr_fun (hchain.symm.trans hlin) (c⁻¹ • v)
  simpa [F,smul_smul,show c≠0 from hne] using hh

theorem ae_unused_fixed_active (S : Finset (Option I)) (T : Finset (Option J))
    (a : Coordinates S T O) (m : MarginalCoords I J) (k : I ⊕ J) (r : UnusedRows S T)
    (hd : Fintype.card I+Fintype.card J ≤ Fintype.card O) :
    ∀ᵐ h : Remaining S T O ∂volume, ∀ d, outsideKernel S T a m k (h,d)=0 →
      jointTangent m (normalizedDirection k d) r.1=0 := by
  have hdim : Module.finrank ℝ ({l : I ⊕ J // l≠k} → ℝ) < Module.finrank ℝ (O → ℝ) := by
    have hn : 0 < Fintype.card (I ⊕ J) := Fintype.card_pos_iff.mpr ⟨k⟩
    simp only [Module.finrank_pi,Fintype.card_subtype_compl,Fintype.card_sum] at *
    simp at *
    omega
  have he := project_regular_locus_null Set.univ (outsideKernel S T a m k) isOpen_univ
    (outside_smooth S T a m k).contDiffOn hdim
  have hev : ∀ᵐ h ∂volume, h ∉ Prod.fst '' {z | z ∈ Set.univ ∧ Function.Surjective
      (fderiv ℝ (outsideKernel S T a m k) z) ∧ outsideKernel S T a m k z=0} := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using he
  filter_upwards [hev] with h hn
  intro d hz
  by_contra hbad
  exact hn ⟨(h,d),⟨Set.mem_univ _,outside_regular S T a m k (h,d) r hbad,hz⟩,rfl⟩

end
end DMMAC.Genericity

