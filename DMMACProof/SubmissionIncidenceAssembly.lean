import DMMACProof.SubmissionPatternCover
import DMMACProof.SubmissionIncidenceRealification
import DMMACProof.SubmissionTwoUseGenericity

/-! Countable union over the congruence block sizes, permutations, signs and ranks. -/
namespace DMMAC.Genericity
open Set Matrix MeasureTheory
open scoped Kronecker
noncomputable section
namespace Congruence

theorem normalized_interaction_cover {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (z : ℕ) :
    TwoUse.hasCover (TwoUse.badInteraction A B (Fin z))
      (Fintype.card (((A ⊕ B) ⊕ Fin z) × (A × B)) -
        (4*Fintype.card ((A ⊕ B) ⊕ Fin z)-2*(Fintype.card A+Fintype.card B)-4)) := by
  classical
  let D := (A ⊕ B) ⊕ Fin z
  let I := D × (A × B)
  let n := Fintype.card I - (4*Fintype.card D-2*(Fintype.card A+Fintype.card B)-4)
  let C := {s : Pattern A × Pattern B // s.1.realizes ∧ s.2.realizes}
  let U (s : C) := patternInteractions z s.val.1 s.val.2
  have hcover := hasChartCover_iUnion U n (fun s =>
    patternInteractions_cover z s.val.1 s.val.2 s.property.1 s.property.2)
  obtain ⟨O,f,hf,hu⟩ := hcover
  refine ⟨O,fun i u a b => f i u (a,b),
    fun i => ⟨(hf i).1,fun a b => (contDiff_apply ℝ (fun _ : I => ℝ) (a,b)).comp_contDiffOn (hf i).2⟩,?_⟩
  rintro K ⟨R,S,hr,hs,he⟩
  let k : I → ℝ := fun x => K x.1 x.2
  have hc := real_cancellation z K R S he
  have hR := exists_parameters (complexMatrix R) (hr.trans (rank_le_complex R))
  have hS := exists_parameters (complexMatrix S) (hs.trans (rank_le_complex S))
  obtain ⟨p,hp,v,hv,G,hG,hM,hrM⟩ := hR
  obtain ⟨q,hq,w,hw,J,hJ,hN,hrN⟩ := hS
  have hK : k ∈ ⋃ s : C, U s := by
    apply mem_iUnion.mpr
    use ⟨(p,q),hp,hq⟩
    refine ⟨v,w,G,J,hv,hw,hG,hJ,?_,?_,?_⟩
    · exact hM ▸ hrM
    · exact hN ▸ hrN
    · simpa only [← hM,← hN] using hc
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hu hK)
  obtain ⟨u,hou,heq⟩ := hi
  exact mem_iUnion.mpr ⟨i,u,hou,by ext a b; exact congrFun heq (a,b)⟩

theorem all_normalized_covers (O : Type*) [Fintype O] : TwoUse.normalizedCovers O := by
  classical
  intro a b ha hb hab
  let z := Fintype.card O - Fintype.card (Fin a ⊕ Fin b)
  have hz : a+b+z = Fintype.card O := by
    dsimp [z]
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have h := normalized_interaction_cover (A := Fin a) (B := Fin b) z
  refine ⟨_,h,?_⟩
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,hz,Nat.mul_assoc,le_refl]

end Congruence
end
end DMMAC.Genericity

