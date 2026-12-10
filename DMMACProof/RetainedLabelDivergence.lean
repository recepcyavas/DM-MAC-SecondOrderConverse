import DMMACProof.LabelDivergence
import DMMACProof.SuccessDivergence

/-! The label-divergence inequality for a retained code and a finite label of its messages. -/
namespace DMMAC

open InfoTheory

variable {X₁ X₂ Y T : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y] [Fintype T]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

/-- The label identity and upper bound immediately preceding Lemma 3.
The reference label law uses the independently uniform retained messages;
the output reference uses their unconditioned per-position output laws. -/
theorem retained_label_divergence (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hW : ∀ x y, 0 < W.transition x y) (hp : 0 < rectSuccess W c A B) (L : A × B → T) :
    let μ := retainedJoint W c A B
    let label := fun z : RectangleObservation A B Y n => L z.1
    let j := dist (successPosterior W c A B) (pair label Prod.snd)
    let ref := prodDist (dist μ label) (rectOutputReference W c A B)
    AbsCont j ref ∧
      relEntropyReal j ref = rectOutputDivergence W c A B +
        labelCorrection μ (retainedSuccess c A B) label Prod.snd ∧
      relEntropyReal j ref ≤ rectOutputDivergence W c A B + entropyRV μ label / rectSuccess W c A B := by
  let μ := retainedJoint W c A B
  let S := retainedSuccess c A B
  let label := fun z : RectangleObservation A B Y n => L z.1
  let q := rectOutputReference W c A B
  have hμ : IsPMF μ := retainedJoint_isPMF W c hA hB
  have hp' : 0 < eventMass μ S := (retainedJoint_eventMass W c A B).symm ▸ hp
  have hq : IsPMF q := rectOutputReference_isPMF W c A B hA hB
  have hdom : AbsCont (dist (eventLaw μ S) Prod.snd) q :=
    fun y hy => ((rectOutputReference_pos W c A B hA hB hW y).ne' hy).elim
  obtain ⟨habs,hchain,hbound⟩ := event_label_divergence hμ S hp' label Prod.snd hq hdom
  refine ⟨habs,hchain,?_⟩
  calc
    _ ≤ rectOutputDivergence W c A B + entropyRV μ label / eventMass μ S := hbound
    _ = _ := by rw [show eventMass μ S = rectSuccess W c A B from retainedJoint_eventMass W c A B]

end DMMAC
