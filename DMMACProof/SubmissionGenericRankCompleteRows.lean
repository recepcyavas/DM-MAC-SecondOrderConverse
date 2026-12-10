import DMMACProof.SubmissionGenericRankFubini
import DMMACProof.SubmissionGenericRankActive

/-! Measurable completion of the conditional output rows. -/
namespace DMMAC.Genericity
open InfoTheory MeasureTheory
open Classical
noncomputable section
variable {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]

/-- For an optimizer chosen measurably using only the active channel rows,
the unused rows complete its rank outside one exceptional set. -/
theorem ae_rank_complete_support (S : Finset (Option I)) (T : Finset (Option J))
    [Nonempty S] [Nonempty T] (g : Coordinates S T O → ProbPairs S T) (hg : Measurable g)
    (hd : Fintype.card I + Fintype.card J ≤ Fintype.card O) :
    ∀ᵐ x : Coordinates (Option I) (Option J) O ∂volume, ∀ hx : valid x,
      let p := g (breakRows S T x).1
      outputRankCondition (restrictMAC (channel x hx) S T) p.1.1 p.1.2 →
      outputRankCondition (channel x hx) (zeroExtend S p.1.1) (zeroExtend T p.1.2) := by
  let m := fun a => originalMarginalCoords S T (g a)
  have hm : Measurable m := by
    apply Measurable.of_eval
    intro i
    cases i with
    | inl i =>
      by_cases hi : some i∈S
      · simpa only [m,originalMarginalCoords,Sum.elim_inl,zeroExtend,dite_eq_left hi,Function.comp_def] using
          (measurable_pi_apply ⟨some i,hi⟩).comp (measurable_fst.comp (measurable_subtype_coe.comp hg))
      · simp [m,originalMarginalCoords,zeroExtend,hi,measurable_const]
    | inr j =>
      by_cases hj : some j∈T
      · simpa only [m,originalMarginalCoords,Sum.elim_inr,zeroExtend,dite_eq_left hj,Function.comp_def] using
          (measurable_pi_apply ⟨some j,hj⟩).comp (measurable_snd.comp (measurable_subtype_coe.comp hg))
      · simp [m,originalMarginalCoords,zeroExtend,hj,measurable_const]
  filter_upwards [ae_unused_measurable_profile S T m hm hd] with x h
  intro hx
  dsimp only
  intro hr
  exact complete_if_unused S T x hx (g (breakRows S T x).1) _ rfl hr h

end
end DMMAC.Genericity

