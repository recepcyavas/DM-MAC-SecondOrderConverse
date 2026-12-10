import DMMACProof.SubmissionGenericRankTwoColumns
import DMMACProof.SubmissionGenericRank
import DMMACProof.SubmissionOutputTransport

/-! Combining the interior rank cases across finite alphabet labels. -/
namespace DMMAC.Genericity
open InfoTheory MeasureTheory
open Classical
noncomputable section

def InteriorRankAE (A B O : Type*) [Fintype A] [Fintype B] [Fintype O] [Nonempty A] [Nonempty B]
    (α : Set.Ioc (0:ℝ) 1) : Prop :=
  ∀ᵐ x : Coordinates A B O ∂volume, ∀ hpos : ∀ r y, 0 < entry x r y,
    ∀ p q, IsPMF p → IsPMF q → (∀ a, 0 < p a) → (∀ b, 0 < q b) →
    productObjective (channel x (fun r y => (hpos r y).le)) α.1 p q =
      weightedCapacity (channel x (fun r y => (hpos r y).le)) α →
    outputRankCondition (channel x (fun r y => (hpos r y).le)) p q

variable {A B X Z O P : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Z] [Fintype O] [Fintype P]
  [Nonempty A] [Nonempty B] [Nonempty X] [Nonempty Z]

theorem interiorRank_relabel (a : X ≃ A) (b : Z ≃ B) (α : Set.Ioc (0:ℝ) 1)
    (h : InteriorRankAE X Z O α) : InteriorRankAE A B O α := by
  have he := (Relabel.measurePreserving_pull (O := O) a b).quasiMeasurePreserving.ae h
  filter_upwards [he] with x hx
  intro hpW p q hp hq hpp hqp hopt
  let W := channel x (fun r y => (hpW r y).le)
  have hW (r : X × Z) (y : Option O) : 0 < entry (Relabel.pull a b x) r y := by
    rw [Relabel.entry_pull]; exact hpW _ _
  have hw := Relabel.channel_pull_coordinates a b (fun r y => (hpW r y).le)
  apply (Relabel.rank a b W p q).mp
  rw [← hw]
  apply hx hW (p ∘ a) (q ∘ b) (Relabel.pmf a hp) (Relabel.pmf b hq) (fun i => hpp _) (fun j => hqp _)
  rw [hw,Relabel.product_objective a b W α.1 hp hq,Relabel.capacity]
  exact hopt

theorem interiorRank_relabel_output (c : P ≃ O) (α : Set.Ioc (0:ℝ) 1)
    (h : InteriorRankAE A B P α) : InteriorRankAE A B O α := by
  have he := (Relabel.measurePreserving_pullOutput (A := A) (B := B) c).quasiMeasurePreserving.ae h
  filter_upwards [he] with x hx
  intro hpW p q hp hq hpp hqp hopt
  let W := channel x (fun r y => (hpW r y).le)
  have hW (r : A × B) (y : Option P) : 0 < entry (Relabel.pullOutput c x) r y := by
    rw [Relabel.entry_pullOutput]; exact hpW _ _
  have hw := Relabel.channel_pullOutput_coordinates c (fun r y => (hpW r y).le)
  apply (Relabel.rank_output c.optionCongr W p q).mp
  rw [← hw]
  apply hx hW p q hp hq hpp hqp
  rw [hw,Relabel.product_objective_output c.optionCongr W _ hp hq,Relabel.capacity_output]
  exact hopt

/-- The only sharp-threshold interior case needed separately is the
binary-input, ternary-output channel. -/
theorem interiorRank_of_binary_ternary (α : Set.Ioc (0:ℝ) 1) (ha : 2 ≤ Fintype.card A)
    (hb : 2 ≤ Fintype.card B) (hd : Fintype.card A+Fintype.card B ≤ Fintype.card O+2)
    (hbin : InteriorRankAE (Fin 2) (Fin 2) (Fin 2) α) : InteriorRankAE A B O α := by
  let I := Fin (Fintype.card A-1)
  let J := Fin (Fintype.card B-1)
  have hi : Fintype.card I=Fintype.card A-1 := Fintype.card_fin _
  have hj : Fintype.card J=Fintype.card B-1 := Fintype.card_fin _
  have hc : Fintype.card I+Fintype.card J ≤ Fintype.card O := by omega
  by_cases htr : 2 ≤ Fintype.card J ∨ 2 ≤ Fintype.card I
  · let e : Option I ≃ A := Fintype.equivOfCardEq (by simp [hi]; omega)
    let f : Option J ≃ B := Fintype.equivOfCardEq (by simp [hj]; omega)
    apply interiorRank_relabel e f α
    let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    have hall : ∀ᵐ x : Coordinates (Option I) (Option J) O ∂volume, ∀ m, ∀ hz : interiorPoint (x,m),
        objectiveChart α.1 (x,m)=weightedCapacity (channel x (fun i y => (hz.1 i y).le)) α →
        outputRankCondition (channel x (fun i y => (hz.1 i y).le)) (leftMarginal 1 m) (rightMarginal 1 m) := by
      by_cases h : 2 ≤ Fintype.card J
      · exact ae_interior_rank_many_columns h α hc
      · exact ae_interior_rank_two_columns (by omega) (by omega) α hc
    filter_upwards [hall] with x hx
    intro hW p q hp hq hpp hqp hopt
    let m : MarginalCoords I J := Sum.elim (fun i => p (some i)) (fun j => q (some j))
    have hP : leftMarginal 1 m=p := fill_from_total 1 p hp.sum_eq_one
    have hQ : rightMarginal 1 m=q := fill_from_total 1 q hq.sum_eq_one
    have hz : interiorPoint (x,m) := ⟨hW,hP ▸ hpp,hQ ▸ hqp⟩
    have hh := hx m hz
    unfold objectiveChart at hh
    simp only [hP,hQ] at hh
    exact hh ((extendedObjective_eq x (fun i y => (hW i y).le) α.1 hp hq).trans hopt)
  · have ha2 : Fintype.card A=2 := by omega
    have hb2 : Fintype.card B=2 := by omega
    by_cases ho : Fintype.card O=2
    · let c : Fin 2 ≃ O := Fintype.equivOfCardEq (by simp [ho])
      let a : Fin 2 ≃ A := Fintype.equivOfCardEq (by simp [ha2])
      let b : Fin 2 ≃ B := Fintype.equivOfCardEq (by simp [hb2])
      exact interiorRank_relabel a b α (interiorRank_relabel_output c α hbin)
    · have hfull : Fintype.card (A × B) ≤ Fintype.card (Option O) := by simp [ha2,hb2]; omega
      filter_upwards [ae_outputRank_all_marginals hfull] with x h
      intro hW p q hp hq _ _ _
      exact h (fun r y => (hW r y).le) hp hq

end
end DMMAC.Genericity

