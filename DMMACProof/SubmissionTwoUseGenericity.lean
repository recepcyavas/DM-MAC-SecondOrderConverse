import DMMACProof.SubmissionTernaryAssembly
import DMMACProof.SubmissionTwoUseTransport

/-! From the normalized interaction-tensor covers to the two-use assertion
of the sharp-alphabet note, for arbitrary finite input alphabet types. -/
namespace DMMAC.Genericity.TwoUse
open InfoTheory MeasureTheory Set Filter
noncomputable section

def rankedPositiveImplication (A B O : Type*) [Fintype A] [Fintype B] [Fintype O]
    [Nonempty A] [Nonempty B] (α : Ioc (0:ℝ) 1) : Prop :=
  ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x, (∀ i y,0<entry x i y) →
    ∀ p q, IsPMF p → IsPMF q →
    productObjective (channel x hx) α p q = weightedCapacity (channel x hx) α →
    outputRankCondition (channel x hx) p q → twoUseCondition (channel x hx) p q

/-- The implication and the common null set transport simultaneously. -/
theorem implication_of_relabel {A B X Z O : Type*}
    [Fintype A] [Fintype B] [Fintype X] [Fintype Z] [Fintype O]
    [Nonempty A] [Nonempty B] [Nonempty X] [Nonempty Z]
    (a : X ≃ A) (b : Z ≃ B) (α : Ioc (0:ℝ) 1) (h : rankedPositiveImplication X Z O α) :
    rankedPositiveImplication A B O α := by
  have he := (Relabel.measurePreserving_pull (O := O) a b).quasiMeasurePreserving.ae h
  filter_upwards [he] with x hx
  intro hv hpw p q hp hq hopt hr
  let W := channel x hv
  have hw (i : X × Z) (y : Option O) : 0 < entry (Relabel.pull a b x) i y := by
    rw [Relabel.entry_pull]; exact hpw _ _
  have H := hx (Relabel.valid_pull a b hv) hw (p ∘ a) (q ∘ b) (Relabel.pmf a hp) (Relabel.pmf b hq)
  rw [Relabel.channel_pull_coordinates] at H
  apply Relabel.twoUse_of_pull a b W
  apply H _ ((Relabel.rank a b W p q).2 hr)
  rw [Relabel.product_objective a b W α hp hq,Relabel.capacity]
  exact hopt

/-- The ambient output dimension d is the number of free coordinates per
channel row. Only cancellation ranks two or greater need incidence covers. -/
def normalizedCovers (O : Type*) [Fintype O] : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a+b ≤ Fintype.card O →
    ∃ k, hasCover (badInteraction (Fin a) (Fin b) (Pad (Fin a) (Fin b) O)) k ∧
      k ≤ Fintype.card O*a*b - (4*Fintype.card O-2*(a+b)-4)

private theorem on_options {O : Type*} [Fintype O] (covers : normalizedCovers O)
    (a b : ℕ) (hsize : a+b ≤ Fintype.card O) (α : Ioc (0:ℝ) 1) :
    rankedPositiveImplication (Option (Fin a)) (Option (Fin b)) O α := by
  classical
  by_cases ha : 2≤a
  · by_cases hb : 2≤b
    · obtain ⟨k,hc,hk⟩ := covers a b ha hb hsize
      by_cases he : a=2 ∧ b=2 ∧ Fintype.card O=4
      · obtain ⟨rfl,rfl,ho⟩ := he
        have h12 : k ≤ 12 := by simpa [ho] using hk
        rcases h12.lt_or_eq with h | rfl
        · apply Filter.Eventually.mono (almostEvery_twoUse_of_small_cover hc (by
            simp only [Params,Out,Pad,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,ho]
            omega))
          intro x hx hv _ p q hp hq _ hr
          exact hx hv p q hp hq hr
        · exact almostEvery_twoUse_ternary_of_cover ho hc α
      · have hdim := small_cover_dimensions (A := Fin a) (B := Fin b) (O := O)
          (by simpa using ha) (by simpa using hb) (by simpa using hsize) (by simpa using he) (by simpa using hk)
        filter_upwards [almostEvery_twoUse_of_small_cover hc hdim] with x hx
        exact fun hv _ p q hp hq _ hr => hx hv p q hp hq hr
    · exact Filter.Eventually.of_forall fun x hx _ p q hp hq _ hr =>
        twoUse_small_input x hx hp hq hr (Or.inr (by simpa using (show b≤1 by omega)))
  · exact Filter.Eventually.of_forall fun x hx _ p q hp hq _ hr =>
      twoUse_small_input x hx hp hq hr (Or.inl (by simpa using (show a≤1 by omega)))

/-- The two-use implication on the full finite stochastic-row space. All the
conditioning on the weight and the optimizing input takes place after the
choice of a single null set. -/
theorem almostEvery_twoUse_of_normalizedCovers {A B O : Type*}
    [Fintype A] [Fintype B] [Fintype O] [Nonempty A] [Nonempty B]
    (covers : normalizedCovers O) (α : Ioc (0:ℝ) 1)
    (hsize : Fintype.card A + Fintype.card B - 1 ≤ Fintype.card (Option O)) :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x, ∀ p q, IsPMF p → IsPMF q →
      productObjective (channel x hx) α p q = weightedCapacity (channel x hx) α →
      outputRankCondition (channel x hx) p q → twoUseCondition (channel x hx) p q := by
  classical
  let a := Fintype.card A - 1
  let b := Fintype.card B - 1
  have hA := Fintype.card_pos (α := A)
  have hB := Fintype.card_pos (α := B)
  let e : Option (Fin a) ≃ A := Fintype.equivOfCardEq (by simp [a]; omega)
  let f : Option (Fin b) ≃ B := Fintype.equivOfCardEq (by simp [b]; omega)
  have hd : a+b≤Fintype.card O := by
    rw [Fintype.card_option] at hsize
    dsimp [a,b]; omega
  have hr := implication_of_relabel e f α (on_options covers a b hd α)
  filter_upwards [hr,almostEvery_nonzero_entries (A := A) (B := B) (O := O)] with x hx hp
  exact fun hv => hx hv (fun i y => (hv i y).lt_of_ne (hp i y).symm)

end
end DMMAC.Genericity.TwoUse