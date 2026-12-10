import DMMACProof.SubmissionGenericity
import DMMACProof.SubmissionConverse
import DMMACProof.SubmissionIncidenceAssembly
import DMMACProof.SubmissionGenericUniqueness
import DMMACProof.SubmissionGenericOneUse

/-! Statement of the separate December 8 sharp-alphabet note, and its link
to the operational converse. The null exceptional set is in free channel-row
coordinates and may depend on the weight. -/
namespace DMMAC.Genericity
open MeasureTheory Filter
open scoped Topology Asymptotics
noncomputable section

variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O] [Nonempty A] [Nonempty B]

/-- Conditions on the chosen maximizing pair in the genericity remark.
The existence of a different maximizing pair is allowed by these premises. -/
structure PositiveCornerMaximizer (W : Channel A B (Option O)) (α : Set.Ioc (0:ℝ) 1)
    (p : A → ℝ) (q : B → ℝ) : Prop where
  first_pmf : InfoTheory.IsPMF p
  second_pmf : InfoTheory.IsPMF q
  attains : productObjective W α.1 p q = weightedCapacity W α
  first_rate : 0 < (productCorner W p q).1
  second_rate : 0 < (productCorner W p q).2

/-- The sufficient-threshold assertion of the note, expressed as an a.e.
implication for a fixed weight. The output alphabet has one omitted coordinate. -/
def SharpAlphabetStatement (A B O : Type*) [Fintype A] [Fintype B] [Fintype O]
    [Nonempty A] [Nonempty B] (α : Set.Ioc (0:ℝ) 1) : Prop :=
  2 ≤ Fintype.card A → 2 ≤ Fintype.card B →
  Fintype.card A + Fintype.card B - 1 ≤ Fintype.card (Option O) →
  ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x, ∀ p q,
    PositiveCornerMaximizer (channel x hx) α p q →
    (∀ i y, 0 < (channel x hx).transition i y) ∧
    IsUniqueProductMaximizer (channel x hx) α p q ∧ positiveGap (channel x hx) p q ∧
    outputRankCondition (channel x hx) p q ∧ twoUseCondition (channel x hx) p q

/-- The threshold is necessary for the stacked rank, including on a proper
face of either input simplex. -/
theorem below_threshold_rank_impossible {Y : Type*} [Fintype Y] [Nonempty Y]
    (W : Channel A B Y) (p : A → ℝ) (q : B → ℝ)
    (hm : Fintype.card Y < Fintype.card A + Fintype.card B - 1) :
    ¬outputRankCondition W p q := fun hr => hm.not_ge (outputRank_card W hr)

/-- Combine the exceptional sets for the same fixed weight, before quantifying
over the maximizing input. -/
theorem sharp_of_one_use (α : Set.Ioc (0:ℝ) 1)
    (rankAtOpt : Fintype.card A + Fintype.card B - 1 ≤ Fintype.card (Option O) →
      ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x, ∀ p q,
        PositiveCornerMaximizer (channel x hx) α p q → outputRankCondition (channel x hx) p q) :
    SharpAlphabetStatement A B O α := by
  intro ha hb hm
  have hd : Fintype.card A + Fintype.card B ≤ Fintype.card O + 2 := by
    simp only [Fintype.card_option] at hm
    omega
  obtain ⟨o⟩ : Nonempty O := Fintype.card_pos_iff.mp (by omega)
  filter_upwards [almostEvery_positive_and_gap (A := A) (B := B) o,
    ae_unique_maximizer α hd,rankAtOpt hm,
    TwoUse.almostEvery_twoUse_of_normalizedCovers (A := A) (B := B)
      (Congruence.all_normalized_covers O) α hm] with x hpg hu hr ht
  intro hx p q h
  have hR := hr hx p q h
  exact ⟨(hpg hx).1, hu hx p q h.first_pmf h.second_pmf h.attains h.first_rate h.second_rate,
    (hpg hx).2 p q h.first_pmf h.second_pmf h.first_rate h.second_rate,hR,
    ht hx p q h.first_pmf h.second_pmf h.attains hR⟩

/-- The December 8 sharp-threshold theorem. Each fixed weight has one null
exceptional set of channel rows. The input law and its support are chosen
after the channel. -/
theorem sharpAlphabet (A B O : Type*) [Fintype A] [Fintype B] [Fintype O]
    [Nonempty A] [Nonempty B] (α : Set.Ioc (0:ℝ) 1) : SharpAlphabetStatement A B O α := by
  apply sharp_of_one_use
  intro hcard
  filter_upwards [ae_oneUse_rank (A := A) (B := B) α hcard] with x hx
  intro hvalid p q h
  exact hx hvalid p q h.first_pmf h.second_pmf h.attains h.first_rate h.second_rate

/-- The sentence after Theorem 2 for arbitrary finite nonempty inputs. If one
input alphabet is a singleton, the two strictly positive corner rates cannot occur. -/
theorem almostEvery_channel_satisfies_converse_hypotheses (α : Set.Ioc (0:ℝ) 1)
    (hsize : Fintype.card A + Fintype.card B - 1 ≤ Fintype.card (Option O)) :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x, ∀ p q,
      PositiveCornerMaximizer (channel x hx) α p q →
      (∀ i y, 0 < (channel x hx).transition i y) ∧
      IsUniqueProductMaximizer (channel x hx) α p q ∧ positiveGap (channel x hx) p q ∧
      outputRankCondition (channel x hx) p q ∧ twoUseCondition (channel x hx) p q := by
  by_cases h : 2 ≤ Fintype.card A ∧ 2 ≤ Fintype.card B
  · exact sharpAlphabet A B O α h.1 h.2 hsize
  · apply Eventually.of_forall
    intro x hx p q m
    obtain ⟨⟨i,j,hij,_,_⟩,⟨u,v,huv,_,_⟩⟩ :=
      corner_supports (channel x hx) m.first_pmf m.second_pmf m.first_rate m.second_rate
    exact (h ⟨Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨i,j,hij⟩⟩,
      Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨u,v,huv⟩⟩⟩).elim

end
end DMMAC.Genericity

