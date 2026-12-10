import DMMACProof.SubmissionGenericRankProjection
import DMMACProof.SubmissionGenericRankThreeRows

/-! The one-use rank on rectangles having precisely two columns, including
the three-by-two case at four outputs. -/
namespace DMMAC.Genericity
open InfoTheory Real MeasureTheory Filter
open Classical
noncomputable section
variable {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]

theorem ae_interior_rank_two_columns (hi : 2 ≤ Fintype.card I) (hj : Fintype.card J=1)
    (α : Set.Ioc (0:ℝ) 1) (hd : Fintype.card I+Fintype.card J ≤ Fintype.card O) :
    ∀ᵐ x : Coordinates (Option I) (Option J) O ∂volume, ∀ m : MarginalCoords I J,
      ∀ hz : interiorPoint (x,m), objectiveChart α.1 (x,m) =
        weightedCapacity (channel x (fun i y => (hz.1 i y).le)) α →
      outputRankCondition (channel x (fun i y => (hz.1 i y).le))
        (leftMarginal 1 m) (rightMarginal 1 m) := by
  have hb : Fintype.card (Option J)=2 := by simp [hj]
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let : Nontrivial (Option J) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let : Nontrivial O := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a,b,hab⟩ := exists_pair_ne (Option J)
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  obtain ⟨o,o',hoo⟩ := exists_pair_ne O
  have hsize : Fintype.card I+Fintype.card (Option J)+Fintype.card O+1 <
      Fintype.card (Option J)*Fintype.card O+Fintype.card O := by rw [hb]; omega
  filter_upwards [ae_rank_if_noMultiplier α hd,
    ae_exclude_three_multipliers hab α.1 α.2.1 hsize,
    ae_logit_differences_independent (A := Option I) (B := Option J) hoo] with s hreg hthree hind
  intro m hz he
  apply hreg m hz he
  intro R Q x u y v η hpc hqc hmul
  let W := entry s
  let p := leftMarginal 1 m
  let q := rightMarginal 1 m
  let C := fun b o => (1-α.1)*logOdds (mixRow p (fun i => W (i,b))) o+α.1*Q o
  have hW : IsChannel W := (channel s (fun i y => (hz.1 i y).le)).stochastic
  have hc (b : Option J) : mixRow p (fun i => W (i,b)) = rowMixture s (columnWeight p b) :=
    funext fun z => (combined_column s p b z).symm
  have hm : columnMultiplier (fun i b => logOdds (W (i,b))) C R x u y v η := by
    intro i b k
    simpa only [C,hc,W,p] using hmul i b k
  have hn := hthree W hW hz.1 (fun _ _ => rfl) p (interiorPoint_pmfs hz).1 hz.2.1 R Q x u y v η hm
  have rep {a₀ a₁ : Option I} (hn : a₁≠a₀) (he : x a₁=x a₀) : x=0 ∧ y=0 :=
    repeated_multiplier_zero p q hz.2.1 (interiorPoint_pmfs hz).2 (fun i b => logOdds (W (i,b))) C
      R x u y v η hpc hqc (hind W hW hz.1 (fun _ _ => rfl)) hm hn he
  by_cases h1 : x (some i)=x none
  · exact rep (Option.some_ne_none _) h1
  by_cases h2 : x (some j)=x none
  · exact rep (Option.some_ne_none _) h2
  exact rep (fun h => hij (Option.some_injective _ h).symm) (hn none (some i) (some j) h1 h2)

end
end DMMAC.Genericity

