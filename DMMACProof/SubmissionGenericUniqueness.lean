import DMMACProof.SubmissionGenericUniqueCritical
import DMMACProof.SubmissionGenericUniqueWitness

/-! # Generic uniqueness of the product maximizer at the sharp threshold -/
namespace DMMAC.Genericity
open InfoTheory MeasureTheory
open scoped BigOperators
open Classical
noncomputable section

variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O] [Nonempty A] [Nonempty B]

/-- For every fixed admissible weight, outside a Lebesgue-null set of channel
coordinates, a maximizing product law that gives both users positive corner
rates is the unique maximizer. The competing law may be on any face. -/
theorem ae_unique_maximizer (α : Set.Ioc (0:ℝ) 1)
    (hcard : Fintype.card A + Fintype.card B ≤ Fintype.card O + 2) :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x,
      ∀ (p : A → ℝ) (q : B → ℝ), IsPMF p → IsPMF q →
      productObjective (channel x hx) α p q = weightedCapacity (channel x hx) α →
      0 < (productCorner (channel x hx) p q).1 → 0 < (productCorner (channel x hx) p q).2 →
      IsUniqueProductMaximizer (channel x hx) α p q := by
  by_cases hn : Nonempty O
  · let o := Classical.choice hn
    have hall : ∀ᵐ x : Coordinates A B O ∂volume, ∀ (i l : A) (j k : B),
        i ≠ l → j ≠ k → Fintype.card A+Fintype.card B=Fintype.card O+2 →
        ∀ hx : valid x, ∀ (p p' : A → ℝ) (q q' : B → ℝ),
        IsPMF p → IsPMF p' → IsPMF q → IsPMF q' →
        (∀ a,0<p a) → (∀ a,0<p' a) → (∀ b,0<q b) → (∀ b,0<q' b) →
        productObjective (channel x hx) α p q = weightedCapacity (channel x hx) α →
        productObjective (channel x hx) α p' q' = weightedCapacity (channel x hx) α →
        ¬ 0 < p i*p' l-p l*p' i := by
      iterate 7 (apply ae_all_iff.mpr; intro _)
      rename_i i l j k hil hjk hd
      exact avoids_critical_interior_tie i l j k α hil hjk hd (critical_witness α i l hil j k hjk o)
    filter_upwards [hall,ae_tie_requires_equality_and_interior α o hcard,ae_pivots_at_tie α o hcard]
      with x hex hboundary hpivot
    intro hx p q hp hq ha h₁ h₂
    refine ⟨hp,hq,ha,?_⟩
    intro p' q' hp' hq' ha'
    by_contra he
    have hd : ¬(p=p' ∧ q=q') := fun h => he ⟨h.1.symm,h.2.symm⟩
    obtain ⟨hcard',hpos,hpos',hposQ,hposQ'⟩ := hboundary hx p p' q q' hp hq hp' hq' ha ha' h₁ h₂ hd
    obtain ⟨i,l,j,k,hjk,_,_,_,_,hm⟩ := hpivot hx p p' q q' hp hq hp' hq' ha ha' h₁ h₂ hd
    have hil : i≠l := by rintro rfl; simp at hm
    rcases lt_or_gt_of_ne hm with hneg | hposm
    · exact hex l i j k hil.symm hjk hcard' hx p p' q q' hp hp' hq hq' hpos hpos' hposQ hposQ'
        ha ha' (by linarith only [hneg])
    · exact hex i l j k hil hjk hcard' hx p p' q q' hp hp' hq hq' hpos hpos' hposQ hposQ'
        ha ha' hposm
  · let : IsEmpty O := not_nonempty_iff.mp hn
    apply Filter.Eventually.of_forall
    intro x hx p q hp hq ha h₁ h₂
    obtain ⟨⟨a,a',haa,_,_⟩,⟨b,b',hbb,_,_⟩⟩ := corner_supports (channel x hx) hp hq h₁ h₂
    have hA := Fintype.one_lt_card_iff.mpr ⟨a,a',haa⟩
    have hB := Fintype.one_lt_card_iff.mpr ⟨b,b',hbb⟩
    simp only [Fintype.card_eq_zero] at hcard
    omega

end
end DMMAC.Genericity

