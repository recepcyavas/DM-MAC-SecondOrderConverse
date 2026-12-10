import DMMACProof.SubmissionGenericRankCompleteRows
import DMMACProof.SubmissionGenericRankInterior
import DMMACProof.SubmissionGenericUniqueness

/-! Generic one-use identifiability at optimizing inputs of arbitrary
support. The optimizer is selected on the active rectangle before applying
Fubini to the remaining rows. -/
namespace DMMAC.Genericity
open InfoTheory MeasureTheory Finset
open Classical
noncomputable section
variable {I J O A B : Type*} [Fintype I] [Fintype J] [Fintype O] [Fintype A] [Fintype B]

private theorem ae_on_active {S : Finset (Option I)} {T : Finset (Option J)}
    {P : Coordinates S T O → Prop} (h : ∀ᵐ a ∂volume, P a) :
    ∀ᵐ x : Coordinates (Option I) (Option J) O ∂volume, P (breakRows S T x).1 :=
  (breakRows_preserves_volume S T).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Remaining S T O)))).ae h)

private theorem ae_fixed_support_rank (α : Set.Ioc (0:ℝ) 1)
    (hd : Fintype.card I+Fintype.card J ≤ Fintype.card O)
    (hbin : InteriorRankAE (Fin 2) (Fin 2) (Fin 2) α)
    (S : Finset (Option I)) (T : Finset (Option J)) (hS : 2 ≤ S.card) (hT : 2 ≤ T.card) :
    ∀ᵐ x : Coordinates (Option I) (Option J) O ∂volume, ∀ hW : ∀ i y, 0 < entry x i y,
      ∀ p q, IsPMF p → IsPMF q → (∀ a, a∈S ↔ 0 < p a) → (∀ b, b∈T ↔ 0 < q b) →
      productObjective (channel x (fun i y => (hW i y).le)) α.1 p q =
        weightedCapacity (channel x (fun i y => (hW i y).le)) α →
      0 < (productCorner (channel x (fun i y => (hW i y).le)) p q).1 →
      0 < (productCorner (channel x (fun i y => (hW i y).le)) p q).2 →
      outputRankCondition (channel x (fun i y => (hW i y).le)) p q := by
  let : Nonempty S := (card_pos.mp (by omega : 0 < S.card)).coe_sort
  let : Nonempty T := (card_pos.mp (by omega : 0 < T.card)).coe_sort
  have hd' : Fintype.card S+Fintype.card T ≤ Fintype.card O+2 := by
    have h1 := S.card_le_univ
    have h2 := T.card_le_univ
    simp only [Fintype.card_coe,Fintype.card_option] at *
    omega
  obtain ⟨g,hg,hmax⟩ := measurable_optimizer (A := S) (B := T) (O := O) α
  have hfull := ae_rank_complete_support S T g hg hd
  have hUni := ae_on_active (S := S) (T := T) (ae_unique_maximizer α hd')
  have hAct := ae_on_active (S := S) (T := T) (interiorRank_of_binary_ternary α
    (by simpa using hS) (by simpa using hT) hd' hbin)
  filter_upwards [hfull,hUni,hAct] with x hfull hUni hAct
  intro hW p q hp hq hs ht hopt h1 h2
  let a := (breakRows S T x).1
  have ha (r : S × T) (y : Option O) : 0 < entry a r y := hW (r.1.1,r.2.1) y
  let wx := channel x (fun i y => (hW i y).le)
  let wa := channel a (fun i y => (ha i y).le)
  have hwa : restrictMAC wx S T = wa := rfl
  let P := fun i : S => p i.1
  let Q := fun i : T => q i.1
  have hsz (i : Option I) (hn : i∉S) : p i=0 := le_antisymm
    (le_of_not_gt fun hh => hn ((hs i).mpr hh)) (hp.nonneg i)
  have htz (j : Option J) (hn : j∉T) : q j=0 := le_antisymm
    (le_of_not_gt fun hh => hn ((ht j).mpr hh)) (hq.nonneg j)
  have hP : IsPMF P := pmf_restrict_support S hp hsz
  have hQ : IsPMF Q := pmf_restrict_support T hq htz
  have heP : zeroExtend S P=p := by funext i; by_cases hi : i∈S <;> simp [zeroExtend,P,hi,hsz]
  have heQ : zeroExtend T Q=q := by funext i; by_cases hi : i∈T <;> simp [zeroExtend,Q,hi,htz]
  have hop : productObjective wa α.1 P Q=weightedCapacity wa α :=
    restricted_optimal wx S T α hP hQ (by simpa only [heP,heQ] using hopt)
  have hcorner : productCorner wx p q=productCorner wa P Q := by
    rw [← heP,← heQ]
    exact restricted_corner wx S T hP hQ
  change 0 < (productCorner wx p q).1 at h1
  change 0 < (productCorner wx p q).2 at h2
  rw [hcorner] at h1 h2
  have hu := hUni (fun i y => (ha i y).le) P Q hP hQ hop h1 h2
  have hmatch := hu.unique (g a).2.1 (g a).2.2 (hmax a (fun i y => (ha i y).le))
  have hr := hAct ha P Q hP hQ (fun i => (hs i.1).mp i.2) (fun i => (ht i.1).mp i.2) hop
  have hc := hfull (fun i y => (hW i y).le)
  change outputRankCondition (restrictMAC wx S T) (g a).1.1 (g a).1.2 →
    outputRankCondition wx (zeroExtend S (g a).1.1) (zeroExtend T (g a).1.2) at hc
  rw [hwa,hmatch.1,hmatch.2,heP,heQ] at hc
  exact hc hr

theorem ae_positive_corner_rank_options (α : Set.Ioc (0:ℝ) 1)
    (hd : Fintype.card I+Fintype.card J ≤ Fintype.card O)
    (hbin : InteriorRankAE (Fin 2) (Fin 2) (Fin 2) α) :
    ∀ᵐ x : Coordinates (Option I) (Option J) O ∂volume, ∀ hW : ∀ i y, 0 < entry x i y,
      ∀ p q, IsPMF p → IsPMF q →
      productObjective (channel x (fun i y => (hW i y).le)) α.1 p q =
        weightedCapacity (channel x (fun i y => (hW i y).le)) α →
      0 < (productCorner (channel x (fun i y => (hW i y).le)) p q).1 →
      0 < (productCorner (channel x (fun i y => (hW i y).le)) p q).2 →
      outputRankCondition (channel x (fun i y => (hW i y).le)) p q := by
  have h (S : Finset (Option I)) (T : Finset (Option J)) : ∀ᵐ x : Coordinates (Option I) (Option J) O ∂volume,
      ∀ hS : 2 ≤ S.card, ∀ hT : 2 ≤ T.card, ∀ hW : ∀ i y, 0 < entry x i y,
      ∀ p q, IsPMF p → IsPMF q → (∀ a, a∈S ↔ 0 < p a) → (∀ b, b∈T ↔ 0 < q b) →
      productObjective (channel x (fun i y => (hW i y).le)) α.1 p q =
        weightedCapacity (channel x (fun i y => (hW i y).le)) α →
      0 < (productCorner (channel x (fun i y => (hW i y).le)) p q).1 →
      0 < (productCorner (channel x (fun i y => (hW i y).le)) p q).2 →
      outputRankCondition (channel x (fun i y => (hW i y).le)) p q := by
    by_cases hS : 2 ≤ S.card
    · by_cases hT : 2 ≤ T.card
      · exact (ae_fixed_support_rank α hd hbin S T hS hT).mono fun _ h _ _ => h
      · exact Filter.Eventually.of_forall fun _ _ h => (hT h).elim
    · exact Filter.Eventually.of_forall fun _ h => (hS h).elim
  filter_upwards [ae_all_iff.mpr fun S => ae_all_iff.mpr (h S)] with x hx
  intro hW p q hp hq opt h1 h2
  let S := univ.filter fun i => 0 < p i
  let T := univ.filter fun i => 0 < q i
  obtain ⟨⟨a,a',haa,ha,ha'⟩,⟨b,b',hbb,hb,hb'⟩⟩ := corner_supports _ hp hq h1 h2
  have hs : 1 < S.card := one_lt_card.mpr ⟨a,by simpa [S],a',by simpa [S],haa⟩
  have ht : 1 < T.card := one_lt_card.mpr ⟨b,by simpa [T],b',by simpa [T],hbb⟩
  exact hx S T hs ht hW p q hp hq (fun i => by simp [S]) (fun j => by simp [T]) opt h1 h2

/-- The one-use part of the sharp genericity theorem on arbitrary finite
input alphabets. The binary-ternary interior case is supplied by the
dedicated section of the proof. -/
theorem ae_rank_at_optimizers [Nonempty A] [Nonempty B] (α : Set.Ioc (0:ℝ) 1)
    (hd : Fintype.card A+Fintype.card B ≤ Fintype.card O+2)
    (hbin : InteriorRankAE (Fin 2) (Fin 2) (Fin 2) α) :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x, ∀ p q, IsPMF p → IsPMF q →
      productObjective (channel x hx) α.1 p q = weightedCapacity (channel x hx) α →
      0 < (productCorner (channel x hx) p q).1 → 0 < (productCorner (channel x hx) p q).2 →
      outputRankCondition (channel x hx) p q := by
  let I := Fin (Fintype.card A-1)
  let J := Fin (Fintype.card B-1)
  have hi : Fintype.card I=Fintype.card A-1 := Fintype.card_fin _
  have hj : Fintype.card J=Fintype.card B-1 := Fintype.card_fin _
  have ha := Fintype.card_pos (α := A)
  have hb := Fintype.card_pos (α := B)
  let e : Option I ≃ A := Fintype.equivOfCardEq (by simp [hi]; omega)
  let f : Option J ≃ B := Fintype.equivOfCardEq (by simp [hj]; omega)
  have hd' : Fintype.card I+Fintype.card J ≤ Fintype.card O := by omega
  have h := (Relabel.measurePreserving_pull (O := O) e f).quasiMeasurePreserving.ae
    (ae_positive_corner_rank_options α hd' hbin)
  filter_upwards [h,almostEvery_nonzero_entries (A := A) (B := B) (O := O)] with x hh hn
  intro hx p q hp hq hop h1 h2
  let W := channel x hx
  have hpos (r : Option I × Option J) (y : Option O) : 0 < entry (Relabel.pull e f x) r y := by
    rw [Relabel.entry_pull]
    exact lt_of_le_of_ne (hx _ _) (Ne.symm (hn _ _))
  have hw := Relabel.channel_pull_coordinates e f hx
  have h0 := Relabel.product_objective e f W 0 hp hq
  have hs := Relabel.product_objective e f W 1 hp hq
  simp only [productObjective,sub_zero,sub_self,one_mul,zero_mul,zero_add,add_zero] at h0 hs
  have hcorner : productCorner (Relabel.channelPull e f W) (p ∘ e) (q ∘ f) = productCorner W p q := by
    simp [productCorner,h0,hs]
  apply (Relabel.rank e f W p q).mp
  rw [← hw]
  apply hh hpos (p ∘ e) (q ∘ f) (Relabel.pmf e hp) (Relabel.pmf f hq)
  · rw [hw,Relabel.product_objective e f W _ hp hq,Relabel.capacity]
    exact hop
  · rw [hw,hcorner]; exact h1
  · rw [hw,hcorner]; exact h2

end
end DMMAC.Genericity

