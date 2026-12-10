import DMMACProof.SubmissionGenericUnique
import DMMACProof.SubmissionGenericUniqueGradient

/-! # Pivot choices and row recovery at a tie -/
namespace DMMAC.Genericity
open InfoTheory MeasureTheory Filter Topology
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O] [Nonempty A] [Nonempty B]

omit [Nonempty A] [Nonempty B] in
private theorem ae_rows_distinct (o : O) :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ r r' : A × B, r ≠ r' → x (r,o) ≠ x (r',o) := by
  refine ae_all_iff.mpr fun r => ae_all_iff.mpr fun r' => ?_
  by_cases h : r=r'
  · exact Filter.Eventually.of_forall fun _ hn => (hn h).elim
  let f : Coordinates A B O → ℝ := fun x => x (r,o)-x (r',o)
  have ha := Literature.mityagin f (fun x =>
    ((ContinuousLinearMap.proj (R := ℝ) (r,o)).analyticAt x).sub
      ((ContinuousLinearMap.proj (R := ℝ) (r',o)).analyticAt x)) (by
    refine ⟨fun z => if z.1 = r then 1 else 0, ?_⟩
    simp [f,Ne.symm h])
  exact ha.mono fun _ hn _ => sub_ne_zero.mp hn

private theorem exists_input_minor {p p' : A → ℝ} (hp : IsPMF p) (hp' : IsPMF p') (h : p ≠ p') :
    ∃ i l, p i*p' l-p l*p' i ≠ 0 := by
  by_contra! he
  apply h
  funext i
  have hv := Finset.sum_congr (s₁ := univ) rfl fun l _ => sub_eq_zero.mp (he i l)
  simpa only [← mul_sum, ← sum_mul,hp'.sum_eq_one,hp.sum_eq_one, mul_one, one_mul] using hv

/-- A retained user-2 symbol cannot disappear at a competitor. Equal gradients
would force two distinct positive channel rows to have the same log odds. -/
private theorem active_second_of_tie (x : Coordinates A B O) (hx : ∀ r y, 0 < entry x r y)
    (o : O) (hd : ∀ r r' : A × B, r ≠ r' → x (r,o) ≠ x (r',o))
    {p p' : A → ℝ} {q q' : B → ℝ} (hq' : IsPMF q') (α : ℝ)
    (ha : ∃ i l, i ≠ l ∧ 0 < p i ∧ 0 < p l)
    (ht : ∀ r y, prodDist p q r*(logOdds (entry x r) y-columnIntercept x α p q r.2 y) =
      prodDist p' q' r*(logOdds (entry x r) y-columnIntercept x α p' q' r.2 y)) :
    ∀ j, 0 < q j → 0 < q' j := by
  intro j hj
  by_contra! hn
  have hz := (hq'.nonneg j).antisymm' hn
  obtain ⟨i,l,hil,hi,hl⟩ := ha
  have same (u : A) (hu : 0 < p u) : logOdds (entry x (u,j)) = columnIntercept x α p q j := by
    funext y
    have e := ht (u,j) y
    simp only [prodDist,hz,mul_zero,zero_mul] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_pos hu hj).ne')
  have he := (same i hi).trans (same l hl).symm
  let W := channel x (fun r y => (hx r y).le)
  have e := congrArg inverseOdds he
  rw [inverseOdds_logOdds (v := entry x (i,j)) (W.stochastic _) (hx _),
    inverseOdds_logOdds (v := entry x (l,j)) (W.stochastic _) (hx _)] at e
  exact (hd (i,j) (l,j) (by simpa using hil)) (congrFun e (some o))

/-- Every pair of distinct global maximizers with positive corner rates at the
first one admits two shared active second-user symbols and two first-user
symbols with nonzero minor. No assumption of interior input laws is used. -/
theorem ae_pivots_at_tie (α : Set.Ioc (0:ℝ) 1) (o : O)
    (hcard : Fintype.card A + Fintype.card B ≤ Fintype.card O + 2) :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x,
      ∀ (p p' : A → ℝ) (q q' : B → ℝ), IsPMF p → IsPMF q → IsPMF p' → IsPMF q' →
      productObjective (channel x hx) α p q = weightedCapacity (channel x hx) α →
      productObjective (channel x hx) α p' q' = weightedCapacity (channel x hx) α →
      0 < (productCorner (channel x hx) p q).1 → 0 < (productCorner (channel x hx) p q).2 →
      ¬ (p=p' ∧ q=q') →
      ∃ i l j k, j ≠ k ∧ 0 < q j ∧ 0 < q' j ∧ 0 < q k ∧ 0 < q' k ∧
        p i*p' l-p l*p' i ≠ 0 := by
  filter_upwards [ae_tied_gradients (A := A) (B := B) (O := O) α, ae_rows_distinct (A := A) (B := B) o,
    almostEvery_nonzero_entries (A := A) (B := B) (O := O), ae_output_injective_in_second hcard]
    with x hgrad hdistinct hn hinj
  intro hx p p' q q' hp hq hp' hq' hc hc' h₁ h₂ hd
  have hpne : p ≠ p' := by
    rintro rfl
    apply hd
    refine ⟨rfl,hinj p q q' hp hq hq' ?_⟩
    have e := sameFirst_optimal_output (channel x hx) α hp hq hq' hc hc'
    intro y
    simpa only [Fintype.sum_prod_type,outputLaw_eq_sum,channel,entry] using congrFun e (some y)
  obtain ⟨i,l,hminor⟩ := exists_input_minor hp hp' hpne
  obtain ⟨hfirst,⟨j,k,hjk,hj,hk⟩⟩ := corner_supports (channel x hx) hp hq h₁ h₂
  have hs := active_second_of_tie x (fun r y => (hx r y).lt_of_ne (hn r y).symm)
    o hdistinct hq' α hfirst (hgrad hx p p' q q' hp hq hp' hq' hc hc')
  exact ⟨i,l,j,k,hjk,hj,hs j hj,hk,hs k hk,hminor⟩

end
end DMMAC.Genericity

