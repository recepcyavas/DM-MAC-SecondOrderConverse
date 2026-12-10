import DMMACProof.SubmissionGenericGeometry
import DMMACProof.SubmissionGenericUniqueRecovery
import DMMACProof.SubmissionGenericUniqueRegularity

/-! # The dimension of the tied-gradient locus

All four input laws are parametrized on their actual faces. Two entire
output rows are reconstructed from the retained channel and the four laws.
-/
namespace DMMAC.Genericity
open InfoTheory MeasureTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O] [Nonempty A] [Nonempty B]

/-- Entries in `s` are independent simplex coordinates. One distinct
reference entry is determined by normalization, and other entries vanish. -/
def fillFace (s : Finset A) (base : A) (t : s → ℝ) (i : A) : ℝ :=
  if i=base then 1-∑ a, t a else if h : i ∈ s then t ⟨i,h⟩ else 0

private theorem fillFace_values (s : Finset A) (base : A) (hb : base ∉ s)
    {p : A → ℝ} (hp : IsPMF p) (hs : ∀ i, i ≠ base → i ∉ s → p i=0) :
    fillFace s base (fun i => p i.val) = p := by
  funext i
  by_cases hi : i=base
  · subst i
    have he : (∑ a ∈ insert base s, p a) = ∑ a, p a :=
      sum_subset (subset_univ _) fun a _ ha => hs a (fun e => ha (e ▸ mem_insert_self _ _))
        (by intro h; exact ha (mem_insert_of_mem h))
    rw [sum_insert hb,hp.sum_eq_one] at he
    have es : (∑ a : s, p a.val) = ∑ a ∈ s, p a :=
      (Finset.sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl) p).symm
    simp only [fillFace, if_true, es]
    linarith
  · by_cases h : i ∈ s <;> simp [fillFace,hi,h,hs]

/-- Parameter index type for a fixed choice of omitted rows and four input faces. -/
abbrev TieParameters (O : Type*) (i l : A) (k : B) (s s' : Finset A) (t t' : Finset B) :=
  ({r : A × B // r ≠ (i,k) ∧ r ≠ (l,k)} × O) ⊕ (s ⊕ (s' ⊕ (t ⊕ t')))

section Chart
variable (i l : A) (j k : B) (s s' : Finset A) (t t' : Finset B)
local notation "Idx" => TieParameters O i l k s s' t t'
private def retainedCoordinates (z : Idx → ℝ) : Coordinates A B O :=
  fun ro => if h : ro.1 ≠ (i,k) ∧ ro.1 ≠ (l,k) then z (.inl (⟨ro.1,h⟩,ro.2)) else 0

private def faceP (z : Idx → ℝ) := fillFace s i (fun a => z (.inr (.inl a)))
private def faceP' (z : Idx → ℝ) := fillFace s' l (fun a => z (.inr (.inr (.inl a))))
private def faceQ (z : Idx → ℝ) := fillFace t j (fun b => z (.inr (.inr (.inr (.inl b)))))
private def faceQ' (z : Idx → ℝ) := fillFace t' k (fun b => z (.inr (.inr (.inr (.inr b)))))

private def realize (α : ℝ) (z : Idx → ℝ) : Coordinates A B O :=
  reconstructTwoRows (retainedCoordinates i l k s s' t t' z) α
    (faceP i l k s s' t t' z) (faceP' i l k s s' t t' z)
    (faceQ i l j k s s' t t' z) (faceQ' i l k s s' t t' z) i l j k

private def regularDomain : Set (Idx → ℝ) := {z | RegularTwoRows
  (retainedCoordinates i l k s s' t t' z) (faceP i l k s s' t t' z)
  (faceP' i l k s s' t t' z) (faceQ i l j k s s' t t' z)
  (faceQ' i l k s s' t t' z) i l j k}

private theorem analytic_fill {I X : Type*} [Fintype X] [Fintype I]
    (s : Finset X) (b : X) (f : (I → ℝ) → s → ℝ) (z : I → ℝ)
    (h : ∀ a, AnalyticAt ℝ (fun u => f u a) z) (x : X) :
    AnalyticAt ℝ (fun u => fillFace s b (f u) x) z := by
  by_cases e : x=b
  · simp only [fillFace,ite_eq_left e]
    exact analyticAt_const.sub (univ.analyticAt_fun_sum fun a _ => h a)
  · by_cases h' : x∈s
    · simp only [fillFace,ite_eq_right e,dite_eq_left h']
      exact h _
    · simp only [fillFace,ite_eq_right e,dite_eq_right h']
      exact analyticAt_const

private theorem realize_differentiable (α : ℝ) :
    DifferentiableOn ℝ (realize (O := O) i l j k s s' t t' α)
      (regularDomain i l j k s s' t t') := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_pi.mpr
  intro ro
  apply AnalyticAt.differentiableAt
  apply analytic_reconstructTwoRows α _ _ _ _ _ hz
  · rintro ⟨r,y⟩
    unfold retainedCoordinates
    split_ifs
    · exact (ContinuousLinearMap.proj (R := ℝ) _).analyticAt z
    · exact analyticAt_const
  all_goals
    intro a
    apply analytic_fill
    intro n
    exact (ContinuousLinearMap.proj (R := ℝ) _).analyticAt z

private def encode (x : Coordinates A B O) (p p' : A → ℝ) (q q' : B → ℝ) : Idx → ℝ :=
  Sum.elim (fun ro => x (ro.1.val,ro.2)) (Sum.elim (fun a => p a.val)
    (Sum.elim (fun a => p' a.val) (Sum.elim (fun b => q b.val) (fun b => q' b.val))))

/-- The chart dimension is the retained output coordinates plus precisely one
coordinate less than the support size of each of the four input laws. -/
theorem card_tieParameters (hil : i ≠ l) :
    Fintype.card (TieParameters O i l k s s' t t') =
      (Fintype.card A*Fintype.card B-2)*Fintype.card O + (s.card+s'.card+t.card+t'.card) := by
  let S : Finset (A × B) := {(i,k),(l,k)}
  have hs : Fintype.card {r : A × B // r≠(i,k) ∧ r≠(l,k)} = Sᶜ.card := by
    exact Fintype.card_of_subtype Sᶜ (by simp [S])
  have hc : S.card = 2 := by simp [S,hil]
  rw [Finset.card_compl,hc,Fintype.card_prod] at hs
  simp only [TieParameters,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe]
  rw [hs]
  omega

/-- Every channel tie is represented by the reconstruction chart, for any
choice of faces containing all its nonzero entries. -/
private theorem in_chart (α : Set.Ioc (0:ℝ) 1) (x : Coordinates A B O)
    (hx : ∀ r y, 0 < entry x r y) {p p' : A → ℝ} {q q' : B → ℝ}
    (hp : IsPMF p) (hp' : IsPMF p') (hq : IsPMF q) (hq' : IsPMF q')
    (hjk : j ≠ k) (hminor : p i*p' l-p l*p' i ≠ 0)
    (hj : q j ≠ 0) (hj' : q' j ≠ 0) (hk : q k ≠ 0) (hk' : q' k ≠ 0)
    (hs : i ∉ s) (hs' : l ∉ s') (ht : j ∉ t) (ht' : k ∉ t')
    (hps : ∀ a, a ≠ i → a ∉ s → p a=0) (hps' : ∀ a, a ≠ l → a ∉ s' → p' a=0)
    (hqt : ∀ b, b ≠ j → b ∉ t → q b=0) (hqt' : ∀ b, b ≠ k → b ∉ t' → q' b=0)
    (hgrad : ∀ r o, prodDist p q r*(logOdds (entry x r) o-columnIntercept x α p q r.2 o) =
      prodDist p' q' r*(logOdds (entry x r) o-columnIntercept x α p' q' r.2 o)) :
    x ∈ realize i l j k s s' t t' α '' regularDomain i l j k s s' t t' := by
  let z := encode i l k s s' t t' x p p' q q'
  have E : retainedCoordinates i l k s s' t t' z = eraseTwoRows x i l k := by
    funext ro
    by_cases h : ro.1=(i,k) <;> by_cases h' : ro.1=(l,k) <;>
      simp [retainedCoordinates,eraseTwoRows,z,encode,h,h']
  have P : faceP i l k s s' t t' z = p := fillFace_values s i hs hp hps
  have P' : faceP' i l k s s' t t' z = p' := fillFace_values s' l hs' hp' hps'
  have Q : faceQ i l j k s s' t t' z = q := fillFace_values t j ht hq hqt
  have Q' : faceQ' i l k s s' t t' z = q' := fillFace_values t' k ht' hq' hqt'
  refine ⟨z, ?_, ?_⟩
  · change RegularTwoRows _ _ _ _ _ i l j k
    rw [E,P,P',Q,Q']
    refine ⟨?_,?_,?_,?_,hminor,hj,hj',hk,hk'⟩
    · simpa only [erase_other x i l hjk i] using hx (i,j)
    · simpa only [erase_other x i l hjk l] using hx (l,j)
    · rw [erase_column_mixture x p i l hjk]
      exact rowMixture_positive x hx (column_pmf hp j)
    · rw [erase_column_mixture x p' i l hjk]
      exact rowMixture_positive x hx (column_pmf hp' j)
  · simp only [realize,E,P,P',Q,Q']
    exact reconstructTwoRows_eq x hx α hp hp' hq hq' hjk hminor hj hj' hk hk' hgrad

private theorem avoids_small_chart (α : ℝ) :
    ∀ᵐ x : Coordinates A B O ∂volume,
      Fintype.card (TieParameters O i l k s s' t t') < Fintype.card ((A × B) × O) →
      x ∉ realize i l j k s s' t t' α '' regularDomain i l j k s s' t t' := by
  by_cases hd : Fintype.card (TieParameters O i l k s s' t t') < Fintype.card ((A × B) × O)
  · have hn := image_null_of_lower_dimension _ _ (realize_differentiable i l j k s s' t t' α) hd
    have he : ∀ᵐ x : Coordinates A B O ∂volume, x ∉ realize i l j k s s' t t' α '' regularDomain i l j k s s' t t' := by
      simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hn
    exact he.mono fun _ h _ => h
  · exact Filter.Eventually.of_forall fun _ h => (hd h).elim

end Chart
private def usedExcept (p : A → ℝ) (i : A) : Finset A :=
  univ.filter (fun a => a ≠ i ∧ p a ≠ 0)

private theorem usedExcept_bound (p : A → ℝ) (i : A) :
    (usedExcept p i).card ≤ Fintype.card A - 1 := by
  have h : usedExcept p i ⊆ univ.erase i := by intro a ha; simpa [usedExcept] using (mem_filter.mp ha).2.1
  simpa using card_le_card h

private theorem usedExcept_bound_strict (p : A → ℝ) (i : A) (hi : p i ≠ 0)
    (hz : ∃ a, p a = 0) : (usedExcept p i).card < Fintype.card A - 1 := by
  obtain ⟨a,ha⟩ := hz
  have hai : a ≠ i := by rintro rfl; exact hi ha
  have sub : usedExcept p i ⊆ univ.erase i := by
    intro a' ha'
    simpa [usedExcept] using (mem_filter.mp ha').2.1
  have e := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq => by
    have hin : a ∈ univ.erase i := by simp [hai]
    rw [← eq] at hin
    simpa [usedExcept,ha] using hin⟩)
  simpa using e

private theorem missing_face (p : A → ℝ) (i : A) (a : A) (hi : a≠i) (ha : a ∉ usedExcept p i) :
    p a=0 := by simpa [usedExcept,hi] using ha

private theorem chooses_minor {p p' : A → ℝ} (hp : IsPMF p) (hp' : IsPMF p') {i l : A}
    (hm : p i*p' l-p l*p' i ≠ 0) :
    ∃ i l, p i ≠ 0 ∧ p' l ≠ 0 ∧ p i*p' l-p l*p' i ≠ 0 := by
  by_cases e : p i*p' l = 0
  · have h : p l*p' i ≠ 0 := by intro en; exact hm (by rw [e,en,sub_self])
    exact ⟨l,i,(mul_ne_zero_iff.mp h).1,(mul_ne_zero_iff.mp h).2,
      fun he => hm (by linarith only [he])⟩
  · exact ⟨i,l,(mul_ne_zero_iff.mp e).1,(mul_ne_zero_iff.mp e).2,hm⟩

/-- At the sharp threshold, two distinct maximizers with positive corner
rates at one of them can occur almost surely only in the critical equality
case with all four input marginals interior. In particular, for a strictly
larger output alphabet the optimizer is unique. -/
theorem ae_tie_requires_equality_and_interior (α : Set.Ioc (0:ℝ) 1) (o : O)
    (hcard : Fintype.card A + Fintype.card B ≤ Fintype.card O + 2) :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x,
      ∀ (p p' : A → ℝ) (q q' : B → ℝ), IsPMF p → IsPMF q → IsPMF p' → IsPMF q' →
      productObjective (channel x hx) α p q = weightedCapacity (channel x hx) α →
      productObjective (channel x hx) α p' q' = weightedCapacity (channel x hx) α →
      0 < (productCorner (channel x hx) p q).1 → 0 < (productCorner (channel x hx) p q).2 →
      ¬ (p=p' ∧ q=q') →
      Fintype.card A + Fintype.card B = Fintype.card O + 2 ∧
        (∀ a, 0 < p a) ∧ (∀ a, 0 < p' a) ∧ (∀ b, 0 < q b) ∧ ∀ b, 0 < q' b := by
  have hall : ∀ᵐ x : Coordinates A B O ∂volume, ∀ i l j k s s' t t',
      Fintype.card (TieParameters O i l k s s' t t') < Fintype.card ((A × B) × O) →
      x ∉ realize i l j k s s' t t' α '' regularDomain i l j k s s' t t' := by
    iterate 8 (apply ae_all_iff.mpr; intro _)
    apply avoids_small_chart
  filter_upwards [hall, ae_tied_gradients (A := A) (B := B) (O := O) α,
    almostEvery_nonzero_entries (A := A) (B := B) (O := O),
    ae_pivots_at_tie α o hcard] with x avoid hg hn hpiv
  intro hx p p' q q' hp hq hp' hq' hc hc' h₁ h₂ hd
  obtain ⟨i₀,l₀,j,k,hjk,hj,hj',hk,hk',hm₀⟩ := hpiv hx p p' q q' hp hq hp' hq' hc hc' h₁ h₂ hd
  obtain ⟨i,l,hi,hl,hm⟩ := chooses_minor hp hp' hm₀
  have hil : i ≠ l := by rintro rfl; simp at hm
  let s := usedExcept p i
  let s' := usedExcept p' l
  let t := usedExcept q j
  let t' := usedExcept q' k
  have hmem := in_chart i l j k s s' t t' α x (fun r y => (hx r y).lt_of_ne (hn r y).symm)
    hp hp' hq hq' hjk hm hj.ne' hj'.ne' hk.ne' hk'.ne' (by simp [s,usedExcept])
    (by simp [s',usedExcept]) (by simp [t,usedExcept]) (by simp [t',usedExcept])
    (missing_face p i) (missing_face p' l) (missing_face q j) (missing_face q' k)
    (hg hx p p' q q' hp hq hp' hq' hc hc')
  have hdims := le_of_not_gt (fun hlt => avoid i l j k s s' t t' hlt hmem)
  rw [card_tieParameters i l k s s' t t' hil, Fintype.card_prod, Fintype.card_prod] at hdims
  have ha : 2 ≤ Fintype.card A := Fintype.one_lt_card_iff.mpr ⟨i,l,hil⟩
  have hb : 2 ≤ Fintype.card B := Fintype.one_lt_card_iff.mpr ⟨j,k,hjk⟩
  have hab : 2 ≤ Fintype.card A * Fintype.card B :=
    ha.trans (Nat.le_mul_of_pos_right _ (by omega))
  have expand : (Fintype.card A * Fintype.card B-2)*Fintype.card O+2*Fintype.card O =
      Fintype.card A * Fintype.card B * Fintype.card O := by
    simpa only [Nat.add_mul] using congrArg (· * Fintype.card O) (Nat.sub_add_cancel hab)
  have hs : s.card ≤ Fintype.card A-1 := usedExcept_bound p i
  have hs' : s'.card ≤ Fintype.card A-1 := usedExcept_bound p' l
  have ht : t.card ≤ Fintype.card B-1 := usedExcept_bound q j
  have ht' : t'.card ≤ Fintype.card B-1 := usedExcept_bound q' k
  refine ⟨by omega, ?_,?_,?_,?_⟩
  · intro a
    by_contra! h
    have ez := le_antisymm h (hp.nonneg a)
    have es : s.card < Fintype.card A-1 := usedExcept_bound_strict p i hi ⟨a,ez⟩
    omega
  · intro a
    by_contra! h
    have ez := le_antisymm h (hp'.nonneg a)
    have es : s'.card < Fintype.card A-1 := usedExcept_bound_strict p' l hl ⟨a,ez⟩
    omega
  · intro b
    by_contra! h
    have ez := le_antisymm h (hq.nonneg b)
    have es : t.card < Fintype.card B-1 := usedExcept_bound_strict q j hj.ne' ⟨b,ez⟩
    omega
  · intro b
    by_contra! h
    have ez := le_antisymm h (hq'.nonneg b)
    have es : t'.card < Fintype.card B-1 := usedExcept_bound_strict q' k hk'.ne' ⟨b,ez⟩
    omega


end
end DMMAC.Genericity

