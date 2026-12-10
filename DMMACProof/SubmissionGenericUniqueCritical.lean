import DMMACProof.SubmissionGenericUniqueChart
import DMMACProof.SubmissionGenericUniqueScalar

/-! # The critical alphabet size and full input supports -/
namespace DMMAC.Genericity
open InfoTheory MeasureTheory Filter Topology
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O] [Nonempty A] [Nonempty B]

abbrev CriticalParams (O : Type*) (i l : A) (j k : B) :=
  ({r : A×B // r ≠ (i,k) ∧ r ≠ (l,k)} × O) ⊕ (Off i ⊕ (Off l ⊕ (Off j ⊕ Off k)))

section Chart
variable (i l : A) (j k : B)
local notation "Idx" => CriticalParams O i l j k
local notation "Z" => (Idx → ℝ)

private def firstLogit (z : Z) (a : Off i) := z (.inr (.inl a))
private def firstLogit' (z : Z) (a : Off l) := z (.inr (.inr (.inl a)))
private def secondLogit (z : Z) (b : Off j) := z (.inr (.inr (.inr (.inl b))))
private def secondLogit' (z : Z) (b : Off k) := z (.inr (.inr (.inr (.inr b))))

private def P (z : Z) := positiveLaw i (firstLogit i l j k z)
private def P' (z : Z) := positiveLaw l (firstLogit' i l j k z)
private def Q (z : Z) := positiveLaw j (secondLogit i l j k z)
private def Q' (z : Z) := positiveLaw k (secondLogit' i l j k z)

private def retainedPositive (z : Z) : Coordinates A B O := fun ro =>
  if h : ro.1 ≠ (i,k) ∧ ro.1 ≠ (l,k) then
    inverseOdds (fun y => z (.inl (⟨ro.1,h⟩,y))) (some ro.2) else 0

private def realization (α : ℝ) (z : Z) :=
  reconstructTwoRows (retainedPositive i l j k z) α (P i l j k z) (P' i l j k z)
    (Q i l j k z) (Q' i l j k z) i l j k

private def residual (α : ℝ) (z : Z) := tieResidual (retainedPositive i l j k z) α
  (P i l j k z) (P' i l j k z) (Q i l j k z) (Q' i l j k z) i l j

private def signDomain (hil : i≠l) : Set Z :=
  {z | firstLogit i l j k z ⟨l,hil.symm⟩ + firstLogit' i l j k z ⟨i,hil⟩ < 0}

private theorem sign_open (hil : i≠l) : IsOpen (signDomain (O := O) i l j k hil) :=
  isOpen_lt ((continuous_apply (.inr (.inl ⟨l,hil.symm⟩) : Idx)).add
    (continuous_apply (.inr (.inr (.inl ⟨i,hil⟩)) : Idx))) continuous_const

private theorem sign_connected (hil : i≠l) : IsConnected (signDomain (O := O) i l j k hil) := by
  have cv : Convex ℝ (signDomain (O := O) i l j k hil) := by
    let L : Z →ₗ[ℝ] ℝ := LinearMap.proj (.inr (.inl ⟨l,hil.symm⟩)) +
      LinearMap.proj (.inr (.inr (.inl ⟨i,hil⟩)))
    exact (convex_Iio (0:ℝ)).linear_preimage L
  refine ⟨⟨fun _ => -1,?_⟩,cv.isPreconnected⟩
  change (-1:ℝ) + -1 < 0
  norm_num

private theorem analytic_proj (r : Idx) (z : Z) :
    AnalyticAt ℝ (fun u : Z => u r) z := (ContinuousLinearMap.proj (R := ℝ) r).analyticAt z

private theorem first_analytic (z : Z) (a : A) : AnalyticAt ℝ (fun u => P i l j k u a) z :=
  positiveLaw_analytic (g := firstLogit i l j k) i z (fun n => analytic_proj i l j k (.inr (.inl n)) z) a
private theorem first'_analytic (z : Z) (a : A) : AnalyticAt ℝ (fun u => P' i l j k u a) z :=
  positiveLaw_analytic (g := firstLogit' i l j k) l z (fun n => analytic_proj i l j k (.inr (.inr (.inl n))) z) a
private theorem second_analytic (z : Z) (b : B) : AnalyticAt ℝ (fun u => Q i l j k u b) z :=
  positiveLaw_analytic (g := secondLogit i l j k) j z (fun n => analytic_proj i l j k (.inr (.inr (.inr (.inl n)))) z) b
private theorem second'_analytic (z : Z) (b : B) : AnalyticAt ℝ (fun u => Q' i l j k u b) z :=
  positiveLaw_analytic (g := secondLogit' i l j k) k z (fun n => analytic_proj i l j k (.inr (.inr (.inr (.inr n)))) z) b

private theorem retained_analytic (z : Z) (ro : (A×B)×O) :
    AnalyticAt ℝ (fun u => retainedPositive i l j k u ro) z := by
  unfold retainedPositive
  split_ifs with h
  · exact analytic_inverseOdds (L := fun u : Z => fun n => u (.inl (⟨ro.1,h⟩,n)))
      (fun n => analytic_proj i l j k (.inl (⟨ro.1,h⟩,n)) z) (some ro.2)
  · exact analyticAt_const

private theorem row_of_coordinates {v : Option O → ℝ} (hv : IsPMF v)
    {x : Coordinates A B O} {r : A × B} (h : ∀ o, x (r,o)=v (some o)) : entry x r = v := by
  funext y
  cases y with
  | some o => exact h o
  | none =>
    have e := hv.sum_eq_one
    rw [Fintype.sum_option] at e
    simp only [entry,h]
    linarith

private theorem retained_row_pos (hjk : j≠k) (z : Z) (a : A) (y : Option O) :
    0 < entry (retainedPositive i l j k z) (a,j) y := by
  have h : (a,j) ≠ (i,k) ∧ (a,j) ≠ (l,k) := by simp [hjk]
  have e : entry (retainedPositive i l j k z) (a,j) =
      inverseOdds (fun o => z (.inl (⟨(a,j),h⟩,o))) :=
    row_of_coordinates (inverseOdds_isPMF _) (fun o => by simp [retainedPositive,h])
  rw [e]
  exact inverseOdds_pos _ _

private theorem parameters_regular (hil : i≠l) (hjk : j≠k) {z : Z}
    (hz : z ∈ signDomain i l j k hil) :
    RegularTwoRows (retainedPositive i l j k z) (P i l j k z) (P' i l j k z)
      (Q i l j k z) (Q' i l j k z) i l j k := by
  have hc (p : A → ℝ) (hp : ∀ a,0<p a) (y) :
      0 < rowMixture (retainedPositive i l j k z) (columnWeight p j) y := by
    rw [combined_column]
    exact sum_pos (fun a _ => mul_pos (hp a) (retained_row_pos i l j k hjk z a y)) univ_nonempty
  have hm := (positive_minor_iff i l hil (firstLogit i l j k z) (firstLogit' i l j k z)).2 hz
  exact ⟨retained_row_pos i l j k hjk z i,retained_row_pos i l j k hjk z l,
    hc _ (positiveLaw_pos _ _),hc _ (positiveLaw_pos _ _),hm.ne',
    (positiveLaw_pos _ _ _).ne',(positiveLaw_pos _ _ _).ne',
    (positiveLaw_pos _ _ _).ne',(positiveLaw_pos _ _ _).ne'⟩

private theorem residual_analytic (α : ℝ) (hil : i≠l) (hjk : j≠k) {z : Z} (hz : z ∈ signDomain i l j k hil) :
    AnalyticAt ℝ (residual i l j k α) z :=
  analytic_tieResidual α (retained_analytic i l j k z) (first_analytic i l j k z)
    (first'_analytic i l j k z) (second_analytic i l j k z) (second'_analytic i l j k z)
    (parameters_regular i l j k hil hjk hz) (retained_row_pos i l j k hjk z)

private theorem realization_diff (α : ℝ) (hil : i≠l) (hjk : j≠k) :
    DifferentiableOn ℝ (realization (O := O) i l j k α) (signDomain i l j k hil) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_pi.mpr
  intro ro
  exact (analytic_reconstructTwoRows α (retained_analytic i l j k z) (first_analytic i l j k z)
    (first'_analytic i l j k z) (second_analytic i l j k z) (second'_analytic i l j k z)
    (parameters_regular i l j k hil hjk hz) ro).differentiableAt

private def encodePositive (x : Coordinates A B O) (p p' : A → ℝ) (q q' : B → ℝ) : Z :=
  Sum.elim (fun ro => logOdds (entry x ro.1.val) ro.2) (Sum.elim (fun a => Real.log (p a.val /p i))
    (Sum.elim (fun a => Real.log (p' a.val/p' l)) (Sum.elim (fun b => Real.log (q b.val/q j))
      (fun b => Real.log (q' b.val/q' k)))))

private theorem encode_properties (hil : i≠l) (x : Coordinates A B O) (hx : ∀ r y,0<entry x r y)
    {p p' : A → ℝ} {q q' : B → ℝ} (hp : IsPMF p) (hp' : IsPMF p') (hq : IsPMF q) (hq' : IsPMF q')
    (pp : ∀ a,0<p a) (pp' : ∀ a,0<p' a) (pq : ∀ b,0<q b) (pq' : ∀ b,0<q' b)
    (hm : 0<p i*p' l-p l*p' i) :
    let z := encodePositive i l j k x p p' q q'
    z ∈ signDomain i l j k hil ∧ retainedPositive i l j k z = eraseTwoRows x i l k ∧
      P i l j k z = p ∧ P' i l j k z = p' ∧ Q i l j k z = q ∧ Q' i l j k z = q' := by
  intro z
  have ep : P i l j k z = p := positiveLaw_from_pmf i hp pp
  have ep' : P' i l j k z = p' := positiveLaw_from_pmf l hp' pp'
  have eq : Q i l j k z = q := positiveLaw_from_pmf j hq pq
  have eq' : Q' i l j k z = q' := positiveLaw_from_pmf k hq' pq'
  refine ⟨?_,?_,ep,ep',eq,eq'⟩
  · apply (positive_minor_iff i l hil (firstLogit i l j k z) (firstLogit' i l j k z)).mp
    change 0 < P i l j k z i * P' i l j k z l - P i l j k z l * P' i l j k z i
    rwa [ep,ep']
  · funext ro
    by_cases h : ro.1 ≠ (i,k) ∧ ro.1 ≠ (l,k)
    · have he := inverseOdds_logOdds (v := entry x ro.1)
        ((channel x (fun r y => (hx r y).le)).stochastic _) (hx _)
      simpa only [retainedPositive,dite_eq_left h,eraseTwoRows,not_or.mpr h,ite_false,
        z,encodePositive,Sum.elim_inl,entry] using congrFun he (some ro.2)
    · have e : ro.1=(i,k) ∨ ro.1=(l,k) := by tauto
      simp only [retainedPositive,dite_eq_right h,eraseTwoRows,ite_eq_left e]

private theorem card_critical (hil : i≠l) :
    Fintype.card (CriticalParams O i l j k) =
      (Fintype.card A*Fintype.card B-2)*Fintype.card O +
      (Fintype.card A-1 + (Fintype.card A-1) + (Fintype.card B-1) + (Fintype.card B-1)) := by
  let S : Finset (A×B) := {(i,k),(l,k)}
  have hs : Fintype.card {r : A×B // r ≠ (i,k) ∧ r ≠ (l,k)} = Sᶜ.card :=
    Fintype.card_of_subtype Sᶜ (by simp [S])
  have hc : S.card=2 := by simp [S,hil]
  rw [Finset.card_compl,hc,Fintype.card_prod] at hs
  simp only [CriticalParams,Fintype.card_sum,Fintype.card_prod,Off,Fintype.card_subtype_compl,
    Fintype.card_unique,hs]
  omega

/-- An interior tie at the critical dimension lies in the image of the
analytic scalar zero set. The witness is supplied independently of all
channels whose null set is being tested. -/
theorem avoids_critical_interior_tie (α : Set.Ioc (0:ℝ) 1) (hil : i≠l) (hjk : j≠k)
    (hd : Fintype.card A+Fintype.card B=Fintype.card O+2)
    (witness : ∃ (X : Coordinates A B O) (p p' : A → ℝ) (q q' : B → ℝ),
      (∀ r y,0 < entry X r y) ∧ valid X ∧ IsPMF p ∧ IsPMF p' ∧ IsPMF q ∧ IsPMF q' ∧
      (∀ a,0 < p a) ∧ (∀ a,0 < p' a) ∧ (∀ b,0 < q b) ∧ (∀ b,0 < q' b) ∧
      0 < p i*p' l-p l*p' i ∧ tieResidual (eraseTwoRows X i l k) α p p' q q' i l j ≠ 0) :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x,
      ∀ (p p' : A → ℝ) (q q' : B → ℝ), IsPMF p → IsPMF p' → IsPMF q → IsPMF q' →
      (∀ a,0<p a) → (∀ a,0<p' a) → (∀ b,0<q b) → (∀ b,0<q' b) →
      productObjective (channel x hx) α p q = weightedCapacity (channel x hx) α →
      productObjective (channel x hx) α p' q' = weightedCapacity (channel x hx) α →
      ¬0 < p i*p' l-p l*p' i := by
  let D := signDomain (O := O) i l j k hil
  let f := residual (O := O) i l j k α
  let F := realization (O := O) i l j k α
  let S := {z : Z | z ∈ D ∧ f z=0}
  have hwit : ∃ z∈D, f z≠0 := by
    obtain ⟨X,p,p',q,q',hx,_,hp,hp',hq,hq',pp,pp',pq,pq',hm,hf⟩ := witness
    let z := encodePositive i l j k X p p' q q'
    obtain ⟨hz,hr,ep,ep',eq,eq'⟩ := encode_properties i l j k hil X hx hp hp' hq hq' pp pp' pq pq' hm
    refine ⟨z,hz,?_⟩
    change tieResidual _ _ _ _ _ _ _ _ _ ≠ 0
    simpa only [f,residual,z,hr,ep,ep',eq,eq'] using hf
  have hn := Literature.mityaginOn D (sign_open i l j k hil) (sign_connected i l j k hil) f
    (fun z hz => residual_analytic i l j k α hil hjk hz) hwit
  have hS : volume S=0 := by
    have e : ∀ᵐ z ∂volume, z∉S := hn.mono fun _ h hz => h hz.1 hz.2
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using e
  have hcard : Fintype.card (CriticalParams O i l j k) = Fintype.card ((A×B)×O) := by
    rw [card_critical i l j k hil,Fintype.card_prod,Fintype.card_prod]
    have ha : 2 ≤ Fintype.card A := Fintype.one_lt_card_iff.mpr ⟨i,l,hil⟩
    have hb : 2 ≤ Fintype.card B := Fintype.one_lt_card_iff.mpr ⟨j,k,hjk⟩
    have hab : 2 ≤ Fintype.card A * Fintype.card B := ha.trans (Nat.le_mul_of_pos_right _ (by omega))
    have e := congrArg (· * Fintype.card O) (Nat.sub_add_cancel hab)
    simp only [Nat.add_mul] at e
    omega
  have hnull := image_null_of_equal_dimension S F
    ((realization_diff i l j k α hil hjk).mono (fun _ h => h.1)) hcard hS
  have havoid : ∀ᵐ x ∂volume, x ∉ F '' S := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hnull
  filter_upwards [havoid,almostEvery_nonzero_entries (A := A) (B := B) (O := O),
    ae_tied_gradients (A := A) (B := B) (O := O) α] with x hxbad hn hg
  intro hx p p' q q' hp hp' hq hq' pp pp' pq pq' hc hc' hm
  have hxpos (r y) := (hx r y).lt_of_ne (hn r y).symm
  let z := encodePositive i l j k x p p' q q'
  obtain ⟨hz,hr,ep,ep',eq,eq'⟩ := encode_properties i l j k hil x hxpos hp hp' hq hq' pp pp' pq pq' hm
  have grad := hg hx p p' q q' hp hq hp' hq' hc hc'
  have hres := tieResidual_zero x hxpos α hp hp' hq hq' hc hc' hjk hm.ne' (pq j) (pq' j) grad
  have hinv := reconstructTwoRows_eq x hxpos α hp hp' hq hq' hjk hm.ne' (pq j).ne' (pq' j).ne'
    (pq k).ne' (pq' k).ne' grad
  apply hxbad
  refine ⟨z,⟨hz,?_⟩,?_⟩
  · change tieResidual _ _ _ _ _ _ _ _ _ = 0
    simpa only [z,hr,ep,ep',eq,eq'] using hres
  · change reconstructTwoRows _ _ _ _ _ _ _ _ _ _ = _
    simpa only [z,hr,ep,ep',eq,eq'] using hinv

end Chart

end
end DMMAC.Genericity

