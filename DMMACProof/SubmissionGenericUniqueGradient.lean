import DMMACProof.SubmissionGenericUniqueCapacity
import DMMACProof.SubmissionGenericUniqueTies

/-! # The channel gradient of a maximizing product law -/
namespace DMMAC.Genericity
open InfoTheory MeasureTheory Filter Topology
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O] [Nonempty A] [Nonempty B]

private def step (o : O) : Option O → ℝ
  | none => -1
  | some k => if k=o then 1 else 0

def perturb (x : Coordinates A B O) (r : A × B) (o : O) (t : ℝ) :
    Coordinates A B O := fun ro => x ro + t*(if ro=(r,o) then 1 else 0)

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
theorem entry_perturb (x : Coordinates A B O) (r r' : A × B) (o : O) (t : ℝ) (y : Option O) :
    entry (perturb x r o t) r' y = entry x r' y + t*(if r'=r then 1 else 0)*step o y := by
  cases y with
  | none =>
    by_cases h : r'=r <;> simp [entry,perturb,step,Prod.mk.injEq,h,sum_add_distrib,mul_ite]
    ring
  | some k =>
    by_cases h : r'=r <;> by_cases hk : k=o <;> simp [entry,perturb,step,Prod.mk.injEq,h,hk]

def rowMixture (x : Coordinates A B O) (p : A × B → ℝ) (y : Option O) : ℝ :=
  ∑ r, p r * entry x r y

omit [Nonempty A] [Nonempty B] in
private theorem combined_perturb (x : Coordinates A B O) (p : A × B → ℝ) (r : A × B) (o : O)
    (t : ℝ) (y : Option O) :
    rowMixture (perturb x r o t) p y = rowMixture x p y + t*p r*step o y := by
  simp only [rowMixture,entry_perturb, mul_add, sum_add_distrib]
  congr 1
  rw [sum_eq_single r]
  · simp; ring
  · intro r' _ h
    simp [h]
  · simp

private theorem entropy_move {v : Option O → ℝ} (hv : ∀ y, 0 < v y) (o : O) (c : ℝ) :
    HasDerivAt (fun t : ℝ => entropy (fun y => v y+t*c*step o y)) (-c*logOdds v o) 0 := by
  have d (y : Option O) : HasDerivAt (fun t : ℝ => v y+t*c*step o y) (c*step o y) 0 := by
    simpa only [id_eq,one_mul] using
      (((hasDerivAt_id (0:ℝ)).mul_const c).mul_const (step o y)).const_add (v y)
  have h (y : Option O) : HasDerivAt
      (fun t : ℝ => (v y+t*c*step o y)*Real.log (v y+t*c*step o y))
      ((Real.log (v y)+1)*(c*step o y)) 0 := by
    have p := d y
    have hn : (v y+(0:ℝ)*c*step o y) ≠ 0 := by simpa using (hv y).ne'
    have hm := p.mul (p.log hn)
    simp only [zero_mul,add_zero] at hm
    convert hm using 1
    field_simp [(hv y).ne']
  have hall := (HasDerivAt.fun_sum (u := univ) (fun y _ => h y)).neg
  change HasDerivAt (fun t : ℝ => -(∑ y, (v y+t*c*step o y)*Real.log (v y+t*c*step o y))) _ 0
  convert hall using 1
  rw [Fintype.sum_option]
  have hs : (∑ y : O, (Real.log (v (some y))+1)*(c*step o (some y))) =
      (Real.log (v (some o))+1)*c := by simp [step,mul_ite]
  rw [hs,logOdds,Real.log_div (hv _).ne' (hv _).ne']
  simp only [step]
  ring

def columnWeight (p : A → ℝ) (b : B) (r : A × B) : ℝ :=
  if r.2=b then p r.1 else 0

omit [Nonempty A] [Nonempty B] in
theorem combined_column (x : Coordinates A B O) (p : A → ℝ) (b : B) (y : Option O) :
    rowMixture x (columnWeight p b) y = ∑ a, p a*entry x (a,b) y := by
  simp [rowMixture,columnWeight,Fintype.sum_prod_type,ite_mul]

def extendedObjective (x : Coordinates A B O) (α : ℝ) (p : A → ℝ) (q : B → ℝ) :=
  α*entropy (rowMixture x (prodDist p q)) +
    (1-α)*∑ b, q b * entropy (rowMixture x (columnWeight p b)) -
    ∑ r : A × B, prodDist p q r * entropy (entry x r)

theorem extendedObjective_eq (x : Coordinates A B O) (hx : valid x)
    (α : ℝ) {p : A → ℝ} {q : B → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    extendedObjective x α p q = productObjective (channel x hx) α p q := by
  rw [productObjective_entropy _ _ hp hq]
  have col (b : B) : rowMixture x (columnWeight p b) = outputGivenSecond (channel x hx) p b :=
    funext (combined_column x p b)
  simp only [extendedObjective,col, Fintype.sum_prod_type, mul_sub, mul_sum, sum_sub_distrib]
  change α*entropy (outputLaw (channel x hx) p q) + _ - _ = _
  rw [sum_comm (f := fun a b => prodDist p q (a,b)*entropy (entry x (a,b)))]
  simp only [prodDist, channel]
  ring_nf
  simp only [mul_comm (p _) (q _)]

omit [Nonempty A] [Nonempty B] in
theorem rowMixture_positive (x : Coordinates A B O) (hx : ∀ r y, 0 < entry x r y)
    {w : A × B → ℝ} (hw : IsPMF w) (y : Option O) : 0 < rowMixture x w y := by
  obtain ⟨r,_,hr⟩ := (sum_pos_iff_of_nonneg (fun r (_ : r ∈ univ) => hw.nonneg r)).mp
    (show 0 < ∑ r, w r by rw [hw.sum_eq_one]; norm_num)
  exact (mul_pos hr (hx r y)).trans_le (single_le_sum (f := fun r => w r*entry x r y)
    (fun r _ => mul_nonneg (hw.nonneg _) (hx _ _).le) (mem_univ r))

omit [Nonempty A] [Nonempty B] in
theorem column_pmf {p : A → ℝ} (hp : IsPMF p) (b : B) : IsPMF (columnWeight p b) :=
  ⟨fun r => by by_cases e : r.2 = b <;> simp [columnWeight,e,hp.nonneg],
    by simp [columnWeight,Fintype.sum_prod_type,hp.sum_eq_one]⟩

/-- The expression `A_j` in the channel gradient formula. -/
def columnIntercept (x : Coordinates A B O) (α : ℝ) (p : A → ℝ) (q : B → ℝ) (b : B) (o : O) :=
  (1-α)*logOdds (rowMixture x (columnWeight p b)) o + α*logOdds (rowMixture x (prodDist p q)) o

omit [Nonempty A] [Nonempty B] in
theorem extendedObjective_derivative (x : Coordinates A B O) (hx : ∀ r y, 0 < entry x r y)
    (α : ℝ) {p : A → ℝ} {q : B → ℝ} (hp : IsPMF p) (hq : IsPMF q) (r : A × B) (o : O) :
    HasDerivAt (fun t => extendedObjective (perturb x r o t) α p q)
      (prodDist p q r * (logOdds (entry x r) o - columnIntercept x α p q r.2 o)) 0 := by
  have hd {w : A × B → ℝ} (hw : IsPMF w) :
      HasDerivAt (fun t => entropy (rowMixture (perturb x r o t) w))
        (-(w r)*logOdds (rowMixture x w) o) 0 := by
    have eqf (t : ℝ) : rowMixture (perturb x r o t) w =
        fun y => rowMixture x w y + t*w r*step o y := funext (combined_perturb x w r o t)
    simpa only [eqf] using entropy_move (rowMixture_positive x hx hw) o (w r)
  have hr (r' : A × B) : HasDerivAt (fun t => entropy (entry (perturb x r o t) r'))
      (-(if r'=r then (1:ℝ) else 0)*logOdds (entry x r') o) 0 := by
    have eqf (t : ℝ) : entry (perturb x r o t) r' =
        fun y => entry x r' y + t*(if r'=r then 1 else 0)*step o y := funext (entry_perturb x r r' o t)
    simpa only [eqf] using entropy_move (hx r') o (if r'=r then 1 else 0)
  have dh := (((hd (hp.prodDist hq)).const_mul α).add
    ((HasDerivAt.fun_sum (u := univ) (fun b _ => (hd (column_pmf hp b)).const_mul (q b))).const_mul (1-α))).sub
    (HasDerivAt.fun_sum (u := univ) (fun r' _ => (hr r').const_mul (prodDist p q r')))
  have er : (∑ i, prodDist p q i*((-(if i=r then (1:ℝ) else 0))*logOdds (entry x i) o)) =
      -(prodDist p q r)*logOdds (entry x r) o := by
    rw [sum_eq_single r]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have ec : (∑ i, q i*(-columnWeight p i r*logOdds (rowMixture x (columnWeight p i)) o)) =
      -q r.2*p r.1*logOdds (rowMixture x (columnWeight p r.2)) o := by
    rw [sum_eq_single r.2]
    · simp [columnWeight]; ring
    · intro i _ hi
      simp [columnWeight,Ne.symm hi]
    · simp
  convert dh using 1
  · rfl
  · rw [er, ec]
    unfold columnIntercept prodDist
    ring

/-- At a differentiability point of the value function, the gradients of all
maximizing product laws agree, including at rows unused by either candidate. -/
theorem tied_gradients (x : Coordinates A B O) (hx : ∀ r y, 0 < entry x r y)
    (α : Set.Ioc (0:ℝ) 1) (hd : DifferentiableAt ℝ (capacityAt α) x)
    {p p' : A → ℝ} {q q' : B → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (hp' : IsPMF p') (hq' : IsPMF q')
    (ha : productObjective (channel x (fun r y => (hx r y).le)) α p q = capacityAt α x)
    (ha' : productObjective (channel x (fun r y => (hx r y).le)) α p' q' = capacityAt α x)
    (r : A × B) (o : O) :
    prodDist p q r*(logOdds (entry x r) o-columnIntercept x α p q r.2 o) =
      prodDist p' q' r*(logOdds (entry x r) o-columnIntercept x α p' q' r.2 o) := by
  let g := perturb x r o
  have h0 : g 0 = x := by funext b; simp [g,perturb]
  have hdg : DifferentiableAt ℝ g 0 := by
    apply differentiableAt_pi.mpr
    intro b
    unfold g perturb
    fun_prop
  have hC : DifferentiableAt ℝ ((capacityAt α) ∘ g) 0 := (h0 ▸ hd).comp 0 hdg
  have hv : ∀ᶠ t : ℝ in 𝓝 0, valid (g t) := by
    have hletter (r' y) : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ entry (g t) r' y := by
      have hc : ContinuousAt (fun t : ℝ => entry (g t) r' y) 0 := by
        simp only [g,entry_perturb]
        fun_prop
      exact (hc.eventually (lt_mem_nhds (by simpa only [h0] using hx r' y))).mono fun _ h => h.le
    exact eventually_all.mpr fun r' => eventually_all.mpr (hletter r')
  have equal {P : A → ℝ} {Q : B → ℝ} (hP : IsPMF P) (hQ : IsPMF Q)
      (hA : productObjective (channel x (fun r y => (hx r y).le)) α P Q = capacityAt α x) :
      deriv ((capacityAt α) ∘ g) 0 = prodDist P Q r *
        (logOdds (entry x r) o - columnIntercept x α P Q r.2 o) := by
    have hm : IsLocalMin (fun t => capacityAt α (g t) - extendedObjective (g t) α P Q) 0 := by
      filter_upwards [hv] with t ht
      change capacityAt α (g 0)-extendedObjective (g 0) α P Q ≤ _
      rw [h0,extendedObjective_eq x (fun r y => (hx r y).le) _ hP hQ,hA,sub_self]
      rw [extendedObjective_eq _ ht _ hP hQ]
      change 0 ≤ (if h : valid (g t) then weightedCapacity (channel _ h) α else 0) - _
      rw [dite_eq_left ht]
      exact sub_nonneg.mpr (productObjective_le_weightedCapacity _ α hP hQ)
    exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero
      (hC.hasDerivAt.sub (extendedObjective_derivative x hx α hP hQ r o)))
  exact (equal hp hq ha).symm.trans (equal hp' hq' ha')

omit [Nonempty A] [Nonempty B] in
/-- Strictly positive channels belong to the interior of the stochasticity polytope. -/
theorem mem_interior_valid {x : Coordinates A B O} (hx : ∀ r y, 0 < entry x r y) :
    x ∈ interior {w | valid w} := by
  apply mem_interior_iff_mem_nhds.mpr
  have h (r : A × B) (y : Option O) : ∀ᶠ w : Coordinates A B O in 𝓝 x, 0 ≤ entry w r y := by
    have hc : ContinuousAt (fun w : Coordinates A B O => entry w r y) x := by
      cases y with
      | none =>
        exact (continuous_const.sub (continuous_finsetSum univ
          (fun o _ => continuous_apply (r,o)))).continuousAt
      | some o => exact (continuous_apply (r,o)).continuousAt
    exact (hc.eventually (lt_mem_nhds (hx r y))).mono fun _ h => h.le
  exact eventually_all.mpr fun r => eventually_all.mpr (h r)

/-- Simultaneous channel-gradient identities for all pairs of maximizing
product laws outside a single Lebesgue null set. -/
theorem ae_tied_gradients (α : Set.Ioc (0:ℝ) 1) :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x,
      ∀ (p p' : A → ℝ) (q q' : B → ℝ), IsPMF p → IsPMF q → IsPMF p' → IsPMF q' →
      productObjective (channel x hx) α p q = weightedCapacity (channel x hx) α →
      productObjective (channel x hx) α p' q' = weightedCapacity (channel x hx) α →
      ∀ r o, prodDist p q r * (logOdds (entry x r) o-columnIntercept x α p q r.2 o) =
        prodDist p' q' r * (logOdds (entry x r) o-columnIntercept x α p' q' r.2 o) := by
  filter_upwards [capacityAt_ae_differentiable (A := A) (B := B) (O := O) α,
    almostEvery_nonzero_entries (A := A) (B := B) (O := O)] with x hd hn
  intro hx p p' q q' hp hq hp' hq' h h'
  have hpos (r y) := (hx r y).lt_of_ne (hn r y).symm
  apply tied_gradients x hpos α (hd (mem_interior_valid hpos)) hp hq hp' hq'
  · simpa only [capacityAt, dite_eq_left hx] using h
  · simpa only [capacityAt, dite_eq_left hx] using h'

end
end DMMAC.Genericity

