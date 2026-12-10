import DMMACProof.SubmissionTwoUseCharts

/-! The link between the five-output fiber stationarity equations and the
actual maximizing channel law, and their use at equal parameter dimension. -/
namespace DMMAC.Genericity.TwoUse
open InfoTheory MeasureTheory Matrix Set Finset Filter
open scoped Topology BigOperators
noncomputable section
variable {O : Type*} [Fintype O]

private def fiberOutput (e : Four ≃ O) (p q : Three → ℝ)
    (K : Matrix Four (Plane × Plane) ℝ) (h : Fiber) : UserChart Plane Plane O :=
  fun t => fiberRow h (ternaryFeatures p q 1 K t.1.1 t.1.2) (some (e.symm t.2))

private theorem entry_of_fiber (e : Four ≃ O) (p q : Three → ℝ)
    (K : Matrix Four (Plane × Plane) ℝ) (h : Fiber) (ij : Three × Three) (y : Option Four) :
    entry (fiberOutput e p q K h) ij ((Equiv.optionCongr e) y) =
      fiberRow h (ternaryFeatures p q 1 K ij.1 ij.2) y := by
  cases y with
  | none =>
    change 1-(∑ o, fiberRow h _ (some (e.symm o))) = 1-_
    rw [← e.sum_comp (fun o => fiberRow h (ternaryFeatures p q 1 K ij.1 ij.2) (some (e.symm o)))]
    simp [fiberRow]
  | some y => simp [entry,fiberOutput]

private theorem fiberRow_mean {I : Type*} [Fintype I] {r : I → ℝ} (hr : IsPMF r)
    (Z : I → Four → ℝ) (h : Fiber) (y : Option Four) :
    (∑ i, r i*fiberRow h (Z i) y) = fiberRow h (fun l => ∑ i, r i*Z i l) y := by
  have hs (y : Four) : (∑ i, r i*fiberRow h (Z i) (some y)) =
      fiberRow h (fun l => ∑ i, r i*Z i l) (some y) := by
    simp only [fiberRow,mul_add,sum_add_distrib,← sum_mul,hr.sum_eq_one,one_mul,mul_sum]
    congr 1
    rw [sum_comm]
    repeat' (apply sum_congr rfl; intro _ _)
    ring
  cases y with
  | some y => exact hs y
  | none =>
    change (∑ i, r i*(1-∑ y, fiberRow h (Z i) (some y))) =
      1-∑ y, fiberRow h (fun l => ∑ i, r i*Z i l) (some y)
    simp only [mul_sub,mul_one,sum_sub_distrib,hr.sum_eq_one,mul_sum]
    rw [sum_comm]
    simp only [hs]

private theorem fiber_second (e : Four ≃ O) {p q : Three → ℝ} (hp : IsPMF p)
    (K : Matrix Four (Plane × Plane) ℝ) (h : Fiber) (hx : valid (fiberOutput e p q K h))
    (j : Three) (y : Option Four) :
    outputGivenSecond (channel _ hx) p j ((Equiv.optionCongr e) y) = fiberRow h (effectSecond q j) y := by
  change (∑ i, p i*entry (fiberOutput e p q K h) (i,j) ((Equiv.optionCongr e) y)) = _
  simp_rw [entry_of_fiber]
  rw [fiberRow_mean hp]
  simp only [mean_features_second hp,one_mul]

private theorem fiber_average (e : Four ≃ O) {p q : Three → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (K : Matrix Four (Plane × Plane) ℝ) (h : Fiber) (hx : valid (fiberOutput e p q K h))
    (y : Option Four) : outputLaw (channel _ hx) p q ((Equiv.optionCongr e) y) = fiberRow h 0 y := by
  rw [← second_rows_average]
  simp_rw [fiber_second e hp K h hx]
  rw [fiberRow_mean hq]
  congr 2
  funext l
  cases l with
  | inl u => simp [effectSecond]
  | inr v => exact centered_mean hq v

private theorem positive_domain_of_channel (e : Four ≃ O) {p q : Three → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (hp' : ∀ i, 0 < p i) (hq' : ∀ j, 0 < q j)
    (K : Matrix Four (Plane × Plane) ℝ) (h : Fiber) (hx : valid (fiberOutput e p q K h))
    (hw : ∀ i y, 0 < entry (fiberOutput e p q K h) i y) : h ∈ fiberDomain p q K := by
  have hraw (ij : Three × Three) (y : Option Four) :
      0 < fiberRow h (ternaryFeatures p q 1 K ij.1 ij.2) y := by
    rw [← entry_of_fiber e p q K h ij y]
    exact hw _ _
  have hcond (j : Three) (y : Option Four) : 0 < fiberRow h (effectSecond q j) y := by
    rw [← fiber_second e hp K h hx]
    change 0 < ∑ i, p i*entry _ (i,j) _
    exact sum_pos (fun i _ => mul_pos (hp' i) (hw _ _)) univ_nonempty
  intro ij y
  cases ij with
  | inl r =>
    change 0 < fiberRow h 0 y
    rw [← fiber_average e hp hq K h hx,← second_rows_average]
    exact sum_pos (fun j _ => mul_pos (hq' j) (by rw [fiber_second e hp K h hx]; exact hcond j y)) univ_nonempty
  | inr ij =>
    cases ij with
    | inl j => exact hcond j y
    | inr ij => exact hraw ij y

/-- Every maximizing interior product law satisfies all the explicit
analytic fiber score equations, in the same normalization as the null set. -/
theorem zero_fiberScore_of_optimizer (e : Four ≃ O) {p q : Three → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (hp' : ∀ i, 0 < p i) (hq' : ∀ j, 0 < q j)
    (α : Set.Ioc (0:ℝ) 1) (K : Matrix Four (Plane × Plane) ℝ) (h : Fiber)
    (hx : valid (fiberOutput e p q K h)) (hw : ∀ i y, 0 < entry (fiberOutput e p q K h) i y)
    (hopt : productObjective (channel _ hx) α p q = weightedCapacity (channel _ hx) α)
    (u : Plane) : fiberScore p q α K u h = 0 := by
  let W := channel (fiberOutput e p q K h) hx
  let z := ternaryFeatures p q 1 K
  have hdom := positive_domain_of_channel e hp hq hp' hq' K h hx hw
  have ident (i j : Three) (y : Option Four) :
      scalarScore α (fiberRow h (z i j) y) (fiberRow h 0 y) (fiberRow h (effectSecond q j) y) =
      W.transition (i,j) ((Equiv.optionCongr e) y) *
        Submission.weightedInformationDensity W α p q ((i,j),(Equiv.optionCongr e) y) := by
    have h₁ : 0 < fiberRow h (z i j) y := hdom (.inr (.inr (i,j))) y
    have h₂ : 0 < fiberRow h 0 y := hdom (.inl ()) y
    have h₃ : 0 < fiberRow h (effectSecond q j) y := hdom (.inr (.inl j)) y
    have hr := entry_of_fiber e p q K h (i,j) y
    simp only [Submission.weightedInformationDensity,infoDensity,Matrix.cons_val_zero,Matrix.cons_val_one,
      scalarScore]
    rw [show W.transition (i,j) ((Equiv.optionCongr e) y) = fiberRow h (z i j) y from hr,
      fiber_second e hp K h hx,fiber_average e hp hq K h hx]
    rw [Real.log_div h₁.ne' h₂.ne',Real.log_div h₃.ne' h₂.ne',Real.log_div h₁.ne' h₃.ne']
    ring
  have hrow (i : Three) : (∑ j, q j*∑ y, scalarScore α (fiberRow h (z i j) y) (fiberRow h 0 y)
      (fiberRow h (effectSecond q j) y)) = weightedCapacity W α := by
    rw [← (Submission.optimalityConditionalMeansOfAttains W α hp hq hopt).1 i (hp' i)]
    simp_rw [ident]
    simp only [meanGivenFirst,InfoTheory.expect]
    apply sum_congr rfl
    intro j _
    rw [← (Equiv.optionCongr e).sum_comp (fun y => Submission.weightedInformationDensity W α p q ((i,j),y) * W.transition (i,j) y)]
    rw [mul_comm]
    congr 1
    apply sum_congr rfl; intro y _; ring
  change (∑ i, p i*centered p i u * ∑ j, q j*∑ y, scalarScore α (fiberRow h (z i j) y)
    (fiberRow h 0 y) (fiberRow h (effectSecond q j) y)) = 0
  simp_rw [hrow]
  rw [← sum_mul,centered_mean hp,zero_mul]

/-- A Fubini form of the ternary fiber calculation. The measurable base
variable can encode the two input marginals and an interaction-chart point. -/
theorem ternary_family_null {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (P Q : T → Three → ℝ) (K : T → Matrix Four (Plane × Plane) ℝ)
    (hp : ∀ i, Measurable (fun t => P t i)) (hq : ∀ j, Measurable (fun t => Q t j))
    (hK : ∀ l a, Measurable (fun t => K t l a))
    (hp₁ : ∀ t, ∑ i,P t i=1) (hq₁ : ∀ t, ∑ j,Q t j=1)
    {α : ℝ} (ha : 0 < α) :
    (μ.prod (volume : Measure Fiber))
      {z | (∀ i, 0<P z.1 i) ∧ (∀ j, 0<Q z.1 j) ∧ z.2 ∈ fiberDomain (P z.1) (Q z.1) (K z.1) ∧
        ∀ u, fiberScore (P z.1) (Q z.1) α (K z.1) u z.2 = 0} = 0 := by
  let pp := fun (z : T × Fiber) => P z.1
  let qq := fun (z : T × Fiber) => Q z.1
  let kk := fun (z : T × Fiber) => K z.1
  have hpp i : Measurable (fun z : T × Fiber => pp z i) := (hp i).comp measurable_fst
  have hqq j : Measurable (fun z : T × Fiber => qq z j) := (hq j).comp measurable_fst
  have hkk l a : Measurable (fun z : T × Fiber => kk z l a) := (hK l a).comp measurable_fst
  have hh l : Measurable (fun z : T × Fiber => z.2 l) := (measurable_pi_apply _).comp measurable_snd
  have hfeat (i j l) : Measurable (fun z : T × Fiber => ternaryFeatures (pp z) (qq z) 1 (kk z) i j l) := by
    cases l <;> simp only [ternaryFeatures,effectFirst,effectSecond,Sum.elim_inl,Sum.elim_inr,centered] <;> fun_prop
  have hsnd (j l) : Measurable (fun z : T × Fiber => effectSecond (qq z) j l) := by
    cases l <;> simp only [effectSecond,Sum.elim_inl,Sum.elim_inr,centered] <;> fun_prop
  have hentry {v : T × Fiber → Four → ℝ} (hv : ∀ l, Measurable (fun z : T × Fiber => v z l))
      (y : Option Four) : Measurable (fun z : T × Fiber => fiberRow z.2 (v z) y) := by
    cases y <;> simp only [fiberRow] <;> fun_prop
  have hall (i : RowLabels) (y : Option Four) :
      Measurable (fun z : T × Fiber => fiberRow z.2 (rowFeature (pp z) (qq z) (kk z) i) y) := by
    apply hentry
    cases i with
    | inl r => exact fun _ => measurable_const
    | inr ij =>
      cases ij with
      | inl j => exact hsnd j
      | inr ij => exact hfeat ij.1 ij.2
  have hscore (u : Plane) :
      Measurable (fun z : T × Fiber => fiberScore (pp z) (qq z) α (kk z) u z.2) := by
    have hf (i j : Three) (y : Option Four) : Measurable (fun z : T × Fiber =>
        scalarScore α (fiberRow z.2 (ternaryFeatures (pp z) (qq z) 1 (kk z) i j) y)
          (fiberRow z.2 0 y) (fiberRow z.2 (effectSecond (qq z) j) y)) := by
      have H := hall (.inr (.inr (i,j))) y
      have G := hall (.inr (.inl j)) y
      have F := hall (.inl ()) y
      exact H.mul ((Real.measurable_log.comp (H.div F)).sub
        (measurable_const.mul (Real.measurable_log.comp (G.div F))))
    simp only [fiberScore,centered]
    fun_prop
  let bad := {z : T × Fiber | (∀ i, 0<pp z i) ∧ (∀ j, 0<qq z j) ∧ z.2 ∈ fiberDomain (pp z) (qq z) (kk z) ∧
    ∀ u, fiberScore (pp z) (qq z) α (kk z) u z.2 = 0}
  have hm : MeasurableSet bad := by
    change MeasurableSet {z : T × Fiber | (∀ i, 0<pp z i) ∧ (∀ j, 0<qq z j) ∧
      (∀ i y, 0<fiberRow z.2 (rowFeature (pp z) (qq z) (kk z) i) y) ∧
      ∀ u, fiberScore (pp z) (qq z) α (kk z) u z.2 = 0}
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hpp i)).inter
      ((MeasurableSet.iInter fun j => measurableSet_lt measurable_const (hqq j)).inter
        ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun y =>
          measurableSet_lt measurable_const (hall i y)).inter
          (MeasurableSet.iInter fun u => measurableSet_eq_fun (hscore u) measurable_const)))
  apply Measure.measure_prod_null_of_ae_null hm
  apply Filter.Eventually.of_forall
  intro t
  change volume (Prod.mk t ⁻¹' bad) = 0
  suffices ht : ∀ᵐ h : Fiber ∂volume, h ∉ Prod.mk t ⁻¹' bad by
    simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp ht
  by_cases hpt : ∀ i, 0 < P t i
  · by_cases hqt : ∀ j, 0 < Q t j
    · filter_upwards [almostEvery_ternaryFiber_nonstationary (P t) (Q t)
        ⟨fun i => (hpt i).le,hp₁ t⟩ ⟨fun j => (hqt j).le,hq₁ t⟩ hpt hqt ha (K t)] with h hc
      intro hbad
      obtain ⟨u,hu⟩ := hc hbad.2.2.1
      exact hu (hbad.2.2.2 u)
    · exact Filter.Eventually.of_forall fun h hbad => hqt hbad.2.1
  · exact Filter.Eventually.of_forall fun h hbad => hpt hbad.1

private def liftFiber (r : Four → ℝ) (L : Matrix Four Four ℝ) : Fiber :=
  Sum.elim r (fun yl => L yl.1 yl.2)

omit [Fintype O] in
private theorem fiberOutput_restore (e : Four ≃ O) (p q : Three → ℝ)
    (K : Matrix Four (Plane × Plane) ℝ) (r : O → ℝ) (L : Matrix Four Four ℝ) :
    fiberOutput e p q K (liftFiber (r ∘ e) L) =
    restoreChart p q r (L.submatrix e.symm id) ((L*K).submatrix e.symm id) := by
  funext ⟨⟨i,j⟩,y⟩
  simp only [fiberOutput,fiberRow,liftFiber,ternaryFeatures,effectFirst,effectSecond,
    restoreChart,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.submatrix_apply,Matrix.mul_apply,
    id_eq,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,Equiv.apply_symm_apply]
  ring

private theorem full_support_of_ternary_failure [DecidableEq O] (x : UserChart Plane Plane O) (hx : valid x)
    {p q : Three → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hr : outputRankCondition (channel x hx) p q)
    (hb : ¬twoUseCondition (channel x hx) p q) : (∀ i,0<p i) ∧ (∀ j,0<q j) := by
  unfold twoUseCondition at hb
  push Not at hb
  obtain ⟨j,k,hj,hk,ho,hb⟩ := hb
  have hnp : ¬(j = prodDist p p ∧ k=prodDist q q) := fun h => hb h.1 h.2
  obtain ⟨h₁,h₂⟩ := (cancellation_reduced_ranks x hx hp hr hj hk ho).resolve_left hnp
  constructor
  · intro i
    by_contra! h
    have := ternary_boundary_residual_rank hj i (le_antisymm h (hp.nonneg i))
    omega
  · intro i
    by_contra! h
    have := ternary_boundary_residual_rank hk i (le_antisymm h (hq.nonneg i))
    omega

private theorem ternary_extract [DecidableEq O] (hO : Fintype.card O=4)
    (x : UserChart Plane Plane O) (hx : valid x) {p q : Three → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (hr : outputRankCondition (channel x hx) p q)
    (hb : ¬twoUseCondition (channel x hx) p q) :
    ∃ (e : Four ≃ O) (K : Matrix (Out Plane Plane O) (Plane × Plane) ℝ) (h : Fiber),
      K ∈ badInteraction Plane Plane (Pad Plane Plane O) ∧
      fiberOutput e p q (K.submatrix Sum.inl id) h = x := by
  classical
  let E := Pad Plane Plane O
  have hE : Fintype.card E = 0 := by simp [E,Pad,Plane,hO]
  let _ : IsEmpty E := Fintype.card_eq_zero_iff.mp hE
  obtain ⟨e,R,T,K,hR,hT,hK,H⟩ := failed_twoUse_has_chart x hx hp hq hr hb
  let s : Four ⊕ E ≃ Four := Equiv.sumEmpty Four E
  let e' : Four ≃ O := s.symm.trans e
  let G := (mainEffects x p q).submatrix e id
  let L := G.submatrix Sum.inl id
  let V := K.submatrix Sum.inl id
  let r := baseOutput x p q
  refine ⟨e',K,liftFiber (r ∘ e') L,⟨R,T,hR,hT,hK⟩,?_⟩
  rw [fiberOutput_restore]
  change restoreChart p q r (G.submatrix e.symm id) ((completed G*K).submatrix e.symm id) = x at H
  apply Eq.trans _ H
  congr 1
  · ext y i
    obtain ⟨w,rfl⟩ := e'.surjective y
    simp [L,e',s,Matrix.submatrix]
  · ext y ab
    obtain ⟨w,rfl⟩ := e'.surjective y
    change (L*V) (e'.symm (e' w)) ab = (completed G*K) (e.symm (e' w)) ab
    simp only [Equiv.symm_apply_apply]
    change (L*V) w ab = (completed G*K) (e.symm (e (.inl w))) ab
    simp only [Equiv.symm_apply_apply,Matrix.mul_apply,Fintype.sum_sum_type,completed_main,
      Fintype.sum_empty,add_zero]
    rfl

private abbrev BaseIdx (k : ℕ) := Four ⊕ Fin k
private abbrev ParamIdx (k : ℕ) := BaseIdx k ⊕ (Four ⊕ (Four × Four))
private def Pbase {k : ℕ} (b : BaseIdx k → ℝ) := marginal fun i => b (.inl (.inl i))
private def Qbase {k : ℕ} (b : BaseIdx k → ℝ) := marginal fun j => b (.inl (.inr j))
private def Wbase {k : ℕ} (b : BaseIdx k → ℝ) (l : Fin k) := b (.inr l)
private def basePart {k : ℕ} (t : ParamIdx k → ℝ) : BaseIdx k → ℝ := t ∘ Sum.inl
private def fiberPart {k : ℕ} (t : ParamIdx k → ℝ) : Fiber := t ∘ Sum.inr

private def projectT {k : ℕ} {E : Type*} (e : Four ≃ O)
    (f : (Fin k → ℝ) → Matrix (Four ⊕ E) (Plane × Plane) ℝ) (t : ParamIdx k → ℝ) : UserChart Plane Plane O :=
  let b := basePart t
  fiberOutput e (Pbase b) (Qbase b) ((f (Wbase b)).submatrix Sum.inl id) (fiberPart t)

private theorem diffSumT {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {f : I → X → ℝ} (hf : ∀ i, DifferentiableOn ℝ (f i) S) :
    DifferentiableOn ℝ (fun t => ∑ i, f i t) S :=
  (DifferentiableOn.sum (u := univ) (fun i _ => hf i)).congr
    (fun t _ => by simp only [Finset.sum_apply])

omit [Fintype O] in
private theorem projectT_differentiable {k : ℕ} {E : Type*} (e : Four ≃ O)
    (U : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Matrix (Four ⊕ E) (Plane × Plane) ℝ)
    (hf : ∀ i j, DifferentiableOn ℝ (fun w => f w i j) U) :
    DifferentiableOn ℝ (projectT e f) ((Wbase ∘ basePart) ⁻¹' U) := by
  let S : Set (ParamIdx k → ℝ) := (Wbase ∘ basePart) ⁻¹' U
  have hw : Differentiable ℝ (Wbase ∘ basePart : (ParamIdx k → ℝ) → Fin k → ℝ) := by
    unfold Wbase basePart; fun_prop
  have hK i j : DifferentiableOn ℝ (fun t : ParamIdx k → ℝ => f (Wbase (basePart t)) i j) S :=
    (hf i j).comp hw.differentiableOn (fun _ => id)
  have hP i : Differentiable ℝ (fun t : ParamIdx k → ℝ => Pbase (basePart t) i) := by
    cases i <;> unfold Pbase basePart marginal <;> fun_prop
  have hQ j : Differentiable ℝ (fun t : ParamIdx k → ℝ => Qbase (basePart t) j) := by
    cases j <;> unfold Qbase basePart marginal <;> fun_prop
  have hcP i u : DifferentiableOn ℝ (fun t : ParamIdx k → ℝ => centered (Pbase (basePart t)) i u) S :=
    (differentiable_const _).differentiableOn.sub (hP (some u)).differentiableOn
  have hcQ j w : DifferentiableOn ℝ (fun t : ParamIdx k → ℝ => centered (Qbase (basePart t)) j w) S :=
    (differentiable_const _).differentiableOn.sub (hQ (some w)).differentiableOn
  have hz i j l : DifferentiableOn ℝ (fun t : ParamIdx k → ℝ =>
      ternaryFeatures (Pbase (basePart t)) (Qbase (basePart t)) 1
        ((f (Wbase (basePart t))).submatrix Sum.inl id) i j l) S := by
    have hsum := diffSumT fun u : Plane => diffSumT fun w : Plane =>
      (hK (.inl l) (u,w)).mul ((hcP i u).mul (hcQ j w))
    cases l with
    | inl l =>
      simpa only [ternaryFeatures,effectFirst,effectSecond,Sum.elim_inl,one_mul,add_zero,
        Matrix.submatrix_apply,id_eq,Pi.mul_apply,Pi.add_def] using (hcP i l).add hsum
    | inr l =>
      simpa only [ternaryFeatures,effectFirst,effectSecond,Sum.elim_inr,one_mul,zero_add,
        Matrix.submatrix_apply,id_eq,Pi.mul_apply,Pi.add_def] using (hcQ j l).add hsum
  have hh l : DifferentiableOn ℝ (fun t : ParamIdx k → ℝ => fiberPart t l) S :=
    (differentiable_apply _).differentiableOn
  apply differentiableOn_pi.mpr
  rintro ⟨⟨i,j⟩,y⟩
  exact (hh (.inl (e.symm y))).add (diffSumT fun l => (hh (.inr (e.symm y,l))).mul (hz i j l))

private def basePack {k : ℕ} (p q : Three → ℝ) (w : Fin k → ℝ) : BaseIdx k → ℝ :=
  Sum.elim (Sum.elim (p ∘ some) (q ∘ some)) w

private def domainT {k : ℕ} {E : Type*}
    (U : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → Matrix (Four ⊕ E) (Plane × Plane) ℝ)
    (α : ℝ) : Set (ParamIdx k → ℝ) :=
  {t | let b := basePart t
       let p := Pbase b
       let q := Qbase b
       let K := (f (Wbase b)).submatrix Sum.inl id
       Wbase b ∈ U ∧ (∀ i,0<p i) ∧ (∀ j,0<q j) ∧ fiberPart t ∈ fiberDomain p q K ∧
        ∀ u, fiberScore p q α K u (fiberPart t) = 0}

private def extInteraction {k : ℕ} {E : Type*} (U : Set (Fin k → ℝ)) [DecidablePred (· ∈ U)]
    (f : (Fin k → ℝ) → Matrix (Four ⊕ E) (Plane × Plane) ℝ)
    (b : BaseIdx k → ℝ) : Matrix Four (Plane × Plane) ℝ :=
  Matrix.of fun i j => if Wbase b ∈ U then f (Wbase b) (.inl i) j else 0

private theorem extInteraction_measurable {k : ℕ} {E : Type*} (U : Set (Fin k → ℝ)) [DecidablePred (· ∈ U)]
    (hU : IsOpen U) (f : (Fin k → ℝ) → Matrix (Four ⊕ E) (Plane × Plane) ℝ)
    (hf : ∀ i j, ContinuousOn (fun w => f w i j) U) (i : Four) (j : Plane × Plane) :
    Measurable (fun b : BaseIdx k → ℝ => extInteraction U f b i j) := by
  have hlocal : Measurable (fun w : U => f w.val (.inl i) j) :=
    (continuousOn_iff_continuous_domRestrict.mp (hf (.inl i) j)).measurable
  have hglobal : Measurable (fun w : Fin k → ℝ => if w ∈ U then f w (.inl i) j else 0) :=
    Measurable.dite (s := U) hlocal measurable_const hU.measurableSet
  exact hglobal.comp (show Measurable (Wbase : (BaseIdx k → ℝ) → Fin k → ℝ) by unfold Wbase; fun_prop)

private def productBad {k : ℕ} (K : (BaseIdx k → ℝ) → Matrix Four (Plane × Plane) ℝ) (α : ℝ) :
    Set ((BaseIdx k → ℝ) × Fiber) :=
  {z | (∀ i,0<Pbase z.1 i) ∧ (∀ j,0<Qbase z.1 j) ∧
    z.2 ∈ fiberDomain (Pbase z.1) (Qbase z.1) (K z.1) ∧
      ∀ u, fiberScore (Pbase z.1) (Qbase z.1) α (K z.1) u z.2 = 0}

private theorem productBad_null {k : ℕ} (K : (BaseIdx k → ℝ) → Matrix Four (Plane × Plane) ℝ)
    (hK : ∀ i j, Measurable (fun b => K b i j)) {α : ℝ} (ha : 0<α) :
    volume (productBad K α) = 0 := by
  have hp i : Measurable (fun b : BaseIdx k → ℝ => Pbase b i) := by
    cases i <;> unfold Pbase marginal <;> fun_prop
  have hq j : Measurable (fun b : BaseIdx k → ℝ => Qbase b j) := by
    cases j <;> unfold Qbase marginal <;> fun_prop
  have hpn (b : BaseIdx k → ℝ) : ∑ i,Pbase b i=1 := by simp [Pbase,marginal,Fintype.sum_option]
  have hqn (b : BaseIdx k → ℝ) : ∑ j,Qbase b j=1 := by simp [Qbase,marginal,Fintype.sum_option]
  exact ternary_family_null (volume : Measure (BaseIdx k → ℝ)) Pbase Qbase K hp hq hK hpn hqn ha

private theorem domainT_null {k : ℕ} {E : Type*} (U : Set (Fin k → ℝ)) (hU : IsOpen U)
    (f : (Fin k → ℝ) → Matrix (Four ⊕ E) (Plane × Plane) ℝ)
    (hf : ∀ i j, ContinuousOn (fun w => f w i j) U) {α : ℝ} (ha : 0<α) :
    volume (domainT U f α) = 0 := by
  classical
  let K := extInteraction U f
  let e : (ParamIdx k → ℝ) ≃ᵐ ((BaseIdx k → ℝ) × Fiber) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : ParamIdx k => ℝ)
  have hp : MeasurePreserving e volume volume := volume_measurePreserving_sumPiEquivProdPi _
  have hn := hp.quasiMeasurePreserving.preimage_null
    (productBad_null K (extInteraction_measurable U hU f hf) ha)
  apply measure_mono_null _ hn
  intro t ht
  obtain ⟨hw,hp',hq',hdom,hscore⟩ := ht
  have he : K (basePart t) = (f (Wbase (basePart t))).submatrix Sum.inl id := by
    ext i j; simp [K,extInteraction,hw,Matrix.submatrix]
  change (∀ i,0<Pbase (basePart t) i) ∧ (∀ j,0<Qbase (basePart t) j) ∧
    fiberPart t ∈ fiberDomain (Pbase (basePart t)) (Qbase (basePart t)) (K (basePart t)) ∧
    ∀ u, fiberScore (Pbase (basePart t)) (Qbase (basePart t)) α (K (basePart t)) u (fiberPart t) = 0
  rw [he]
  exact ⟨hp',hq',hdom,hscore⟩

/-- The ternary-input and five-output case at the sharp threshold. The fixed
weight enters the stationarity restriction on each equal-dimensional chart. -/
theorem almostEvery_twoUse_ternary_of_cover [DecidableEq O] (hO : Fintype.card O=4)
    (hc : hasCover (badInteraction Plane Plane (Pad Plane Plane O)) 12)
    (α : Set.Ioc (0:ℝ) 1) :
    ∀ᵐ x : UserChart Plane Plane O ∂volume, ∀ hx : valid x,
      (∀ i y, 0 < entry x i y) → ∀ p q, IsPMF p → IsPMF q →
      productObjective (channel x hx) α p q = weightedCapacity (channel x hx) α →
      outputRankCondition (channel x hx) p q → twoUseCondition (channel x hx) p q := by
  classical
  obtain ⟨U,f,hf,hcover⟩ := hc
  have hn (e : Four ≃ O) (n : ℕ) : volume (projectT e (f n) '' domainT (U n) (f n) α) = 0 := by
    apply image_null_of_equal_dimension
    · exact (projectT_differentiable e (U n) _ (fun i j => ((hf n).2 i j).differentiableOn (by norm_num))).mono
        (fun _ h => h.1)
    · simp [ParamIdx,BaseIdx,Four,Plane,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,hO]
    · exact domainT_null (U n) (hf n).1 _ (fun i j => ((hf n).2 i j).continuousOn) α.2.1
  have hAE : ∀ᵐ x : UserChart Plane Plane O ∂volume,
      ∀ (e : Four ≃ O) n, x ∉ projectT e (f n) '' domainT (U n) (f n) α :=
    ae_all_iff.2 fun e => ae_all_iff.2 fun n => ae_iff.2
      (by simpa only [not_not,Set.ofPred_mem_eq] using hn e n)
  filter_upwards [hAE] with x hall
  intro hx hw p q hp hq hopt hr
  by_contra hb
  obtain ⟨hp',hq'⟩ := full_support_of_ternary_failure x hx hp hq hr hb
  obtain ⟨e,K,h,hk,hx'⟩ := ternary_extract hO x hx hp hq hr hb
  obtain ⟨n,hs⟩ := Set.mem_iUnion.mp (hcover hk)
  obtain ⟨w,hwU,rfl⟩ := hs
  subst x
  let t : ParamIdx 12 → ℝ := Sum.elim (basePack p q w) h
  have hP : Pbase (basePart t) = p := marginal_eq hp
  have hQ : Qbase (basePart t) = q := marginal_eq hq
  have hW : Wbase (basePart t) = w := rfl
  have hH : fiberPart t = h := rfl
  apply hall e n
  refine ⟨t,?_,?_⟩
  · dsimp only [domainT,Set.mem_ofPred_eq]
    rw [hP,hQ,hW,hH]
    exact ⟨hwU,hp',hq',positive_domain_of_channel e hp hq hp' hq' _ _ hx hw,
      zero_fiberScore_of_optimizer e hp hq hp' hq' α _ _ hx hw hopt⟩
  · simp only [projectT,hP,hQ,hW,hH]

end
end DMMAC.Genericity.TwoUse