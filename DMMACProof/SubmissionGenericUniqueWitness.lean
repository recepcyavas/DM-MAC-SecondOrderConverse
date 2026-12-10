import DMMACProof.SubmissionGenericUniqueScalar
import DMMACProof.SubmissionGenericUniqueLogit
import InfoTheoryLib.Probability.SupportMixture

/-! # Nontriviality of the scalar equation at the sharp threshold -/
namespace DMMAC.Genericity
open InfoTheory Filter Topology Finset
open scoped BigOperators
open Classical
noncomputable section

variable {I O : Type*} [Fintype I] [Fintype O]

/-- A fixed distinguished symbol has mass t, and the complement is uniform. -/
def oneWeight (i : I) (t : ℝ) (a : I) : ℝ :=
  if a=i then t else (1-t)/(Fintype.card I-1 : ℝ)

theorem oneWeight_pmf (i : I) (hn : 1 < Fintype.card I) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsPMF (oneWeight i t) := by
  have hn' : 0 < (Fintype.card I : ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hn)
  refine ⟨fun a => by unfold oneWeight; split_ifs; exacts [ht,div_nonneg (by linarith) hn'.le],?_⟩
  rw [← sum_erase_add _ _ (mem_univ i)]
  have em : ∑ a ∈ univ.erase i, oneWeight i t a =
      ((Fintype.card I:ℝ)-1)*((1-t)/(Fintype.card I-1:ℝ)) := by
    calc
      _ = ∑ _a ∈ univ.erase i, (1-t)/(Fintype.card I-1 : ℝ) :=
        sum_congr rfl fun a ha => by simp [oneWeight,(mem_erase.mp ha).1]
      _ = _ := by simp [card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ Fintype.card I)]
  rw [em]
  simp only [oneWeight,ite_true]
  field_simp [hn'.ne']
  ring

theorem oneWeight_positive (i : I) (hn : 1 < Fintype.card I) {t : ℝ} (ht : 0<t) (ht' : t<1) (a : I) :
    0 < oneWeight i t a := by
  by_cases e : a=i
  · simpa only [oneWeight,ite_eq_left e] using ht
  · simp only [oneWeight,ite_eq_right e]
    exact div_pos (sub_pos.mpr ht') (sub_pos.mpr (by exact_mod_cast hn))

private def mix (v w : Option O → ℝ) (t : ℝ) (y : Option O) := (1-t)*v y+t*w y

private theorem mix_pmf {v w : Option O → ℝ} (hv : IsPMF v) (hw : IsPMF w) {t : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : IsPMF (mix v w t) :=
  hv.mix hw (sub_nonneg.mpr h₁) h₀ (by ring)

private theorem mix_pos {v w : Option O → ℝ} (hv : ∀ y, 0<v y) (hw : ∀ y, 0<w y)
    {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < 1) (y : Option O) : 0 < mix v w t y :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h₁) (hv _)) (mul_nonneg h₀ (hw _).le)

private def proposedTotal (v w : Option O → ℝ) (α t : ℝ) := inverseOdds
  (fun o => (logOdds v o - (1-α)*logOdds (mix v w t) o)/α)

private def witnessValue (v w : Option O → ℝ) (α t : ℝ) :=
  entropy (mix v w t) - ((1-t)*entropy v+t*entropy w) +
    α*relEntropyReal (mix v w t) (proposedTotal v w α t)

private theorem proposedTotal_zero {v w : Option O → ℝ} (hv : IsPMF v) (hv' : ∀ y, 0<v y)
    {α : ℝ} (hα : α ≠ 0) : proposedTotal v w α 0 = v := by
  rw [show proposedTotal v w α 0 = inverseOdds (logOdds v) by
    unfold proposedTotal
    congr 1
    funext o
    have e : mix v w 0=v := by funext y; simp [mix]
    rw [e]
    field_simp
    ring]
  exact inverseOdds_logOdds hv hv'

private theorem witness_zero {v w : Option O → ℝ} (hv : IsPMF v) (hv' : ∀ y, 0<v y)
    {α : ℝ} (hα : α ≠ 0) : witnessValue v w α 0 = 0 := by
  simp [witnessValue,proposedTotal_zero hv hv' hα,show mix v w 0=v by funext y; simp [mix],
    relEntropyReal_self]

private theorem witness_continuous_at_zero {v w : Option O → ℝ} (hv : ∀ y, 0<v y)
    (α : ℝ) : ContinuousAt (witnessValue v w α) 0 := by
  have hmix (y) : ContinuousAt (fun t : ℝ => mix v w t y) 0 := by unfold mix; fun_prop
  have hpos (y) : mix v w 0 y ≠ 0 := by simpa [mix] using (hv y).ne'
  have hL (o : O) : ContinuousAt (fun t : ℝ => logOdds (mix v w t) o) 0 :=
    ((hmix _).div (hmix _) (hpos _)).log (div_ne_zero (hpos _) (hpos _))
  have hf (o : O) : ContinuousAt (fun t : ℝ => (logOdds v o-(1-α)*logOdds (mix v w t) o)/α) 0 :=
    (continuousAt_const.sub (continuousAt_const.mul (hL o))).div_const _
  have hT (y) : ContinuousAt (fun t : ℝ => proposedTotal v w α t y) 0 := by
    let f (t : ℝ) (o : O) := (logOdds v o-(1-α)*logOdds (mix v w t) o)/α
    have hd : ContinuousAt (fun t : ℝ => 1+∑ o,Real.exp (f t o)) 0 :=
      continuousAt_const.add (tendsto_finsetSum univ fun o _ => (Real.continuous_exp.continuousAt.comp (hf o)))
    have hn : 1+∑ o,Real.exp (f 0 o) ≠ 0 := by positivity
    cases y with
    | none => exact continuousAt_const.div hd hn
    | some o => exact (Real.continuous_exp.continuousAt.comp (hf o)).div hd hn
  have hr (y) : proposedTotal v w α 0 y ≠ 0 := (inverseOdds_pos _ _).ne'
  apply ContinuousAt.add
  · exact (continuous_entropy.continuousAt.comp (continuousAt_pi.mpr hmix)).sub
      (show ContinuousAt (fun t : ℝ => (1-t)*entropy v+t*entropy w) 0 by fun_prop)
  · change ContinuousAt (fun t : ℝ => α * (∑ y, mix v w t y * Real.log (mix v w t y/proposedTotal v w α t y))) 0
    apply continuousAt_const.mul
    apply tendsto_finsetSum
    intro y _
    exact (hmix y).mul (((hmix y).div (hT y) (hr y)).log (div_ne_zero (hpos _) (hr _)))

private theorem witness_positive_half {v w : Option O → ℝ} (hv : IsPMF v) (hw : IsPMF w)
    (hne : v≠w) (α : Set.Ioc (0:ℝ) 1) : 0 < witnessValue v w α (1/2) := by
  have hs := strict_entropy_midpoint hv hw hne
  have hmix := mix_pmf hv hw (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  have hD := relEntropyReal_nonneg hmix (inverseOdds_isPMF _)
    (show AbsCont (mix v w (1/2)) (proposedTotal v w α (1/2)) from fun y e =>
      ((inverseOdds_pos _ y).ne' e).elim)
  have eq : (1:ℝ)-1/2=1/2 := by norm_num
  have hm : mix v w (1/2) = fun y => (1/2:ℝ)*v y + (1/2:ℝ)*w y := by funext y; simp only [mix,eq]
  rw [← hm] at hs
  change 0 < entropy (mix v w (1/2)) - ((1-1/2)*entropy v+(1/2)*entropy w) +
    α.val*relEntropyReal (mix v w (1/2)) (proposedTotal v w α (1/2))
  rw [eq]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr hs) (mul_nonneg α.property.1.le hD)

private theorem exists_less_than_half_value {f : ℝ → ℝ} (hc : ContinuousAt f 0)
    (h : f 0 < f (1/2)) : ∃ u : ℝ, 0<u ∧ u<1/2 ∧ f u<f (1/2) := by
  have hsmall : ∀ᶠ u in 𝓝 (0:ℝ), f u<f (1/2) := hc.eventually (gt_mem_nhds h)
  have hhalf : ∀ᶠ u in 𝓝 (0:ℝ), u<1/2 := gt_mem_nhds (by norm_num)
  have hu : ∀ᶠ u : ℝ in 𝓝[>] (0:ℝ), 0<u := self_mem_nhdsWithin
  exact (hu.and ((hhalf.and hsmall).filter_mono nhdsWithin_le_nhds)).exists

private theorem exists_witness_position {v w : Option O → ℝ} (hv : IsPMF v) (hw : IsPMF w)
    (hpos : ∀ y,0<v y) (hne : v≠w) (α : Set.Ioc (0:ℝ) 1) :
    ∃ u : ℝ, 0<u ∧ u<1/2 ∧ witnessValue v w α u < witnessValue v w α (1/2) := by
  apply exists_less_than_half_value (f := witnessValue v w α)
  · exact witness_continuous_at_zero (v := v) (w := w) hpos α
  · rw [witness_zero (v := v) (w := w) hv hpos α.property.1.ne']
    exact witness_positive_half hv hw hne α

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

private def witnessTable (l : A) (v w : Option O → ℝ) : Coordinates A B O :=
  fun ro => if ro.1.1=l then w (some ro.2) else v (some ro.2)

private theorem rowCoordinates {v : Option O → ℝ} (hv : IsPMF v) :
    (fun y : Option O => match y with
      | some o => v (some o) | none => 1-∑ o, v (some o)) = v := by
  funext y
  cases y with
  | none =>
    have h := hv.sum_eq_one
    rw [Fintype.sum_option] at h
    exact sub_eq_of_eq_add (by linarith)
  | some o => rfl

private theorem witness_entry (l : A) {v w : Option O → ℝ} (hv : IsPMF v) (hw : IsPMF w)
    (a : A) (b : B) : entry (witnessTable (B := B) l v w) (a,b) = if a=l then w else v := by
  funext y
  by_cases e : a=l <;> simp only [e,ite_true,ite_false]
  · cases y with
    | none => simpa [entry,witnessTable] using congrFun (rowCoordinates hw) none
    | some o => simp [entry,witnessTable]
  · cases y with
    | none => simpa [entry,witnessTable,e] using congrFun (rowCoordinates hv) none
    | some o => simp [entry,witnessTable,e]

private theorem atom_average {p : A → ℝ} (hp : IsPMF p) (l : A) (v w : ℝ) :
    ∑ a, p a*(if a=l then w else v) = (1-p l)*v+p l*w := by
  have e (a : A) : p a*(if a=l then w else v) = p a*v+(if a=l then p l*(w-v) else 0) := by
    by_cases h : a=l <;> simp [h] <;> ring
  simp only [e,sum_add_distrib,← sum_mul,hp.sum_eq_one,one_mul]
  simp
  ring

private theorem witness_column (l : A) {v w : Option O → ℝ} (hv : IsPMF v) (hw : IsPMF w)
    (j : B) {p : A → ℝ} (hp : IsPMF p) :
    rowMixture (witnessTable (B := B) l v w) (columnWeight p j) = mix v w (p l) := by
  funext y
  rw [combined_column]
  simpa only [witness_entry l hv hw,ite_apply,mix] using atom_average hp l (v y) (w y)

private theorem witness_cvalue (l : A) {v w : Option O → ℝ} (hv : IsPMF v) (hw : IsPMF w)
    (j : B) {p : A → ℝ} (hp : IsPMF p) (α : ℝ) :
    columnValue (witnessTable (B := B) l v w) α p j (proposedTotal v w α (p l)) =
      witnessValue v w α (p l) := by
  simp only [columnValue,witness_column l hv hw j hp,witnessValue]
  have e (a : A) : entropy (entry (witnessTable (B := B) l v w) (a,j)) =
      if a=l then entropy w else entropy v := by rw [witness_entry l hv hw]; split_ifs <;> rfl
  simp_rw [e,atom_average hp l]

private theorem witness_residual {v w : Option O → ℝ} (hv : IsPMF v) (hw : IsPMF w)
    (α : ℝ) {i l : A} (hil : i≠l) {j k : B} (hjk : j≠k) {p p' : A → ℝ} {q q' : B → ℝ}
    (hp : IsPMF p) (hp' : IsPMF p') (hq : q j≠0) (hq' : q' j≠0)
    (hm : p i*p' l-p l*p' i ≠ 0) (heq : p l*q j=p' l*q' j) :
    tieResidual (eraseTwoRows (witnessTable l v w) i l k) α p p' q q' i l j =
      witnessValue v w α (p l) - witnessValue v w α (p' l) := by
  let X := witnessTable (B := B) l v w
  let E := eraseTwoRows X i l k
  have hR (P : A → ℝ) (hP : IsPMF P) :
      rowMixture E (columnWeight P j) = mix v w (P l) :=
    (erase_column_mixture X P i l hjk).trans (witness_column l hv hw j hP)
  have hint (o : O) : recoverIntercepts E p p' q q' i l j o = (logOdds v o,logOdds v o) := by
    unfold recoverIntercepts
    apply solveTwo_eq
    · have hn := mul_ne_zero (mul_ne_zero hq hq') hm
      intro e
      apply hn
      linear_combination -e
    · have e : entry E (i,j)=v := by
        rw [show entry E (i,j)=entry X (i,j) from erase_other X i l hjk i,witness_entry l hv hw,ite_eq_right hil]
      rw [e]
      ring
    · rw [heq]
      ring
  have hT : recoverTotals E α p p' q q' i l j =
      (proposedTotal v w α (p l),proposedTotal v w α (p' l)) := by
    simp only [recoverTotals,hint,hR p hp,hR p' hp',proposedTotal]
  have e (P : A → ℝ) (Q : Option O → ℝ) : columnValue E α P j Q = columnValue X α P j Q := by
    simp only [columnValue,E,erase_column_mixture X P i l hjk,erase_other X i l hjk]
  change columnValue E _ _ _ _ - columnValue E _ _ _ _ = _
  rw [hT,e,e,witness_cvalue l hv hw j hp,witness_cvalue l hv hw j hp']

set_option maxHeartbeats 600000 in
/-- The scalar residual is nonzero for explicit interior data with positive
pivot minor. The unprimed input approaches the supported x row, while the
primed input always mixes the two different rows equally. -/
theorem critical_witness (α : Set.Ioc (0:ℝ) 1) (i l : A) (hil : i≠l)
    (j k : B) (hjk : j≠k) (o₀ : O) :
    ∃ (X : Coordinates A B O) (p p' : A → ℝ) (q q' : B → ℝ),
      (∀ r y,0 < entry X r y) ∧ valid X ∧ IsPMF p ∧ IsPMF p' ∧ IsPMF q ∧ IsPMF q' ∧
      (∀ a,0 < p a) ∧ (∀ a,0 < p' a) ∧ (∀ b,0 < q b) ∧ (∀ b,0 < q' b) ∧
      0 < p i*p' l-p l*p' i ∧ tieResidual (eraseTwoRows X i l k) α p p' q q' i l j ≠ 0 := by
  let v := inverseOdds (fun _ : O => 0)
  let w := inverseOdds (fun _ : O => 1)
  have hv : IsPMF v := inverseOdds_isPMF _
  have hw : IsPMF w := inverseOdds_isPMF _
  have hposv (y) : 0 < v y := inverseOdds_pos _ _
  have hposw (y) : 0 < w y := inverseOdds_pos _ _
  have hn : v ≠ w := by
    intro e
    have ha : v (some o₀)=v none := by simp [v,inverseOdds]
    rw [e] at ha
    change Real.exp 1 / _ = 1 / _ at ha
    have hd : 1+∑ _o : O, Real.exp 1 ≠ 0 := by positivity
    have hFalse := (div_left_inj₀ hd).mp ha
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne' hFalse
  obtain ⟨u,hu,hu',hval⟩ := exists_witness_position hv hw hposv hn α
  have nA : 1 < Fintype.card A := Fintype.one_lt_card_iff.mpr ⟨i,l,hil⟩
  have nB : 1 < Fintype.card B := Fintype.one_lt_card_iff.mpr ⟨j,k,hjk⟩
  let p := oneWeight l u
  let p' := oneWeight l (1/2)
  let q := oneWeight j (1/4)
  let q' := oneWeight j (u/2)
  have hp : IsPMF p := oneWeight_pmf l nA hu.le (by linarith)
  have hp' : IsPMF p' := oneWeight_pmf l nA (by norm_num) (by norm_num)
  have hq : IsPMF q := oneWeight_pmf j nB (by norm_num) (by norm_num)
  have hq' : IsPMF q' := oneWeight_pmf j nB (by positivity) (by linarith)
  have posP := oneWeight_positive l nA hu (by linarith : u<1)
  have posP' := oneWeight_positive l nA (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have posQ := oneWeight_positive j nB (by norm_num : (0:ℝ)<1/4) (by norm_num)
  have posQ' := oneWeight_positive j nB (by positivity : 0<u/2) (by linarith)
  have hdet : 0 < p i*p' l-p l*p' i := by
    simp only [p,p',oneWeight,ite_eq_right hil,ite_true]
    have hden : 0 < (Fintype.card A:ℝ)-1 := sub_pos.mpr (by exact_mod_cast nA)
    field_simp [hden.ne']
    nlinarith only [hu']
  have hx (r : A×B) (y) : 0 < entry (witnessTable l v w) r y := by
    obtain ⟨a,b⟩ := r
    rw [witness_entry l hv hw]
    split_ifs <;> first | exact hposv y | exact hposw y
  refine ⟨witnessTable l v w,p,p',q,q',hx,fun r y => (hx r y).le,hp,hp',hq,hq',posP,posP',
    posQ,posQ',hdet,?_⟩
  rw [witness_residual (v := v) (w := w) (p := p) (p' := p') (q := q) (q' := q') hv hw α.val hil hjk hp hp' (posQ j).ne' (posQ' j).ne' hdet.ne' (by
    simp [p,p',q,q',oneWeight]; ring)]
  simpa [p,p',oneWeight] using sub_ne_zero.mpr hval.ne

end
end DMMAC.Genericity

