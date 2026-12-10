import DMMACProof.ConditionalCharacteristic
import DMMACProof.SuccessConditioning

/-! Finite selection and the probability laws of finite observations. -/

namespace DMMAC
open Finset hiding expect
open InfoTheory Filter MeasureTheory BoundedContinuousFunction
open scoped BigOperators Topology ENNReal RealInnerProductSpace InnerProductSpace
open Classical
noncomputable section

variable {L : Type*} [Fintype L]

/-- Markov's inequality applied to the forbidden levels of a finite cost. -/
theorem cellCost_good_mass {p : L → ℝ} (hp : IsPMF p)
    (s : L → ℝ) (hs : ∀ i, 0 ≤ s i) {t δ : ℝ} (ht : 0 < t)
    (hmean : expect p s ≤ δ*t) :
    1-δ ≤ eventMass p (fun i => s i ≤ t) := by
  have hb : t * eventMass p (fun i => t < s i) ≤ expect p s := by
    unfold eventMass
    rw [← expect_const_mul]
    apply expect_mono hp.nonneg
    intro i
    by_cases hi : t < s i
    · simpa only [hi,ite_true,mul_one] using hi.le
    · simpa only [hi,ite_false,mul_zero] using hs i
  have hsums : eventMass p (fun i => s i ≤ t) + eventMass p (fun i => t < s i) = 1 := by
    unfold eventMass
    rw [← expect_add]
    have h (i : L) : (if s i ≤ t then (1:ℝ) else 0) + (if t < s i then 1 else 0) = 1 := by
      by_cases hi : s i ≤ t
      · simp [hi,not_lt.mpr hi]
      · simp [hi,lt_of_not_ge hi]
    simp only [h]
    exact expect_const hp 1
  have hbad : eventMass p (fun i => t < s i) ≤ δ := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hb,hmean]
  linarith only [hsums,hbad]

/-- A good set of cells with mass at least (1-\delta) contains a cell of positive
mass whose error is at most the overall error divided by (1-\delta). -/
theorem select_cell_of_mass {p : L → ℝ} (hp : IsPMF p)
    (G : L → Prop) [DecidablePred G] (e : L → ℝ) (he : ∀ i, 0 ≤ e i)
    {ε δ : ℝ} (hδ : δ < 1) (hG : 1-δ ≤ eventMass p G)
    (hε : expect p e ≤ ε) :
    ∃ i, 0 < p i ∧ G i ∧ e i ≤ ε/(1-δ) := by
  let H : Finset L := univ.filter fun i => G i ∧ 0 < p i
  have hmass : eventMass p G = ∑ i ∈ H, p i := by
    unfold eventMass expect
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : G i
    · by_cases hpi : 0 < p i
      · simp [hi,hpi]
      · have hz : p i = 0 := le_antisymm (le_of_not_gt hpi) (hp.nonneg i)
        simp [hi,hz]
    · simp [hi]
  have hpos : 0 < ∑ i ∈ H, p i := by
    rw [← hmass]
    exact (sub_pos.mpr hδ).trans_le hG
  have hH : H.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at hpos
    exact (lt_irrefl 0) hpos
  obtain ⟨i,hi,hmin⟩ := H.exists_min_image e hH
  have hi' : G i ∧ 0 < p i := (mem_filter.mp hi).2
  have hbound : e i*(1-δ) ≤ expect p e := by
    calc
      _ ≤ e i * (∑ j ∈ H, p j) := mul_le_mul_of_nonneg_left (hmass ▸ hG) (he i)
      _ ≤ ∑ j ∈ H, e j*p j := by
        rw [mul_sum]
        exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hmin j hj) (hp.nonneg j)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ H)
        (fun j _ _ => mul_nonneg (he j) (hp.nonneg j))
  exact ⟨i,hi'.2,hi'.1,(le_div_iff₀ (sub_pos.mpr hδ)).2 (hbound.trans hε)⟩

/-- Choose a single sequence satisfying every eventually attainable decreasing
family of conditions. The maximum is over finitely many levels at each length. -/
theorem diagonal_cell_selection {S : ℕ → Type*} (hne : ∀ n, Nonempty (S n))
    (P : ℕ → (n : ℕ) → S n → Prop)
    (hmono : ∀ ⦃a b n⦄, a ≤ b → ∀ ⦃i : S n⦄, P b n i → P a n i)
    (h : ∀ a, ∀ᶠ n in atTop, ∃ i : S n, P a n i) :
    ∃ s : (n : ℕ) → S n, ∀ a, ∀ᶠ n in atTop, P a n (s n) := by
  let T (n : ℕ) := (Finset.range (n+1)).filter (fun a => ∃ i : S n, P a n i)
  let s (n : ℕ) : S n := if H : (T n).Nonempty then
    Classical.choose ((mem_filter.mp (Finset.max'_mem (T n) H)).2)
    else Classical.choice (hne n)
  refine ⟨s,fun a => ?_⟩
  filter_upwards [h a, eventually_ge_atTop a] with n hna han
  have hm : a ∈ T n := mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hna⟩
  have H : (T n).Nonempty := ⟨a,hm⟩
  have hi : P ((T n).max' H) n (s n) := by
    rw [show s n = _ from dite_eq_left H]
    exact Classical.choose_spec ((mem_filter.mp (Finset.max'_mem (T n) H)).2)
  exact hmono (Finset.le_max' (T n) a hm) hi

variable {E : Type*} [MeasurableSpace E]

/-- The mixture obtained by first drawing a label from the finite probability
vector and then drawing an observation from that label's law. -/
def finiteMixtureLaw (p : L → ℝ) (hp : IsPMF p) (K : L → ProbabilityMeasure E) :
    ProbabilityMeasure E :=
  ⟨∑ a, ENNReal.ofReal (p a) • (K a : Measure E), ⟨by
    simp only [sum_apply,smul_apply,smul_eq_mul,
      measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hp.nonneg x),hp.sum_eq_one,ENNReal.ofReal_one]⟩⟩

theorem finiteMixtureLaw_real (p : L → ℝ) (hp : IsPMF p) (K : L → ProbabilityMeasure E)
    {s : Set E} (_hs : MeasurableSet s) :
    (finiteMixtureLaw p hp K : Measure E).real s = expect p (fun a => (K a : Measure E).real s) := by
  change (∑ a, ENNReal.ofReal (p a) • (K a : Measure E)).real s = _
  simp only [Measure.real, sum_apply]
  rw [ENNReal.toReal_sum (fun a _ => by
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp only [smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp.nonneg _)]
  simp only [expect,mul_comm]

/-- Pushforward of a real-valued finite PMF by an arbitrary finite observation. -/
def finiteVectorLaw (p : L → ℝ) (hp : IsPMF p) (v : L → E) : ProbabilityMeasure E :=
  finiteMixtureLaw p hp (fun a => diracProba (v a))

theorem finiteVectorLaw_real_event {p : L → ℝ} (hp : IsPMF p) (v : L → E)
    {s : Set E} (hs : MeasurableSet s) :
    (finiteVectorLaw p hp v : Measure E).real s = eventMass p (fun a => v a ∈ s) := by
  rw [finiteVectorLaw,finiteMixtureLaw_real p hp _ hs]
  unfold eventMass
  congr 1
  funext a
  by_cases h : v a ∈ s <;> simp [Measure.real,diracProba_toMeasure_apply',hs,Set.indicator,h]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]

theorem finiteMixtureLaw_charFun (p : L → ℝ) (hp : IsPMF p) (K : L → ProbabilityMeasure E)
    (u : E) :
    charFun (finiteMixtureLaw p hp K : Measure E) u =
      expectComplex p (fun a => charFun (K a : Measure E) u) := by
  simp only [charFun_eq_integral_innerProbChar]
  change (∫ x, innerProbChar u x ∂(∑ a, ENNReal.ofReal (p a) • (K a : Measure E))) = _
  rw [integral_finsetSum_measure
    (fun i _ => ((innerProbChar u).integrable (μ := (K i : Measure E))).smul_measure ENNReal.ofReal_ne_top)]
  simp only [expectComplex,integral_smul_measure,ENNReal.toReal_ofReal (hp.nonneg _),
    Complex.real_smul]

theorem finiteVectorLaw_charFun {p : L → ℝ} (hp : IsPMF p) (v : L → E) (u : E) :
    charFun (finiteVectorLaw p hp v : Measure E) u =
      expectComplex p (fun a => cf ⟪v a,u⟫_ℝ) := by
  rw [finiteVectorLaw,finiteMixtureLaw_charFun]
  simp only [diracProba,ProbabilityMeasure.coe_mk,charFun_apply,integral_dirac,cf,mul_comm]

end
end DMMAC
