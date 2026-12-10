import DMMACProof.GaussianSumThreshold
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The limit of the moving upper-orthant tests in Part C. -/
namespace DMMAC

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section

private abbrev TestVector := EuclideanSpace ℝ (Fin 2)

/-- A convenient form of portmanteau in real-valued probabilities. -/
private theorem weak_eventually_lt_closed {μ : ProbabilityMeasure TestVector}
    {laws : ℕ → ProbabilityMeasure TestVector} (h : Tendsto laws atTop (𝓝 μ))
    {F : Set TestVector} (hF : IsClosed F) {q : ℝ} (hq : (μ : Measure TestVector).real F < q) :
    ∀ᶠ n in atTop, (laws n : Measure TestVector).real F < q := by
  have hq₀ : 0 < q := measureReal_nonneg.trans_lt hq
  have ht : (μ : Measure TestVector) F < ENNReal.ofReal q := by
    rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq₀.le]
    exact hq
  have hupper := eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF).trans_lt ht)
  exact hupper.mono fun n hn => by
    have hc := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hn
    simpa only [Measure.real, ENNReal.toReal_ofReal hq₀.le] using hc

private theorem weak_closed_ge {μ : ProbabilityMeasure TestVector}
    {laws : ℕ → ProbabilityMeasure TestVector} (h : Tendsto laws atTop (𝓝 μ))
    {F : Set TestVector} (hF : IsClosed F) {q : ℝ}
    (hsmall : ∀ r < q, ∀ᶠ n in atTop, r ≤ (laws n : Measure TestVector).real F) :
    q ≤ (μ : Measure TestVector).real F := by
  by_contra! ht
  let r := (q + (μ : Measure TestVector).real F) / 2
  have h₁ := weak_eventually_lt_closed h hF (q := r) (by dsimp [r]; linarith)
  have h₂ := hsmall r (by dsimp [r]; linarith)
  obtain ⟨n, hn₁, hn₂⟩ := (h₁.and h₂).exists
  exact hn₂.not_gt hn₁

private theorem probability_ball_compl_small (μ : ProbabilityMeasure TestVector)
    {q : ℝ} (hq : 0 < q) :
    ∃ r : ℝ, (μ : Measure TestVector).real (Metric.ball 0 r)ᶜ < q := by
  have hm : Monotone (fun n : ℕ => Metric.ball (0 : TestVector) (n : ℝ)) :=
    fun _ _ h => Metric.ball_subset_ball (by exact_mod_cast h)
  have ht : Tendsto (fun n : ℕ => (μ : Measure TestVector) (Metric.ball 0 (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Metric.iUnion_ball_nat, measure_univ] using
      (tendsto_measure_iUnion_atTop (μ := (μ : Measure TestVector)) hm)
  have ht' : Tendsto (fun n : ℕ => (μ : Measure TestVector).real (Metric.ball 0 (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.toReal_one, Measure.real] using
      ((ENNReal.tendsto_toReal (a := 1) (by simp)).comp ht)
  obtain ⟨n, hn⟩ := (ht'.eventually (lt_mem_nhds (show 1-q < 1 by linarith))).exists
  refine ⟨n, ?_⟩
  rw [measureReal_compl Metric.isOpen_ball.measurableSet, probReal_univ]
  linarith

private theorem weak_threshold_coords_bdd {μ : ProbabilityMeasure TestVector}
    {laws : ℕ → ProbabilityMeasure TestVector} (h : Tendsto laws atTop (𝓝 μ))
    (b : ℕ → Fin 2 → ℝ) {q : ℝ} (hq : 0 < q)
    (hm : ∀ᶠ n in atTop, q ≤ (laws n : Measure TestVector).real (thresholdOrthant (b n))) :
    ∃ r : ℝ, ∀ᶠ n in atTop, b n 0 ≤ r ∧ b n 1 ≤ r := by
  obtain ⟨r, hr⟩ := probability_ball_compl_small μ hq
  refine ⟨r, ?_⟩
  filter_upwards [weak_eventually_lt_closed h Metric.isOpen_ball.isClosed_compl hr, hm] with n hn hmass
  obtain ⟨x, hx, hxball⟩ : (thresholdOrthant (b n) ∩ Metric.ball (0 : TestVector) r).Nonempty := by
    by_contra hnone
    have hsub : thresholdOrthant (b n) ⊆ (Metric.ball (0 : TestVector) r)ᶜ :=
      fun y hy hy' => hnone ⟨y, hy, hy'⟩
    exact (hmass.trans (measureReal_mono hsub)).not_gt hn
  have hnorm : ‖x‖ < r := by simpa [Metric.mem_ball] using hxball
  have hcoord (k : Fin 2) : x k ≤ r := by
    have ha : |x k| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x k
    exact (le_abs_self _).trans (ha.trans hnorm.le)
  exact ⟨hx.1.trans (hcoord 0), hx.2.trans (hcoord 1)⟩

/-- Equation (limit_feasible), including the case of a singular limiting law. -/
private theorem weak_moving_threshold_limit {μ : ProbabilityMeasure TestVector}
    {laws : ℕ → ProbabilityMeasure TestVector} (hμ : Tendsto laws atTop (𝓝 μ))
    {b : ℕ → Fin 2 → ℝ} {b₀ : Fin 2 → ℝ} (hb : Tendsto b atTop (𝓝 b₀))
    {q : ℝ} (hsmall : ∀ r < q, ∀ᶠ n in atTop,
      r ≤ (laws n : Measure TestVector).real (thresholdOrthant (b n))) :
    q ≤ (μ : Measure TestVector).real (thresholdOrthant b₀) := by
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ)+1)
  let F (k : ℕ) := thresholdOrthant (fun j => b₀ j - δ k)
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hmass (k : ℕ) : q ≤ (μ : Measure TestVector).real (F k) := by
    apply weak_closed_ge hμ (isClosed_thresholdOrthant _)
    intro r hr
    have h₀ : Tendsto (fun n => b n 0) atTop (𝓝 (b₀ 0)) :=
      ((continuous_apply 0).tendsto b₀).comp hb
    have h₁ : Tendsto (fun n => b n 1) atTop (𝓝 (b₀ 1)) :=
      ((continuous_apply 1).tendsto b₀).comp hb
    filter_upwards [hsmall r hr,
      h₀.eventually (lt_mem_nhds (sub_lt_self _ (hδ k))),
      h₁.eventually (lt_mem_nhds (sub_lt_self _ (hδ k)))] with n hn h₀n h₁n
    exact hn.trans (measureReal_mono fun x hx => ⟨h₀n.le.trans hx.1, h₁n.le.trans hx.2⟩)
  have hanti : Antitone F := by
    intro i j hij x hx
    have hd : δ j ≤ δ i := by
      apply one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1)
      exact add_le_add (by exact_mod_cast hij) le_rfl
    exact ⟨(sub_le_sub_left hd _).trans hx.1, (sub_le_sub_left hd _).trans hx.2⟩
  have hInter : (⋂ k, F k) = thresholdOrthant b₀ := by
    ext x
    rw [Set.mem_iInter]
    constructor
    · intro hx
      have hh (i : Fin 2) (hi : ∀ k, b₀ i - δ k ≤ x i) : b₀ i ≤ x i := by
        by_contra! hn
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hn)
        exact (not_lt_of_ge (hi k)) (by dsimp [δ]; linarith)
      exact ⟨hh 0 (fun k => (hx k).1), hh 1 (fun k => (hx k).2)⟩
    · intro hx k
      exact ⟨(sub_le_self _ (hδ k).le).trans hx.1, (sub_le_self _ (hδ k).le).trans hx.2⟩
  have hlim := tendsto_measure_iInter_atTop (μ := (μ : Measure TestVector))
    (fun k => (isClosed_thresholdOrthant (fun j => b₀ j - δ k)).measurableSet.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hInter] at hlim
  have hlim' : Tendsto (fun k => (μ : Measure TestVector).real (F k)) atTop
      (𝓝 ((μ : Measure TestVector).real (thresholdOrthant b₀))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim' (Eventually.of_forall hmass)

/-- The feasible thresholds form a closed set, also for singular dispersion. -/
theorem isClosed_gaussianFeasible (V : Matrix (Fin 2) (Fin 2) ℝ) (ε : Ioo (0:ℝ) 1) :
    IsClosed {b | gaussianFeasible V ε b} := by
  apply IsSeqClosed.isClosed
  intro b x hb hx
  let μ : ProbabilityMeasure TestVector := ⟨multivariateGaussian 0 V, inferInstance⟩
  exact weak_moving_threshold_limit (μ := μ) (laws := fun _ => μ) tendsto_const_nhds hx
    (fun r hr => Eventually.of_forall fun n => hr.le.trans (hb n))

/-- The Gaussian coefficient bounds any limiting weighted excess tested by the
moving orthants. A violating subsequence supplies its own lower bound on the
two thresholds because both weights are positive. -/
theorem weak_two_threshold_eventually_le (V : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : Set.Ioo (0:ℝ) 1) (α : Set.Ioc (0:ℝ) 1) (hα : α.1 < 1)
    (laws : ℕ → ProbabilityMeasure TestVector)
    (hμ : Tendsto laws atTop (𝓝 ⟨multivariateGaussian 0 V, inferInstance⟩))
    (b : ℕ → Fin 2 → ℝ)
    (hmass : ∀ η > 0, ∀ᶠ n in atTop,
      1 - ε.1 - η ≤ (laws n : Measure TestVector).real (thresholdOrthant (b n))) :
    ∀ t > gaussianCoefficient V ε α, ∀ᶠ n in atTop, thresholdObjective α.1 (b n) ≤ t := by
  intro t ht
  let q := 1 - ε.1
  have hq : 0 < q := sub_pos.mpr ε.2.2
  have hsmall (r : ℝ) (hr : r < q) : ∀ᶠ n in atTop,
      r ≤ (laws n : Measure TestVector).real (thresholdOrthant (b n)) := by
    filter_upwards [hmass (q-r) (sub_pos.mpr hr)] with n hn
    exact (show r ≤ 1-ε.1-(q-r) by dsimp [q]; linarith).trans hn
  obtain ⟨r, hupper⟩ := weak_threshold_coords_bdd hμ b (half_pos hq) (hsmall _ (half_lt_self hq))
  by_contra hn
  have hfreq : ∃ᶠ n in atTop, t < thresholdObjective α.1 (b n) :=
    (not_eventually.mp hn).mono fun _ h => lt_of_not_ge h
  let L : Fin 2 → ℝ := ![(t-α.1*r)/(1-α.1), (t-(1-α.1)*r)/α.1]
  let U (_ : Fin 2) : ℝ := r
  let K : Set (Fin 2 → ℝ) := Icc L U ∩ {x | t ≤ thresholdObjective α.1 x}
  have hK : IsCompact K := by
    apply isCompact_Icc.inter_right
    unfold thresholdObjective
    exact isClosed_le continuous_const
      ((continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1)))
  have hin : ∃ᶠ n in atTop, b n ∈ K := by
    refine (hfreq.and_eventually hupper).mono fun n ⟨hn, hn₀, hn₁⟩ => ?_
    refine ⟨⟨?_, ?_⟩, hn.le⟩
    · intro k
      fin_cases k
      · change (t-α.1*r)/(1-α.1) ≤ b n 0
        apply (div_le_iff₀ (sub_pos.mpr hα)).2
        unfold thresholdObjective at hn
        nlinarith only [hn, mul_le_mul_of_nonneg_left hn₁ α.2.1.le]
      · change (t-(1-α.1)*r)/α.1 ≤ b n 1
        apply (div_le_iff₀ α.2.1).2
        unfold thresholdObjective at hn
        nlinarith only [hn, mul_le_mul_of_nonneg_left hn₀ (sub_pos.mpr hα).le]
    · intro k
      fin_cases k
      · exact hn₀
      · exact hn₁
  obtain ⟨b₀, hb₀, φ, hφ, hb⟩ := hK.tendsto_subseq' hin
  have hfeas : gaussianFeasible V ε b₀ := by
    exact weak_moving_threshold_limit (hμ.comp hφ.tendsto_atTop) hb
      (fun r hr => hφ.tendsto_atTop.eventually (hsmall r hr))
  have hbound := (gaussianCoefficient_isLUB V ε α).1 ⟨b₀, hfeas, rfl⟩
  exact (hb₀.2.trans hbound).not_gt ht

/-- At unit weight it suffices to test the sum coordinate. A fixed threshold
above the coefficient has too little Gaussian mass, so portmanteau rules out
any larger sequence of thresholds. -/
theorem weak_sum_threshold_eventually_le (V : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : Set.Ioo (0 : ℝ) 1) (α : Set.Ioc (0 : ℝ) 1) (hα : α.1 = 1)
    (laws : ℕ → ProbabilityMeasure TestVector)
    (hμ : Tendsto laws atTop (𝓝 ⟨multivariateGaussian 0 V, inferInstance⟩))
    (b : ℕ → Fin 2 → ℝ)
    (hmass : ∀ η > 0, ∀ᶠ n in atTop,
      1 - ε.1 - η ≤ (laws n : Measure TestVector).real (thresholdOrthant (b n))) :
    ∀ t > gaussianCoefficient V ε α, ∀ᶠ n in atTop, thresholdObjective α.1 (b n) ≤ t := by
  intro t ht
  let g := (multivariateGaussian 0 V).real (sumThreshold t)
  have hg : g < 1 - ε.1 := gaussian_sum_tail_lt_of_coefficient_lt V ε α hα ht
  let η := (1 - ε.1 - g) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hg)
  have hcut : g < 1 - ε.1 - η := by dsimp [η]; linarith
  filter_upwards [weak_eventually_lt_closed hμ (isClosed_sumThreshold t) hcut,
    hmass η hη] with n hn hpn
  simp only [thresholdObjective, hα, sub_self, zero_mul, one_mul, zero_add]
  by_contra! hbn
  have hsub : thresholdOrthant (b n) ⊆ sumThreshold t :=
    fun _ hx => hbn.le.trans hx.2
  exact ((hpn.trans (measureReal_mono hsub)).not_gt hn)

/-- The limiting Gaussian tests give the weighted threshold bound throughout
the weight interval. -/
theorem weak_threshold_eventually_le (V : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : Set.Ioo (0 : ℝ) 1) (α : Set.Ioc (0 : ℝ) 1)
    (laws : ℕ → ProbabilityMeasure TestVector)
    (hμ : Tendsto laws atTop (𝓝 ⟨multivariateGaussian 0 V, inferInstance⟩))
    (b : ℕ → Fin 2 → ℝ)
    (hmass : ∀ η > 0, ∀ᶠ n in atTop,
      1 - ε.1 - η ≤ (laws n : Measure TestVector).real (thresholdOrthant (b n))) :
    ∀ t > gaussianCoefficient V ε α, ∀ᶠ n in atTop, thresholdObjective α.1 (b n) ≤ t := by
  rcases lt_or_eq_of_le α.2.2 with hα | hα
  · exact weak_two_threshold_eventually_le V ε α hα laws hμ b hmass
  · exact weak_sum_threshold_eventually_le V ε α hα laws hμ b hmass

end
end DMMAC
