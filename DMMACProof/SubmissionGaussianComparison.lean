import DMMACProof.PartCTestingGaussian
import Mathlib.Probability.Independence.CharacteristicFunction

/-! The Gaussian optimization used in Proposition 2 of v9.0.4. -/
namespace DMMAC.Submission
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace
noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- For both weights positive, one can restrict to a compact rectangle by retaining
the objective value of any feasible point as a lower bound. -/
theorem exists_optimal_threshold (V : Mat) (ε : Ioo (0:ℝ) 1) (α : Ioc (0:ℝ) 1)
    (ha : α.1 < 1) : ∃ b, gaussianFeasible V ε b ∧
      thresholdObjective α.1 b = gaussianCoefficient V ε α := by
  obtain ⟨b₀,h₀⟩ := exists_gaussianFeasible V ε
  obtain ⟨r,hr⟩ := gaussianFeasible_bdd_coords V ε
  let t := thresholdObjective α.1 b₀
  let L : Fin 2 → ℝ := ![(t-α.1*r)/(1-α.1), (t-(1-α.1)*r)/α.1]
  let U (_ : Fin 2) := r
  have memBox {b} (hb : gaussianFeasible V ε b) (ht : t ≤ thresholdObjective α.1 b) :
      b ∈ Icc L U := by
    obtain ⟨h1,h2⟩ := hr b hb
    constructor
    · intro j
      fin_cases j
      · change (t-α.1*r)/(1-α.1) ≤ b 0
        apply (div_le_iff₀ (sub_pos.mpr ha)).2
        unfold thresholdObjective at ht
        nlinarith only [ht, mul_le_mul_of_nonneg_left h2 α.2.1.le]
      · change (t-(1-α.1)*r)/α.1 ≤ b 1
        apply (div_le_iff₀ α.2.1).2
        unfold thresholdObjective at ht
        nlinarith only [ht, mul_le_mul_of_nonneg_left h1 (sub_pos.mpr ha).le]
    · intro j
      fin_cases j <;> assumption
  let K := Icc L U ∩ {b | gaussianFeasible V ε b}
  have hc : IsCompact K := isCompact_Icc.inter_right (isClosed_gaussianFeasible V ε)
  have hn : b₀ ∈ K := ⟨memBox h₀ le_rfl,h₀⟩
  have hcont : Continuous (thresholdObjective α.1) := by unfold thresholdObjective; fun_prop
  obtain ⟨b,hb,hm⟩ := hc.exists_isMaxOn ⟨b₀,hn⟩ hcont.continuousOn
  refine ⟨b,hb.2,le_antisymm ((gaussianCoefficient_isLUB V ε α).1 ⟨b,hb.2,rfl⟩) ?_⟩
  apply (gaussianCoefficient_isLUB V ε α).2
  rintro _ ⟨x,hx,rfl⟩
  by_cases ht : t ≤ thresholdObjective α.1 x
  · exact hm ⟨memBox hx ht,hx⟩
  · exact (le_of_not_ge ht).trans (hm hn)

def transverse (a : ℝ) : E := WithLp.toLp 2 ![a, -(1-a)]

/-- The covariance of an independent transverse displacement of scalar variance c. -/
def transverseCovariance (a c : ℝ) : Mat :=
  fun i j => c * transverse a i * transverse a j

private def shifted (a : ℝ) (z : ℝ × E) : E := z.2 + z.1 • transverse a

private theorem shiftedLaw (V T : Mat) (hV : V.PosSemidef) (hT : T.PosSemidef)
    (a : ℝ) (c : ℝ≥0) (he : T = V + transverseCovariance a c) :
    ((gaussianReal 0 c).prod (multivariateGaussian 0 V)).map (shifted a) =
      multivariateGaussian 0 T := by
  let μ := gaussianReal 0 c
  let ν := multivariateGaussian (0:E) V
  let v := transverse a
  have hInd := (indepFun_prod (μ := μ) (ν := ν)
    (X := fun s : ℝ => s • v) (Y := id) (by fun_prop) measurable_id).symm
  have hx := hInd.charFun_map_fun_add_eq_mul (by fun_prop) (by fun_prop)
  apply Measure.ext_of_charFun
  funext w
  have h := congrFun hx w
  change charFun ((μ.prod ν).map (shifted a)) w =
    charFun ((μ.prod ν).map Prod.snd) w *
    charFun ((μ.prod ν).map (fun z => z.1 • v)) w at h
  rw [h, measurePreserving_snd.map_eq]
  have hmap : (μ.prod ν).map (fun z => z.1 • v) = μ.map (fun s => s • v) := by
    calc
      _ = ((μ.prod ν).map Prod.fst).map (fun s : ℝ => s • v) :=
        (Measure.map_map (by fun_prop : Measurable (fun s : ℝ => s • v)) measurable_fst).symm
      _ = _ := by rw [measurePreserving_fst.map_eq]
  rw [hmap, charFun_map_eq_charFun_map_inner_one (by fun_prop)]
  have hip : (fun s : ℝ => ⟪s • v,w⟫_ℝ) = (fun s => ⟪v,w⟫_ℝ * s) := by
    ext s; simp [real_inner_smul_left,mul_comm]
  rw [hip, charFun_map_mul, mul_one]
  rw [show μ = gaussianReal 0 c from rfl, charFun_gaussianReal,
    show ν = multivariateGaussian 0 V from rfl, charFun_multivariateGaussian hV,
    charFun_multivariateGaussian hT, ← Complex.exp_add]
  have hquad : dotProduct w (T.mulVec w) =
      dotProduct w (V.mulVec w) + (c:ℝ) * ⟪v,w⟫_ℝ ^ 2 := by
    rw [he]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, transverseCovariance, v,
      PiLp.inner_apply, RCLike.inner_apply]
    ring
  rw [hquad]
  push_cast
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, mul_zero]
  congr 1
  ring

private def openOrthant (b : Fin 2 → ℝ) : Set E :=
  {x | b 0 < x 0 ∧ b 1 < x 1}

private theorem measurable_openOrthant (b : Fin 2 → ℝ) : MeasurableSet (openOrthant b) :=
  ((isOpen_lt continuous_const (by fun_prop : Continuous (fun x : E => x 0))).inter
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun x : E => x 1)))).measurableSet

private theorem openOrthant_mass (T : Mat) (hT : T.PosSemidef)
    (hdiag : ∀ j, 0 < T j j) (b : Fin 2 → ℝ) :
    multivariateGaussian 0 T (openOrthant b) = multivariateGaussian 0 T (thresholdOrthant b) := by
  let μ := multivariateGaussian (0:E) T
  have noAtom (j : Fin 2) : ∀ᵐ x ∂μ, x j ≠ b j := by
    rw [ae_iff]
    have h := (measurePreserving_eval_multivariateGaussian (μ := (0:E)) (i := j) hT).map_eq
    have hv : (T j j).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (hdiag j)).ne'
    have hnull : gaussianReal ((0:E) j) (T j j).toNNReal {b j} = 0 :=
      gaussianReal_absolutelyContinuous _ hv (measure_singleton _)
    rw [← h, Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at hnull
    simpa [μ, preimage] using hnull
  apply measure_congr
  filter_upwards [noAtom 0, noAtom 1] with x h₀ h₁
  change (b 0 < x 0 ∧ b 1 < x 1) ↔ (b 0 ≤ x 0 ∧ b 1 ≤ x 1)
  exact ⟨fun h => ⟨h.1.le,h.2.le⟩, fun h => ⟨lt_of_le_of_ne h.1 h₀.symm, lt_of_le_of_ne h.2 h₁.symm⟩⟩

private theorem lowerShifts (b : Fin 2 → ℝ) :
    openOrthant b = ⋃ n : ℕ, thresholdOrthant (fun i => b i + 1 / ((n:ℝ)+1)) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨h₀,h₁⟩
    have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (lt_min (sub_pos.mpr h₀) (sub_pos.mpr h₁)))
    obtain ⟨n,hn⟩ := he.exists
    exact ⟨n, ⟨by linarith [(lt_min_iff.mp hn).1], by linarith [(lt_min_iff.mp hn).2]⟩⟩
  · rintro ⟨n, h₀,h₁⟩
    have hp : 0 < 1 / ((n:ℝ)+1) := by positivity
    exact ⟨by linarith,by linarith⟩

private theorem mass_open_le_of_no_improvement (V : Mat) (ε : Ioo (0:ℝ) 1)
    (α : Ioc (0:ℝ) 1) (b : Fin 2 → ℝ)
    (hb : gaussianCoefficient V ε α ≤ thresholdObjective α.1 b) :
    multivariateGaussian 0 V (openOrthant b) ≤ ENNReal.ofReal (1-ε.1) := by
  let B (n : ℕ) (j : Fin 2) := b j + 1 / ((n:ℝ)+1)
  have hm : Monotone (fun n => thresholdOrthant (B n)) := by
    intro i j hij x hx
    have ht : 1 / ((j:ℝ)+1) ≤ 1 / ((i:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact ⟨(add_le_add_right ht (b 0)).trans hx.1, (add_le_add_right ht (b 1)).trans hx.2⟩
  rw [lowerShifts, hm.measure_iUnion]
  apply iSup_le
  intro n
  have hh : ¬gaussianFeasible V ε (B n) := by
    intro hn
    have hu := (gaussianCoefficient_isLUB V ε α).1 ⟨B n,hn,rfl⟩
    have hp : 0 < 1 / ((n:ℝ)+1) := by positivity
    unfold thresholdObjective at hb hu
    dsimp [B] at hu
    linarith [show (1-α.1)*(1/((n:ℝ)+1)) + α.1*(1/((n:ℝ)+1)) = 1/((n:ℝ)+1) by ring]
  change ¬ 1-ε.1 ≤ (multivariateGaussian 0 V).real (thresholdOrthant (B n)) at hh
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ε.2.2.le)]
  exact (lt_of_not_ge hh).le

/-- Strict comparison when the i.i.d. covariance contains nonzero variability
along the line of constant weighted objective. -/
theorem transverse_strict (V T : Mat) (hV : V.PosSemidef) (hT : T.PosSemidef)
    (α : Ioc (0:ℝ) 1) (ha : α.1 < 1) (ε : Ioo (0:ℝ) 1) (c : ℝ≥0) (hc : 0 < c)
    (he : T = V + transverseCovariance α.1 c) :
    gaussianCoefficient T ε α < gaussianCoefficient V ε α := by
  let a := α.1
  let μ := gaussianReal 0 c
  let ν := multivariateGaussian (0:E) V
  let Q := ENNReal.ofReal (1-ε.1)
  obtain ⟨b,hb,hop⟩ := exists_optimal_threshold T ε α ha
  have hdiag (j : Fin 2) : 0 < T j j := by
    have hn := hV.diag_nonneg (i := j)
    rw [he]
    fin_cases j <;> simp [Matrix.add_apply,transverseCovariance,transverse] at * <;>
      nlinarith [mul_pos (show 0 < (c:ℝ) from hc) (sq_pos_of_pos α.2.1),
        mul_pos (show 0 < (c:ℝ) from hc) (sq_pos_of_pos (sub_pos.mpr ha))]
  let F (s : ℝ) (j : Fin 2) := b j - s * transverse a j
  let f (s : ℝ) := ν (openOrthant (F s))
  have event (s : ℝ) : Prod.mk s ⁻¹' (shifted a ⁻¹' openOrthant b) = openOrthant (F s) := by
    ext x
    change (b 0 < x 0 + s * transverse a 0 ∧ b 1 < x 1 + s * transverse a 1) ↔
      (b 0 - s * transverse a 0 < x 0 ∧ b 1 - s * transverse a 1 < x 1)
    constructor <;> rintro ⟨h₀,h₁⟩ <;> constructor <;> linarith
  have hmeas : Measurable (shifted a) := by unfold shifted; fun_prop
  have hm : Q ≤ ∫⁻ s, f s ∂μ := by
    have hclosed : Q ≤ multivariateGaussian 0 T (thresholdOrthant b) := by
      rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.toReal_ofReal (sub_nonneg.mpr ε.2.2.le)]
      exact hb
    rw [← openOrthant_mass T hT hdiag b, ← shiftedLaw V T hV hT a c he,
      Measure.map_apply hmeas (measurable_openOrthant b),
      Measure.prod_apply (hmeas (measurable_openOrthant b))] at hclosed
    simpa only [event] using hclosed
  by_contra! hcontra
  have hsmall (s : ℝ) : f s ≤ Q := by
    apply mass_open_le_of_no_improvement V ε α
    have ht : thresholdObjective a (F s) = thresholdObjective a b := by
      simp [thresholdObjective,F,transverse]; ring
    exact hcontra.trans_eq (hop.symm.trans ht.symm)
  have hae : f =ᵐ[μ] fun _ => Q := by
    apply ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hsmall)
    · have hbound : ∫⁻ s, f s ∂μ ≤ Q := by simpa using lintegral_mono (μ := μ) hsmall
      exact ne_top_of_le_ne_top (show Q ≠ ⊤ from ENNReal.ofReal_ne_top) hbound
    · exact aemeasurable_const
    · simpa using hm
  let ε' : Ioo (0:ℝ) 1 := ⟨(1+ε.1)/2, by constructor <;> linarith [ε.2.1,ε.2.2]⟩
  obtain ⟨r,hr⟩ := gaussianFeasible_bdd_coords V ε'
  let cutoff := (b 0-r)/a
  have hn : μ (Iio cutoff) ≠ 0 := by
    intro h
    have hz := gaussianReal_absolutelyContinuous' 0 hc.ne' h
    simp at hz
  obtain ⟨s,hs,hfix⟩ := ((frequently_ae_iff.2 hn).and_eventually hae).exists
  have hclosed : Q ≤ ν (thresholdOrthant (F s)) := by
    change f s = Q at hfix
    exact hfix.symm.le.trans (measure_mono fun x (hx : x ∈ openOrthant (F s)) => ⟨hx.1.le,hx.2.le⟩)
  have hfeas : gaussianFeasible V ε' (F s) := by
    have := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).2 hclosed
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr ε.2.2.le)] at this
    change 1-(1+ε.1)/2 ≤ (ν (thresholdOrthant (F s))).toReal
    linarith [ε.2.2]
  have hr₀ := (hr (F s) hfeas).1
  have hsc := (lt_div_iff₀ α.2.1).1 (show s < (b 0-r)/a from hs)
  change b 0 - s * a ≤ r at hr₀
  linarith

end
end DMMAC.Submission

