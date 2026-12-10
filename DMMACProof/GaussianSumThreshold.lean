import DMMACProof.GaussianThreshold

/-! The scalar upper-tail test at unit weight. -/
namespace DMMAC

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section

/-- The closed test set for the sum coordinate. -/
def sumThreshold (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | t ≤ x 1}

theorem isClosed_sumThreshold (t : ℝ) : IsClosed (sumThreshold t) :=
  isClosed_le continuous_const (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 1))

/-- Relax the user-1 threshold until the two-coordinate test still has enough mass. -/
private theorem feasible_of_sumTail_gt (V : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : 1 - ε.1 < (multivariateGaussian 0 V).real (sumThreshold t)) :
    ∃ b, gaussianFeasible V ε b ∧ b 1 = t := by
  let μ := multivariateGaussian 0 V
  let b (n : ℕ) : Fin 2 → ℝ := ![-(n : ℝ),t]
  let F (n : ℕ) := thresholdOrthant (b n)
  have hm : Monotone F := by
    intro i j hij x hx
    change -(j : ℝ) ≤ x 0 ∧ t ≤ x 1
    change -(i : ℝ) ≤ x 0 ∧ t ≤ x 1 at hx
    exact ⟨(neg_le_neg (by exact_mod_cast hij)).trans hx.1, hx.2⟩
  have hU : (⋃ n, F n) = sumThreshold t := by
    ext x
    rw [mem_iUnion]
    change (∃ n : ℕ, -(n : ℝ) ≤ x 0 ∧ t ≤ x 1) ↔ t ≤ x 1
    refine ⟨fun ⟨_, _, h⟩ => h, fun h => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (-x 0)
    exact ⟨n, by linarith, h⟩
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [hU] at hlim
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top μ (sumThreshold t))).comp hlim
  obtain ⟨n, hn⟩ := (hreal.eventually (lt_mem_nhds ht)).exists
  exact ⟨b n, hn.le, rfl⟩

private theorem sumThreshold_measure_gaussianReal (V : Matrix (Fin 2) (Fin 2) ℝ)
    (hV : V.PosSemidef) (t : ℝ) :
    (multivariateGaussian 0 V).real (sumThreshold t) =
      (gaussianReal 0 (V 1 1).toNNReal).real (Ici t) := by
  have hm := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 2))) (i := (1 : Fin 2)) hV
  unfold Measure.real
  rw [← show (multivariateGaussian 0 V).map (fun x => x 1) =
      gaussianReal 0 (V 1 1).toNNReal from hm.map_eq]
  rw [Measure.map_apply hm.measurable measurableSet_Ici]
  rfl

private theorem gaussianReal_tail_lt {v : ℝ≥0} (hv : v ≠ 0) {s t : ℝ} (hst : s < t) :
    (gaussianReal 0 v).real (Ici t) < (gaussianReal 0 v).real (Ici s) := by
  let μ := gaussianReal 0 v
  have hvol : 0 < volume (Ioo s t) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)
  have hpos : 0 < μ (Ioo s t) :=
    pos_of_ne_zero fun h => hvol.ne' (gaussianReal_absolutelyContinuous' 0 hv h)
  have hr : 0 < μ.real (Ioo s t) := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hsub : Ioo s t ⊆ Ici s \ Ici t :=
    fun _ hx => ⟨hx.1.le, not_le.mpr hx.2⟩
  have hgap := hr.trans_le (measureReal_mono hsub)
  rw [measureReal_sdiff (Ici_subset_Ici.2 hst.le) measurableSet_Ici] at hgap
  exact sub_pos.mp hgap

/-- Any threshold above the unit-weight coefficient has strictly too little
Gaussian mass. The zero-variance marginal is allowed. -/
theorem gaussian_sum_tail_lt_of_coefficient_lt (V : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : Ioo (0 : ℝ) 1) (α : Ioc (0 : ℝ) 1) (hα : α.1 = 1)
    {t : ℝ} (ht : gaussianCoefficient V ε α < t) :
    (multivariateGaussian 0 V).real (sumThreshold t) < 1 - ε.1 := by
  have hbound {s : ℝ} (hs : gaussianCoefficient V ε α < s) :
      (multivariateGaussian 0 V).real (sumThreshold s) ≤ 1 - ε.1 := by
    by_contra! h
    obtain ⟨b, hb, hbs⟩ := feasible_of_sumTail_gt V ε h
    have hval := (gaussianCoefficient_isLUB V ε α).1 ⟨b, hb, rfl⟩
    have he : thresholdObjective α.1 b = s := by simp [thresholdObjective,hα,hbs]
    exact hs.not_ge (he ▸ hval)
  have hdirac : (multivariateGaussian 0 V).real (sumThreshold t) =
      (Measure.dirac (0 : ℝ)).real (Ici t) →
      (multivariateGaussian 0 V).real (sumThreshold t) < 1 - ε.1 := by
    intro he
    have htprob := hbound ht
    rw [he] at htprob ⊢
    by_cases h : t ≤ 0
    · have hOne : (Measure.dirac (0 : ℝ)).real (Ici t) = 1 := by
        simp [Measure.real, Measure.dirac_apply' _ measurableSet_Ici, h]
      rw [hOne] at htprob
      linarith [ε.2.1]
    · have hZero : (Measure.dirac (0 : ℝ)).real (Ici t) = 0 := by
        simp [Measure.real, Measure.dirac_apply' _ measurableSet_Ici, h]
      rw [hZero]
      exact sub_pos.mpr ε.2.2
  by_cases hV : V.PosSemidef
  · by_cases hv : (V 1 1).toNNReal = 0
    · apply hdirac
      rw [sumThreshold_measure_gaussianReal V hV, hv, gaussianReal_zero_var]
    · obtain ⟨s, hs, hst⟩ := exists_between ht
      have hm := hbound hs
      rw [sumThreshold_measure_gaussianReal V hV] at hm ⊢
      exact (gaussianReal_tail_lt hv hst).trans_le hm
  · apply hdirac
    rw [multivariateGaussian_of_not_posSemidef _ hV, Measure.real, Measure.real,
      Measure.dirac_apply' _ (isClosed_sumThreshold _).measurableSet,
      Measure.dirac_apply' _ measurableSet_Ici]
    rfl

end
end DMMAC
