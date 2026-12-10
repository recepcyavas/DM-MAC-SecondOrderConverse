import DMMACProof.GaussianSumThreshold
import DMMACProof.MaximalErrorComparison

/-! The exact coefficient when the objective uses only the sum coordinate. -/
namespace DMMAC

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

private theorem sumCoordinate_tail (V : Matrix (Fin 2) (Fin 2) ℝ)
    (hV : V.PosSemidef) (t : ℝ) :
    (multivariateGaussian 0 V).real (sumThreshold t) =
      (gaussianReal 0 (V 1 1).toNNReal).real (Ici t) := by
  have h := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 2))) (i := (1 : Fin 2)) hV
  have hmap : (multivariateGaussian 0 V).map (fun x => x 1) =
      gaussianReal 0 (V 1 1).toNNReal := h.map_eq
  rw [Measure.real, Measure.real, ← hmap, Measure.map_apply h.measurable measurableSet_Ici]
  rfl

private theorem gaussianReal_tail_strictAnti {v : ℝ≥0} (hv : v ≠ 0) :
    StrictAnti (fun t : ℝ => (gaussianReal 0 v).real (Ici t)) := by
  intro s t hst
  let μ := gaussianReal 0 v
  have hvol : 0 < volume (Ioo s t) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hst)
  have hpos : 0 < μ (Ioo s t) := pos_of_ne_zero fun h =>
    hvol.ne' (gaussianReal_absolutelyContinuous' 0 hv h)
  have hr : 0 < μ.real (Ioo s t) := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hsub : Ioo s t ⊆ Ici s \ Ici t := fun _ h => ⟨h.1.le, h.2.not_ge⟩
  have hgap := hr.trans_le (measureReal_mono hsub)
  rw [measureReal_sdiff (Ici_subset_Ici.2 hst.le) measurableSet_Ici] at hgap
  exact sub_pos.mp hgap

private theorem normalTail_neg (x : ℝ) : normalTail (-x) = 1 - normalTail x := by
  let μ := gaussianReal 0 1
  let : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have hmap : μ.map (fun y : ℝ => -y) = μ := by
    simpa [μ] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hpre : (fun y : ℝ => -y) ⁻¹' Ici (-x) = Iic x := by
    ext y
    simp
  have htail : μ.real (Ici x) = μ.real (Ioi x) :=
    (measureReal_congr (Ioi_ae_eq_Ici' (measure_singleton x))).symm
  change μ.real (Ici (-x)) = 1 - μ.real (Ici x)
  rw [htail, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, sub_sub_cancel]
  suffices μ (Ici (-x)) = μ (Iic x) from congrArg ENNReal.toReal this
  conv_lhs =>
    rw [← hmap, Measure.map_apply (by fun_prop) measurableSet_Ici, hpre]

private theorem gaussianReal_tail_sqrt_mul {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (gaussianReal 0 v.toNNReal).real (Ici (Real.sqrt v * x)) = normalTail x := by
  let s := Real.sqrt v
  have hz : 0 < s := Real.sqrt_pos.2 hv
  have hvariance : (⟨s^2, sq_nonneg s⟩ : ℝ≥0) = v.toNNReal := by
    apply NNReal.eq
    exact (Real.sq_sqrt hv.le).trans (Real.coe_toNNReal _ hv.le).symm
  have hmap : (gaussianReal 0 1).map (fun y => s*y) = gaussianReal 0 v.toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    exact congrArg (gaussianReal 0) hvariance
  have hpre : (fun y : ℝ => s*y) ⁻¹' Ici (s*x) = Ici x := by
    ext y
    change s*x ≤ s*y ↔ x ≤ y
    exact mul_le_mul_iff_right₀ hz
  change (gaussianReal 0 v.toNNReal).real (Ici (s*x)) = (gaussianReal 0 1).real (Ici x)
  rw [Measure.real,Measure.real,← hmap,Measure.map_apply (by fun_prop) measurableSet_Ici,hpre]

/-- At unit weight the Gaussian coefficient is the scalar sum-rate quantile,
including when the sum coordinate has variance zero. -/
theorem gaussianCoefficient_eq_sum (V : Matrix (Fin 2) (Fin 2) ℝ) (hV : V.PosSemidef)
    (ε : Ioo (0 : ℝ) 1) (α : Ioc (0 : ℝ) 1) (hα : α.1 = 1) :
    gaussianCoefficient V ε α = -Real.sqrt (V 1 1) * normalTailInv ε := by
  let q := normalTailInv ε
  let z := -Real.sqrt (V 1 1) * q
  have hd : 0 ≤ V 1 1 := hV.diag_nonneg
  have hscalar (t : ℝ) := sumCoordinate_tail V hV t
  have hfair : 1 - ε.1 ≤ (multivariateGaussian 0 V).real (sumThreshold z) := by
    rcases hd.eq_or_lt with hzero | hv
    · have hz : z = 0 := by simp [z, ← hzero]
      rw [hscalar, hz, ← hzero, Real.toNNReal_zero, gaussianReal_zero_var]
      simp [Measure.real, Measure.dirac_apply' _ measurableSet_Ici, ε.2.1.le]
    · have hz : z = Real.sqrt (V 1 1) * (-q) := by dsimp [z]; ring
      rw [hscalar, hz, gaussianReal_tail_sqrt_mul hv, normalTail_neg, normalTail_normalTailInv]
  have hstrict {t : ℝ} (ht : z < t) :
      (multivariateGaussian 0 V).real (sumThreshold t) < 1 - ε.1 := by
    rw [hscalar]
    rcases hd.eq_or_lt with hzero | hv
    · have ht' : 0 < t := by simpa [z, ← hzero] using ht
      rw [← hzero, Real.toNNReal_zero, gaussianReal_zero_var]
      simp [Measure.real, Measure.dirac_apply' _ measurableSet_Ici, ht'.not_ge,
        sub_pos.mpr ε.2.2]
    · have hv' : (V 1 1).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
      have hz : z = Real.sqrt (V 1 1) * (-q) := by dsimp [z]; ring
      apply (gaussianReal_tail_strictAnti hv' ht).trans_le
      change (gaussianReal 0 (V 1 1).toNNReal).real (Ici z) ≤ 1 - ε.1
      rw [hz, gaussianReal_tail_sqrt_mul hv, normalTail_neg, normalTail_normalTailInv]
  refine le_antisymm ?_ ?_
  · apply (gaussianCoefficient_isLUB V ε α).2
    rintro _ ⟨b,hb,rfl⟩
    have hsub : thresholdOrthant b ⊆ sumThreshold (b 1) := fun _ h => h.2
    have hmass := hb.trans (measureReal_mono (μ := multivariateGaussian 0 V) hsub)
    have hsum : b 1 ≤ z := le_of_not_gt fun h => (hstrict h).not_ge hmass
    simpa [thresholdObjective,hα,z] using hsum
  · by_contra! h
    exact (gaussian_sum_tail_lt_of_coefficient_lt V ε α hα h).not_ge hfair

end
end DMMAC

