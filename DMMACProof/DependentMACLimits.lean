import DMMACProof.DependentMACMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The small-crossover limits of the two coefficients in Section IV. -/
namespace DMMAC

open Filter Topology Set
noncomputable section

private theorem crossover_tendsto_zero : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id'.2 nhdsWithin_le_nhds

theorem dependentNoise_tendsto_zero :
    Tendsto dependentNoise (𝓝[>] 0) (𝓝 0) := by
  have hx := crossover_tendsto_zero
  have hc : Tendsto (fun x : ℝ => 1-x) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub hx
  have hl : Tendsto (fun x : ℝ => Real.log (1-x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hc
  have hs : Tendsto (fun x : ℝ => Real.sqrt x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hx
  have hlog : Tendsto (fun x : ℝ => Real.sqrt x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow,mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero (show 0 < (1:ℝ)/2 by norm_num))
  have hroot : Tendsto (fun x : ℝ => Real.sqrt x * Real.log ((1-x)/x)) (𝓝[>] 0) (𝓝 0) := by
    have h := (hs.mul hl).sub hlog
    simp only [mul_zero,sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin,
      hx.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx₀ hx₁
    have hp : 0 < x := hx₀
    rw [Real.log_div (sub_pos.mpr hx₁).ne' hp.ne']
    ring
  have h := (hc.div_const 2).mul (hroot.pow 2)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx₀
  have hp : 0 < x := hx₀
  rw [dependentNoise,mul_pow,Real.sq_sqrt hp.le]
  ring

theorem dependentInteraction_tendsto :
    Tendsto dependentInteraction (𝓝[>] 0) (𝓝 ((Real.log 2)^2/4)) := by
  have h := Real.binEntropy_continuous.continuousAt (x := 0)
  have hb : Tendsto Real.binEntropy (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,Real.binEntropy_zero] using h.tendsto.comp crossover_tendsto_zero
  have hd : Tendsto dependentD (𝓝[>] 0) (𝓝 (Real.log 2)) := by
    change Tendsto (fun x : ℝ => Real.log 2 - Real.binEntropy x) (𝓝[>] 0) (𝓝 (Real.log 2))
    simpa only [sub_zero] using (tendsto_const_nhds (x := Real.log 2)).sub hb
  exact (hd.pow 2).div_const 4

theorem dependent_coefficients_at_zero (ε : Ioo (0:ℝ) 1) :
    Tendsto (fun q => -Real.sqrt (dependentNoise q) * normalTailInv ε) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun q => -Real.sqrt (dependentNoise q+dependentInteraction q) * normalTailInv ε)
      (𝓝[>] 0) (𝓝 (-(Real.log 2 / 2)*normalTailInv ε)) := by
  constructor
  · have h := ((Real.continuous_sqrt.tendsto 0).comp dependentNoise_tendsto_zero).neg.mul_const
      (normalTailInv ε)
    simpa only [Function.comp_def,Real.sqrt_zero,neg_zero,zero_mul] using h
  · have hs := dependentNoise_tendsto_zero.add dependentInteraction_tendsto
    simp only [zero_add] at hs
    have hsqrt : Real.sqrt ((Real.log 2)^2/4) = Real.log 2 / 2 := by
      rw [show (Real.log 2)^2/4 = (Real.log 2/2)^2 by ring,
        Real.sqrt_sq (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))]
    have h := ((Real.continuous_sqrt.tendsto ((Real.log 2)^2/4)).comp hs).neg.mul_const
      (normalTailInv ε)
    simpa only [Function.comp_def,hsqrt] using h

end
end DMMAC
