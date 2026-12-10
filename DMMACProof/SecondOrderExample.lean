import DMMACProof.Achievability

/-! Exact singular-dispersion check on the fair binary XOR MAC. -/
namespace DMMAC.XorExample

open InfoTheory
open scoped BigOperators

noncomputable section

/-- The noiseless binary channel with output equal to the XOR of the two input bits. -/
def channel : Channel Bool Bool Bool where
  transition x y := if x.1.xor x.2 = y then 1 else 0
  stochastic x := ⟨by intro y; by_cases h : x.1.xor x.2 = y <;> simp [h], by simp⟩

abbrev fair : Bool → ℝ := uniformPMF Bool

/-- On every possible outcome both active information densities equal log 2.
The displayed off-support zero is the real-log convention used by the model. -/
theorem densities (a b y : Bool) (i : Fin 2) :
    infoDensity channel fair fair ((a,b),y) i =
      if a.xor b = y then Real.log 2 else 0 := by
  cases a <;> cases b <;> cases y <;> fin_cases i <;>
    norm_num [infoDensity, outputGivenSecond, outputLaw, outDist, prodDist, channel, fair,
      uniformPMF, Fintype.sum_prod_type, Fintype.sum_bool, Bool.xor]

theorem active_densities_pos (a b : Bool) (i : Fin 2) :
    0 < infoDensity channel fair fair ((a,b),a.xor b) i := by
  simp only [densities, ite_true]
  exact Real.log_pos (by norm_num)

/-- The nonzero information densities are constant on the joint support, and
their covariance and both conditional-mean corrections in (16) vanish. -/
theorem dispersion_zero : dispersion channel fair fair = 0 := by
  ext i j
  simp only [dispersion, ccDispersion, finiteCovariance, InfoTheory.expect, meanGivenFirst,
    meanGivenSecond, Matrix.sub_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [densities]
  norm_num [macJoint, jointOf, prodDist, fair, uniformPMF, channel, Bool.xor]
  ring

/-- Every weight and error tolerance give zero coefficient for these fixed inputs. -/
theorem coefficient_zero (ε : Set.Ioo (0 : ℝ) 1) (α : Set.Ioc (0 : ℝ) 1) :
    gaussianCoefficient (dispersion channel fair fair) ε α = 0 := by
  rw [dispersion_zero, gaussianCoefficient_zero]

/-- The second user's constraint is strictly inactive at the selected corner,
even though the dispersion is zero. -/
theorem gap : positiveGap channel fair fair := by
  apply (positiveGap_iff_inactive channel uniformPMF_isPMF uniformPMF_isPMF).2
  rw [productCorner]
  dsimp only
  rw [macInfo₁₂_eq_sum_log uniformPMF_isPMF uniformPMF_isPMF channel.stochastic,
    macInfo₁_eq_sum_log uniformPMF_isPMF uniformPMF_isPMF channel.stochastic,
    macInfo₂_eq_sum_log uniformPMF_isPMF uniformPMF_isPMF channel.stochastic]
  norm_num [fair, uniformPMF, channel, Fintype.sum_prod_type, Fintype.sum_bool, Bool.xor,
    macRatio₁₂, macRatio₁, macRatio₂, infoRatio, prodDist]
  linarith [Real.log_neg (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 : ℝ) / 2 < 1 by norm_num)]

/-- An impossible product outcome can have a zero denominator if an input symbol is unused. -/
theorem unused_output_row :
    outputGivenSecond channel (fun a => if a then 0 else 1) false true = 0 := by
  norm_num [outputGivenSecond, outDist, channel, Fintype.sum_bool, Bool.xor]

end
end DMMAC.XorExample
