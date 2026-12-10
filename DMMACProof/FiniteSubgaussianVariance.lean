import DMMACProof.BilinearGaussianCouplingMoments
import DMMACProof.IndependentOutputMGF

/-! The finite variance bound implicit in the MGF hypothesis of Lemma 9. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory
open Finset hiding expect
open scoped ENNReal NNReal
noncomputable section

/-- For a centered finite random variable, an MGF bound with exponent
`b * t^2` gives variance at most `2*b`. -/
theorem finite_variance_le_of_mgf {M : Type*} [Fintype M] {p : M → ℝ}
    (hp : IsPMF p) (f : M → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hm : expect p f = 0)
    (hmgf : ∀ t : ℝ, expect p (fun m => Real.exp (t*f m)) ≤ Real.exp (b*t^2)) :
    InfoTheory.variance p f ≤ 2*b := by
  letI : MeasurableSpace M := ⊤
  letI : DiscreteMeasurableSpace M := ⟨fun _ => trivial⟩
  let weights : PMF M := PMF.ofFintype (fun m => ENNReal.ofReal (p m)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => hp.nonneg m),
      hp.sum_eq_one,ENNReal.ofReal_one])
  let μ : Measure M := weights.toMeasure
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hIntegral (g : M → ℝ) : (∫ m, g m ∂μ) = expect p g := by
    rw [integral_fintype .of_finite]
    unfold expect
    apply sum_congr rfl
    intro m _
    rw [smul_eq_mul,measureReal_def,mul_comm (g m)]
    congr 1
    rw [show μ = weights.toMeasure from rfl,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (hp.nonneg m)
  let B : ℝ≥0 := ⟨2*b,mul_nonneg (by norm_num) hb⟩
  have hs : HasSubgaussianMGF f B μ := by
    refine ⟨fun _ => .of_finite, fun t => ?_⟩
    rw [mgf,hIntegral]
    exact (hmgf t).trans_eq (by congr 1; change b*t^2 = (2*b)*t^2/2; ring)
  have hMean : (∫ m, f m ∂μ) = 0 := (hIntegral f).trans hm
  have hV := variance_le_of_centered_subgaussian hs hMean
  rw [variance_eq_integral hs.aemeasurable,hIntegral,hIntegral] at hV
  exact hV

end
end DMMAC
