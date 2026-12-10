import DMMACProof.SubmissionCovarianceCorrection
import DMMACProof.SubmissionConverseOptimality

/-! Section II-E of v9.0.4, comparison with independent random coding. -/
namespace DMMAC.Submission
open InfoTheory Set
open scoped NNReal
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The covariance removed by constant composition at an optimizer is transverse
to the vector of weights. Unused input symbols have zero mass. -/
theorem optimizer_covariance_correction
    (W : Channel X₁ X₂ Y)
    (α : Ioc (0:ℝ) 1) {p : X₁ → ℝ} {q : X₂ → ℝ}
    (hOpt : IsUniqueProductMaximizer W α p q) :
    ∃ c : ℝ≥0, finiteCovariance (macJoint p q W.transition) (infoDensity W p q) =
      dispersion W p q + transverseCovariance α.1 c := by
  let f := infoDensity W p q
  let f₁ (a : X₁) (i : Fin 2) := meanGivenFirst W q (fun z => f z i) a
  let f₂ (b : X₂) (i : Fin 2) := meanGivenSecond W p (fun z => f z i) b
  obtain ⟨h₁,h₂⟩ := optimalityConditionalMeans W α hOpt
  have h₁' (x : X₁) (hx : 0 < p x) :
      (1-α.1)*f₁ x 0 + α.1*f₁ x 1 = weightedCapacity W α := by
    simpa [f₁,f,meanGivenFirst,weightedInformationDensity,expect_add,expect_const_mul] using h₁ x hx
  have h₂' (x : X₂) (hx : 0 < q x) :
      (1-α.1)*f₂ x 0 + α.1*f₂ x 1 = weightedCapacity W α := by
    simpa [f₂,f,meanGivenSecond,weightedInformationDensity,expect_add,expect_const_mul] using h₂ x hx
  obtain ⟨c₁,hc₁⟩ := covariance_of_constant_weight p hOpt.first_pmf f₁ _ _ α.2.1 h₁'
  obtain ⟨c₂,hc₂⟩ := covariance_of_constant_weight q hOpt.second_pmf f₂ _ _ α.2.1 h₂'
  refine ⟨c₁+c₂,?_⟩
  change finiteCovariance _ f = (finiteCovariance _ f - finiteCovariance p f₁ -
    finiteCovariance q f₂) + _
  rw [hc₁,hc₂]
  ext i j
  simp [transverseCovariance, Matrix.sub_apply, Matrix.add_apply]
  ring

/-- Proposition 2. The i.i.d. coefficient uses the uncorrected covariance at
the same maximizing product input and the same fixed error probability. -/
theorem iid_coefficient_le_constantComposition_eq_iff (W : Channel X₁ X₂ Y)
    (α : Ioc (0:ℝ) 1) {p : X₁ → ℝ} {q : X₂ → ℝ}
    (hOpt : IsUniqueProductMaximizer W α p q) (ε : Ioo (0:ℝ) 1) :
    let T := finiteCovariance (macJoint p q W.transition) (infoDensity W p q)
    let V := dispersion W p q
    gaussianCoefficient T ε α ≤ gaussianCoefficient V ε α ∧
      (gaussianCoefficient T ε α = gaussianCoefficient V ε α ↔ α.1 = 1 ∨ T = V) := by
  obtain ⟨c,hc⟩ := optimizer_covariance_correction W α hOpt
  exact compareGaussianCoefficients (dispersion_posSemidef W hOpt.first_pmf hOpt.second_pmf) α ε c hc

end
end DMMAC.Submission

