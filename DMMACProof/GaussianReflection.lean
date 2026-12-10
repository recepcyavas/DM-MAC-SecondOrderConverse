import DMMACProof.GaussianThreshold

/-! The lower Gaussian quantile set in the published local inner bound is
reflected to obtain the upper orthant in equation (18). -/
namespace DMMAC

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

theorem centeredGaussian_reflection (V : Matrix (Fin 2) (Fin 2) ℝ) (hV : V.PosSemidef) :
    (multivariateGaussian 0 V).map (fun x : EuclideanSpace ℝ (Fin 2) => -x) =
      multivariateGaussian 0 V := by
  apply Measure.ext_of_charFun
  funext t
  calc
    _ = charFun (multivariateGaussian 0 V) (-t) := by
      simpa using (charFun_map_smul (μ := multivariateGaussian 0 V) (-1) t)
    _ = _ := by
      rw [charFun_neg, charFun_multivariateGaussian hV]
      have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
        rw [show (2 : ℂ) = 1+1 by ring, map_add, map_one]
      simp [← Complex.exp_conj, htwo]

/-- Membership of the negative offset in the published lower-orthant quantile set. -/
def reflectedFeasible (V : Matrix (Fin 2) (Fin 2) ℝ) (ε : Set.Ioo (0:ℝ) 1)
    (b : Fin 2 → ℝ) : Prop :=
  1-ε.1 ≤ (multivariateGaussian 0 V).real {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ -b 0 ∧ x 1 ≤ -b 1}

theorem reflectedFeasible_iff (V : Matrix (Fin 2) (Fin 2) ℝ) (hV : V.PosSemidef)
    (ε : Set.Ioo (0:ℝ) 1) (b : Fin 2 → ℝ) :
    reflectedFeasible V ε b ↔ gaussianFeasible V ε b := by
  unfold reflectedFeasible gaussianFeasible
  have he : (multivariateGaussian 0 V) (thresholdOrthant b) =
      (multivariateGaussian 0 V) {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ -b 0 ∧ x 1 ≤ -b 1} := by
    conv_lhs => rw [← centeredGaussian_reflection V hV]
    rw [Measure.map_apply (by fun_prop) (isClosed_thresholdOrthant b).measurableSet]
    congr 1
    ext x
    change (b 0 ≤ -(x 0) ∧ b 1 ≤ -(x 1)) ↔ _
    change (b 0 ≤ -(x 0) ∧ b 1 ≤ -(x 1)) ↔ (x 0 ≤ -b 0 ∧ x 1 ≤ -b 1)
    constructor <;> rintro ⟨h₀,h₁⟩ <;> constructor <;> linarith
  unfold Measure.real
  rw [he]

end DMMAC
