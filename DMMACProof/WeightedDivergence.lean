import DMMACProof.DensityTransfer
import DMMACProof.SuccessDivergence

/-! The weighted combination of the two log-likelihood identities in Lemma 2. -/
namespace DMMAC

theorem success_weightedDensity_identity {X₁ X₂ Y : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y] [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    {n M₁ M₂ : ℕ} (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hW : ∀ x y, 0 < W.transition x y) (hp : 0 < rectSuccess W c A B) (α : ℝ) :
    eventMean (retainedJoint W c A B) (retainedSuccess c A B) (rectWeightedDensitySum W c A B α) =
      weightedLogSize α A.card B.card + Real.log (rectSuccess W c A B) +
        α * rectOutputDivergence W c A B + (1-α) * rectUserDivergence W c A B := by
  rw [rectWeighted_eventMean_eq W c A B α, success_userDensity_identity W c A B hA hB hW hp,
    success_sumDensity_identity W c A B hA hB hW hp]
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hb : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  rw [Real.log_mul ha hp.ne', Real.log_mul (mul_ne_zero ha hb) hp.ne', Real.log_mul ha hb]
  unfold weightedLogSize
  ring

end DMMAC
