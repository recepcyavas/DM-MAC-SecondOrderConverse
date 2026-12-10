import DMMACProof.DependentMACMoments
import DMMACProof.DependentPairLaws
import DMMACProof.PairedChannel

/-! The information density and its conditional moments for a paired use. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

theorem outputLaw_paired_eq_twoUse (W : Channel X₁ X₂ Y) (p : X₁ × X₁ → ℝ)
    (q : X₂ × X₂ → ℝ) : outputLaw W.paired p q = twoUseOutput W p q := by
  funext yy
  obtain ⟨y,y'⟩ := yy
  rw [outputLaw_eq_sum, twoUseOutput_eq_sum]
  simp only [Fintype.sum_prod_type,Channel.paired_transition]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

theorem dependentPair_outputLaw (q : Set.Ioo (0 : ℝ) (1/2)) (ρ : ℝ) :
    outputLaw (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) =
      prodDist binaryUniform binaryUniform := by
  rw [outputLaw_paired_eq_twoUse, dependentMAC_pair_output_uniform]

/-- The sum density of a paired use is the sum of the two one-use densities. -/
theorem dependentPair_sum_density (q : Set.Ioo (0 : ℝ) (1/2)) (ρ : ℝ)
    (a b y : Bool × Bool) :
    infoDensity (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) ((a,b),y) 1 =
      infoDensity (dependentMAC q) binaryUniform binaryUniform ((a.1,b.1),y.1) 1 +
      infoDensity (dependentMAC q) binaryUniform binaryUniform ((a.2,b.2),y.2) 1 := by
  rw [dependentMAC_sum_density, dependentMAC_sum_density]
  change Real.log ((dependentMAC q).paired.transition (a,b) y /
      outputLaw (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) y) = _
  rw [dependentPair_outputLaw]
  let w₁ := (dependentMAC q).transition (a.1,b.1) y.1
  let w₂ := (dependentMAC q).transition (a.2,b.2) y.2
  have h₁ : 0 < w₁ := dependentMAC_pos q _ _
  have h₂ : 0 < w₂ := dependentMAC_pos q _ _
  simp only [Channel.paired_transition,prodDist,binaryUniform_apply]
  change Real.log (w₁*w₂/((1/2:ℝ)*(1/2))) = Real.log (2*w₁) + Real.log (2*w₂)
  rw [← Real.log_mul (mul_ne_zero (by norm_num) h₁.ne') (mul_ne_zero (by norm_num) h₂.ne')]
  congr 1
  ring

def dependentPairInputMean (q : ℝ) (x : (Bool × Bool) × (Bool × Bool)) : ℝ :=
  dependentMean q x.1.1 x.2.1 + dependentMean q x.1.2 x.2.2

theorem dependentPair_given_inputs_mean (q : Set.Ioo (0 : ℝ) (1/2)) (ρ : ℝ)
    (a b : Bool × Bool) :
    expect ((dependentMAC q).paired.transition (a,b)) (fun y =>
      infoDensity (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) ((a,b),y) 1) =
      dependentPairInputMean q.1 (a,b) := by
  simp_rw [dependentPair_sum_density]
  change expect (prodDist ((dependentMAC q).transition (a.1,b.1))
    ((dependentMAC q).transition (a.2,b.2))) _ = _
  rw [expect_add,
    expect_prod_fst _ _ (fun y => infoDensity (dependentMAC q) binaryUniform binaryUniform
      ((a.1,b.1),y.1) 1),
    expect_prod_snd _ _ (fun y => infoDensity (dependentMAC q) binaryUniform binaryUniform
      ((a.2,b.2),y.2) 1)]
  simp only [expect_const ((dependentMAC q).stochastic _), dependentMAC_conditional_mean,
    dependentPairInputMean]

theorem dependentPair_given_inputs_variance (q : Set.Ioo (0 : ℝ) (1/2)) (ρ : ℝ)
    (a b : Bool × Bool) :
    variance ((dependentMAC q).paired.transition (a,b)) (fun y =>
      infoDensity (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) ((a,b),y) 1) =
      (if a.1 = b.1 then 2*dependentNoise q.1 else 0) +
        (if a.2 = b.2 then 2*dependentNoise q.1 else 0) := by
  simp_rw [dependentPair_sum_density]
  change variance (prodDist ((dependentMAC q).transition (a.1,b.1))
    ((dependentMAC q).transition (a.2,b.2))) _ = _
  have he := variance_add_independent ((dependentMAC q).stochastic (a.1,b.1))
    ((dependentMAC q).stochastic (a.2,b.2))
    (fun y => infoDensity (dependentMAC q) binaryUniform binaryUniform ((a.1,b.1),y) 1)
    (fun y => infoDensity (dependentMAC q) binaryUniform binaryUniform ((a.2,b.2),y) 1)
  rw [dependentMAC_conditional_variance, dependentMAC_conditional_variance] at he
  exact he

end
end DMMAC
