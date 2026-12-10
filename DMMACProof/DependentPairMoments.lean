import DMMACProof.DependentPairDensity

/-! Average noise, correlated input means, and the paired sum dispersion. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
noncomputable section

private theorem dependentPair_input_mean (q ρ : ℝ) :
    expect (prodDist (binaryPairLaw (-ρ)) (binaryPairLaw ρ)) (dependentPairInputMean q) =
      dependentD q := by
  simp [expect,Fintype.sum_prod_type,prodDist,binaryPairLaw,binarySign,
    dependentPairInputMean,dependentMean] <;> ring

set_option maxHeartbeats 800000 in
/-- The two centered means have covariance minus the one-use interaction
variance times the square of the correlation magnitude. -/
theorem dependentPair_mean_covariance (q ρ : ℝ) :
    expect (prodDist (binaryPairLaw (-ρ)) (binaryPairLaw ρ)) (fun x =>
      (dependentMean q x.1.1 x.2.1 - dependentD q/2) *
      (dependentMean q x.1.2 x.2.2 - dependentD q/2)) =
      dependentInteraction q * (-ρ) * ρ := by
  simp [expect,Fintype.sum_prod_type,prodDist,binaryPairLaw,binarySign,
    dependentMean,dependentInteraction] <;> ring

set_option maxHeartbeats 900000 in
theorem dependentPair_input_mean_variance (q ρ : ℝ) (hρ : |ρ| ≤ 1) :
    variance (prodDist (binaryPairLaw (-ρ)) (binaryPairLaw ρ)) (dependentPairInputMean q) =
      2*dependentInteraction q*(1-ρ^2) := by
  have hp := (binaryPairLaw_marginals (show |(-ρ)| ≤ 1 by simpa using hρ)).pmf
  have hq := (binaryPairLaw_marginals hρ).pmf
  rw [variance_eq (hp.prodDist hq), dependentPair_input_mean]
  simp [expect,Fintype.sum_prod_type,prodDist,binaryPairLaw,binarySign,
    dependentPairInputMean,dependentMean,dependentInteraction] <;> ring

set_option maxHeartbeats 800000 in
theorem dependentPair_noise_mean (q : Set.Ioo (0 : ℝ) (1/2)) (ρ : ℝ) :
    expect (prodDist (binaryPairLaw (-ρ)) (binaryPairLaw ρ)) (fun x =>
      variance ((dependentMAC q).paired.transition x) (fun y =>
        infoDensity (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) (x,y) 1)) =
      2*dependentNoise q.1 := by
  have h (x : (Bool × Bool) × (Bool × Bool)) :
      variance ((dependentMAC q).paired.transition x) (fun y =>
        infoDensity (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) (x,y) 1) =
      (if x.1.1 = x.2.1 then 2*dependentNoise q.1 else 0) +
      (if x.1.2 = x.2.2 then 2*dependentNoise q.1 else 0) := by
    exact dependentPair_given_inputs_variance q ρ x.1 x.2
  simp_rw [h]
  simp [expect,Fintype.sum_prod_type,prodDist,binaryPairLaw,binarySign] <;> ring

/-- The sum-coordinate correction means are both constant over an entire pair. -/
theorem dependentPair_individual_means (q : Set.Ioo (0 : ℝ) (1/2)) (ρ : ℝ) :
    (∀ a, meanGivenFirst (dependentMAC q).paired (binaryPairLaw ρ)
      (fun z => infoDensity (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) z 1) a =
        dependentD q.1) ∧
    (∀ b, meanGivenSecond (dependentMAC q).paired (binaryPairLaw (-ρ))
      (fun z => infoDensity (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) z 1) b =
        dependentD q.1) := by
  constructor
  · rintro ⟨a,a'⟩
    unfold meanGivenFirst
    simp_rw [dependentPair_given_inputs_mean]
    cases a <;> cases a' <;>
      simp [expect,Fintype.sum_prod_type,binaryPairLaw,binarySign,
        dependentPairInputMean,dependentMean] <;> ring
  · rintro ⟨b,b'⟩
    unfold meanGivenSecond
    simp_rw [dependentPair_given_inputs_mean]
    cases b <;> cases b' <;>
      simp [expect,Fintype.sum_prod_type,binaryPairLaw,binarySign,
        dependentPairInputMean,dependentMean] <;> ring

theorem dependentPair_sum_information (q : Set.Ioo (0 : ℝ) (1/2)) (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    macInfo₁₂ (binaryPairLaw (-ρ)) (binaryPairLaw ρ) (dependentMAC q).paired.transition =
      dependentD q.1 := by
  have hp := (binaryPairLaw_marginals (show |(-ρ)| ≤ 1 by simpa using hρ)).pmf
  have hq := (binaryPairLaw_marginals hρ).pmf
  rw [← mean_infoDensity_one (dependentMAC q).paired hp hq]
  have he : (∑ z, macJoint (binaryPairLaw (-ρ)) (binaryPairLaw ρ) (dependentMAC q).paired.transition z *
        infoDensity (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) z 1) =
      expect (macJoint (binaryPairLaw (-ρ)) (binaryPairLaw ρ) (dependentMAC q).paired.transition)
        (fun z => infoDensity (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) z 1) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  change expect (jointOf (prodDist (binaryPairLaw (-ρ)) (binaryPairLaw ρ))
    (dependentMAC q).paired.transition) _ = _
  rw [finite_joint_expect]
  have h (x : (Bool × Bool) × (Bool × Bool)) :
      expect ((dependentMAC q).paired.transition x) (fun y =>
        infoDensity (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) (x,y) 1) =
        dependentPairInputMean q.1 x :=
    dependentPair_given_inputs_mean q ρ x.1 x.2
  simp_rw [h]
  exact dependentPair_input_mean _ _

/-- The variance in the paired constant-composition normal approximation. -/
theorem dependentPair_sum_dispersion (q : Set.Ioo (0 : ℝ) (1/2)) (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    dispersion (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) 1 1 =
      2*(dependentNoise q.1 + dependentInteraction q.1*(1-ρ^2)) := by
  have hp := (binaryPairLaw_marginals (show |(-ρ)| ≤ 1 by simpa using hρ)).pmf
  have hq := (binaryPairLaw_marginals hρ).pmf
  obtain ⟨hma,hmb⟩ := dependentPair_individual_means q ρ
  rw [dispersion_sum_eq_variance_of_constant_means (dependentMAC q).paired hp hq _ _ hma hmb]
  change variance (jointOf (prodDist (binaryPairLaw (-ρ)) (binaryPairLaw ρ))
    (dependentMAC q).paired.transition) _ = _
  rw [variance_jointOf (hp.prodDist hq) (dependentMAC q).paired.stochastic, dependentPair_noise_mean]
  have h (x : (Bool × Bool) × (Bool × Bool)) :
      expect ((dependentMAC q).paired.transition x) (fun y =>
        infoDensity (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) (x,y) 1) =
      dependentPairInputMean q.1 x :=
    dependentPair_given_inputs_mean q ρ x.1 x.2
  simp_rw [h]
  rw [dependentPair_input_mean_variance _ _ hρ]
  ring

end
end DMMAC
