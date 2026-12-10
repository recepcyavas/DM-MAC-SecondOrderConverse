import DMMACProof.DependentPairMoments
import DMMACProof.DependentPairGap
import DMMACProof.PairedCapacity
import DMMACProof.DependentMACCapacity
import DMMACProof.PairedScaling
import DMMACProof.ScarlettSumFace

/-! Codes for the optimizing paired law and their transfer to the original MAC. -/
namespace DMMAC

open InfoTheory Filter Topology Asymptotics
noncomputable section

def dependentPairCoefficient (q ρ : ℝ) (ε : Set.Ioo (0:ℝ) 1) : ℝ :=
  -Real.sqrt (dependentNoise q + dependentInteraction q*(1-ρ^2))*normalTailInv ε

theorem dependentPair_capacity_attained (q : Set.Ioo (0 : ℝ) (1/2)) (ρ : ℝ)
    (hρ : |ρ| ≤ 1) :
    macInfo₁₂ (binaryPairLaw (-ρ)) (binaryPairLaw ρ) (dependentMAC q).paired.transition =
      weightedCapacity (dependentMAC q).paired sumRateWeight := by
  rw [dependentPair_sum_information q ρ hρ, paired_weightedCapacity, dependentMAC_capacity]
  ring

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1400000 in
theorem dependentPair_lower_expansion (q : Set.Ioo (0 : ℝ) (1/2))
    (ε : Set.Ioo (0:ℝ) 1) (ρ : ℝ) (hρ : |ρ| < 1)
    (source : ScarlettSumFaceInnerBound (dependentMAC q).paired ε) :
    ∃ r : ℕ → ℝ, r =o[atTop] sqrtBlock ∧ ∀ᶠ k : ℕ in atTop,
      blockLengthReal k * weightedCapacity (dependentMAC q) sumRateWeight +
        sqrtBlock k * dependentPairCoefficient q.1 ρ ε + r k ≤
      cStar (dependentMAC q) ⟨k+1,Nat.succ_pos k⟩ ε sumRateWeight := by
  let W := dependentMAC q
  let C := weightedCapacity W sumRateWeight
  let B := -Real.sqrt (dispersion W.paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) 1 1)*normalTailInv ε
  have hm : macInfo₁₂ (binaryPairLaw (-ρ)) (binaryPairLaw ρ) W.paired.transition =
      weightedCapacity W.paired sumRateWeight := dependentPair_capacity_attained q ρ hρ.le
  have hp := (binaryPairLaw_marginals (show |(-ρ)| ≤ 1 by simpa using hρ.le)).pmf
  have hq := (binaryPairLaw_marginals hρ.le).pmf
  obtain ⟨r,hr,hcode⟩ := scarlett_sum_logSizes W.paired ε sumRateWeight rfl hp hq hm
    (dependentPair_positiveGap q ρ hρ) source
  have hpair : ∀ᶠ k : ℕ in atTop,
      blockLengthReal k*(2*C) + sqrtBlock k*B + r k ≤
        cStar W.paired ⟨k+1,Nat.succ_pos k⟩ ε sumRateWeight := by
    filter_upwards [hcode] with k hk
    obtain ⟨M₁,M₂,c,hc,hlog⟩ := hk
    rw [hm, paired_weightedCapacity] at hlog
    have he : Real.log (M₁*M₂ : ℝ) = weightedLogSize sumRateWeight.1 M₁ M₂ := by
      rw [Real.log_mul (by exact_mod_cast hc.first_size_pos.ne') (by exact_mod_cast hc.second_size_pos.ne')]
      simp [weightedLogSize,sumRateWeight]
    rw [he] at hlog
    exact hlog.trans ((cStar_isGreatest W.paired ⟨k+1,Nat.succ_pos k⟩ ε sumRateWeight).2
      ⟨M₁,M₂,c,hc,rfl⟩)
  have hs : B/Real.sqrt 2 = dependentPairCoefficient q.1 ρ ε := by
    have hd := dependentPair_sum_dispersion q ρ hρ.le
    unfold B dependentPairCoefficient W
    rw [hd,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have h₂ := (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne'
    field_simp
  simpa only [hs] using lowerExpansion_of_paired W ε sumRateWeight C B r hr hpair

end
end DMMAC
