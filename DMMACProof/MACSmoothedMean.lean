import DMMACProof.MACSmoothedInformation

/-! The one-letter mean of each smoothed density and its bias. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

private theorem weighted_log_diff {m a q s τ : ℝ} (hm : 0 ≤ m) (hτ : 0 ≤ τ) (hτ' : τ < 1)
    (hs : 0 ≤ s) (h : 0 < m → 0 < a ∧ 0 < q) :
    m*(Real.log (a/((1-τ)*q+τ*s)) - Real.log (a/q)) = m*Real.log (q/((1-τ)*q+τ*s)) := by
  by_cases hz : m = 0
  · simp [hz]
  · obtain ⟨ha,hq⟩ := h (lt_of_le_of_ne hm (Ne.symm hz))
    have hsm := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hτ') hq) (mul_nonneg hτ hs)
    rw [Real.log_div ha.ne' hsm.ne',Real.log_div ha.ne' hq.ne',Real.log_div hq.ne' hsm.ne']
    ring

variable (W : Channel X₁ X₂ Y) {n : ℕ}
  {p₁ s₁ : X₁ → ℝ} {p₂ s₂ : X₂ → ℝ}

private theorem user_log_bias_identity (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂) (hs₁ : IsPMF s₁)
    (hτ' : smoothingWeight n < 1) :
    (∑ z, macJoint p₁ p₂ W.transition z * smoothInfoDensity W n p₁ s₁ p₂ s₂ z 0) -
      macInfo₁ p₁ p₂ W.transition =
      ∑ b, p₂ b * relEntropyReal (outputGivenSecond W p₁ b) (smoothOutputGivenSecond W n p₁ s₁ b) := by
  let μ := macJoint p₁ p₂ W.transition
  let Q := outputGivenSecond W p₁
  let S := smoothOutputGivenSecond W n p₁ s₁
  let g := fun b y => Real.log (Q b y/S b y)
  have hμ := macJoint_isPMF hp₁ hp₂ W.stochastic
  rw [← mean_infoDensity_zero W hp₁ hp₂,← sum_sub_distrib]
  calc
    _ = ∑ z : (X₁ × X₂) × Y, μ z*g z.1.2 z.2 := by
      apply sum_congr rfl
      intro z _
      rw [← mul_sub]
      exact weighted_log_diff (hμ.nonneg z) (smoothingWeight_nonneg n) hτ'
        ((outputGivenSecond_isChannel W hs₁ _).nonneg _) (fun hz =>
          ⟨(infoDensity_support W hp₁ hp₂ z hz).1,(infoDensity_support W hp₁ hp₂ z hz).2.1⟩)
    _ = ∑ b, ∑ y, ∑ a, μ ((a,b),y)*g b y := by
      simp only [Fintype.sum_prod_type]
      calc
        _ = ∑ b, ∑ a, ∑ y, μ ((a,b),y)*g b y := sum_comm
        _ = _ := sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      apply sum_congr rfl
      intro b _
      rw [relEntropyReal,mul_sum]
      apply sum_congr rfl
      intro y _
      rw [← sum_mul,show (∑ a, μ ((a,b),y)) = p₂ b*Q b y from outputGivenSecond_joint W p₁ p₂ b y]
      unfold g Q S
      ring

private theorem sum_log_bias_identity (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂)
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (hτ' : smoothingWeight n < 1) :
    (∑ z, macJoint p₁ p₂ W.transition z * smoothInfoDensity W n p₁ s₁ p₂ s₂ z 1) -
      macInfo₁₂ p₁ p₂ W.transition =
      relEntropyReal (outputLaw W p₁ p₂) (smoothOutputLaw W n p₁ s₁ p₂ s₂) := by
  let μ := macJoint p₁ p₂ W.transition
  let Q := outputLaw W p₁ p₂
  let S := smoothOutputLaw W n p₁ s₁ p₂ s₂
  let g := fun y => Real.log (Q y/S y)
  have hμ := macJoint_isPMF hp₁ hp₂ W.stochastic
  rw [← mean_infoDensity_one W hp₁ hp₂,← sum_sub_distrib]
  calc
    _ = ∑ z : (X₁ × X₂) × Y, μ z*g z.2 := by
      apply sum_congr rfl
      intro z _
      rw [← mul_sub]
      exact weighted_log_diff (hμ.nonneg z) (smoothingWeight_nonneg n) hτ'
        ((outputLaw_isPMF W hs₁ hs₂).nonneg _) (fun hz =>
          ⟨(infoDensity_support W hp₁ hp₂ z hz).1,(infoDensity_support W hp₁ hp₂ z hz).2.2⟩)
    _ = ∑ y, InfoTheory.dist μ Prod.snd y * g y := (sum_dist_mul μ Prod.snd g).symm
    _ = _ := by
      rw [show InfoTheory.dist μ Prod.snd = Q from (outputLaw_eq_marginal W p₁ p₂).symm]
      rfl

/-- The smoothing adds a nonnegative correction to the retained-letter mean.
Each coordinate's correction is at most minus the log of the original weight. -/
theorem smoothInfoDensity_mean_bias (hn : 2 ≤ n)
    (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂) (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (j : Fin 2) :
    let I : Fin 2 → ℝ := ![macInfo₁ p₁ p₂ W.transition,macInfo₁₂ p₁ p₂ W.transition]
    let m := ∑ z, macJoint p₁ p₂ W.transition z * smoothInfoDensity W n p₁ s₁ p₂ s₂ z j
    0 ≤ m-I j ∧ m-I j ≤ -Real.log (1-smoothingWeight n) := by
  have hτ := smoothingWeight_nonneg n
  have hτ' : smoothingWeight n < 1 := (smoothingWeight_le_half hn).trans_lt (by norm_num)
  fin_cases j
  · let d := (∑ z, macJoint p₁ p₂ W.transition z * smoothInfoDensity W n p₁ s₁ p₂ s₂ z 0) -
      macInfo₁ p₁ p₂ W.transition
    change 0 ≤ d ∧ d ≤ _
    rw [show d = _ from user_log_bias_identity W hp₁ hp₂ hs₁ hτ']
    have h (b : X₂) := smoothPMF_relativeEntropy_bias hτ hτ'
      (outputGivenSecond_isChannel W hp₁ b) (outputGivenSecond_isChannel W hs₁ b)
    refine ⟨sum_nonneg (fun b _ => mul_nonneg (hp₂.nonneg b) (h b).1),?_⟩
    calc
      _ ≤ ∑ b, p₂ b * (-Real.log (1-smoothingWeight n)) :=
        sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (h b).2 (hp₂.nonneg b))
      _ = _ := by rw [← sum_mul,hp₂.sum_eq_one,one_mul]
  · let d := (∑ z, macJoint p₁ p₂ W.transition z * smoothInfoDensity W n p₁ s₁ p₂ s₂ z 1) -
      macInfo₁₂ p₁ p₂ W.transition
    change 0 ≤ d ∧ d ≤ _
    rw [show d = _ from sum_log_bias_identity W hp₁ hp₂ hs₁ hs₂ hτ']
    exact smoothPMF_relativeEntropy_bias hτ hτ' (outputLaw_isPMF W hp₁ hp₂)
      (outputLaw_isPMF W hs₁ hs₂)

end
end DMMAC

