import DMMACProof.SupportedOutputTensorization
import DMMACProof.AdderInputEnergy
import DMMACProof.CenteredMeans
import DMMACProof.RetainedOutputEnergy

/-! A single user's label controls the mean energy of its input word even
when both users have identical conditional output rows at the optimizer. -/
namespace DMMAC

open InfoTheory Finset
noncomputable section
universe u

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}

/-- The success-law label energy bound without a positive-transition
assumption. This also applies to labels containing both retained messages. -/
theorem success_labelEnergy_supported {Γ : Type*} [Fintype Γ] (W : Channel Bool Bool Y)
    (c : Code Bool Bool Y n M₁ M₂) {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hp : 0 < rectSuccess W c A B)
    (label : RectangleObservation A B Y n → Γ) :
    let μ := retainedJoint W c A B
    let Q := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
    labelEnergy (successPosterior W c A B) label Prod.snd Q ≤
      2 * (rectOutputDivergence W c A B + entropyRV μ label / rectSuccess W c A B) := by
  intro μ Q
  have hq (t : Fin n) : IsPMF (Q t) := outputLaw_isPMF W
    (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)
  have hμ := retainedJoint_isPMF W c hA hB
  obtain ⟨hac,hbudget⟩ := retained_label_divergence_supported W c hA hB hp label
  exact (labelEnergy_le_jointKL_supported _ (successPosterior_isPMF W c hA hB hp)
    label Prod.snd (hμ.dist label) Q hq hac).trans
      (mul_le_mul_of_nonneg_left hbudget (by norm_num))

private theorem adder_output_size {O d D H p p₀ K : ℝ}
    (h₀ : 0 < p₀) (hp : p₀ ≤ p) (hD : 0 ≤ D) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hd : d ≤ K*D)
    (hB : O ≤ 2*(d+H/p)+54*D/p) :
    O ≤ (2*K+56/p₀)*(D+H) := by
  have hH' : H/p ≤ H/p₀ := div_le_div_of_nonneg_left hH h₀ hp
  have hD' : 54*D/p ≤ 54*D/p₀ := div_le_div_of_nonneg_left (by positivity) h₀ hp
  calc
    O ≤ 2*(K*D+H/p₀)+54*D/p₀ := by linarith only [hB,hd,hH',hD']
    _ ≤ _ := by
      have ha := mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) h₀.le) hD
      have hb := mul_nonneg (show 0 ≤ 2*K+54/p₀ by positivity) hH
      have he : (2*K+56/p₀)*(D+H) - (2*(K*D+H/p₀)+54*D/p₀) =
          (2/p₀)*D + (2*K+54/p₀)*H := by ring
      linarith only [ha,hb,he]

set_option maxHeartbeats 1500000 in
/-- The conditional input-mean estimate for the adder proof, at any
divergence budget at least as large as the original rectangle scale. -/
theorem adder_codebook_mean_bounds (W : Channel Bool Bool Y)
    (g : Y → ℝ) (hg : ∀ a b, (∑ y, W.transition (a,b) y*g y) = binaryValue a+binaryValue b)
    (c : Code Bool Bool Y n M₁ M₂) {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hn : 3 ≤ n)
    {p₀ KD D : ℝ} (hp₀ : 0 < p₀) (hp : p₀ ≤ rectSuccess W c A B)
    (hKD : 0 ≤ KD) (hD : rectDelta n ≤ D)
    (hbudget : rectOutputDivergence W c A B ≤ KD*D)
    (ht : rectProductTestBound W c A B (rectEta n)) :
    let μ := retainedJoint W c A B
    let K := (2*(∑ y, (g y)^2))*(2*KD+56/p₀)
    CodebookMeanBound.{u} μ (fun z => z.1.1) (fun z => c.enc₁ z.1.1.val) (rectInput₁ c A) K D ∧
    CodebookMeanBound.{u} μ (fun z => z.1.2) (fun z => c.enc₂ z.1.2.val) (rectInput₂ c B) K D := by
  intro μ K
  have hμ := retainedJoint_isPMF W c hA hB
  have hp' := hp₀.trans_le hp
  have hd : 0 ≤ D := (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)).trans hD
  have hg₀ : 0 ≤ 2*(∑ y, (g y)^2) := mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => sq_nonneg _))
  constructor
  · intro Γ _ f
    let L := fun z : RectangleObservation A B Y n => f z.1.1
    have h0 := first_labelEnergy_le W c hn hA hB hp' ht f
    have h1 := success_labelEnergy_supported W c hA hB hp' L
    have hQ := adder_first_label_input_energy W g hg c hA hB f
    dsimp only at h0 h1 hQ
    have hO := h0.trans (add_le_add h1 le_rfl)
    have hO' : labelEnergy μ L Prod.snd (fun t =>
        outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)) ≤ 2*(rectOutputDivergence W c A B + entropyRV μ L / rectSuccess W c A B) +
        54*D/rectSuccess W c A B := by
      refine hO.trans (add_le_add le_rfl ?_)
      have hl := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 54)) hp'.le
      norm_num only [Fintype.card_bool,Nat.cast_ofNat] at *
      convert hl using 1 <;> ring
    have hE := adder_output_size hp₀ hp hd (entropyRV_nonneg hμ L) hKD hbudget hO'
    have hr := hQ.trans (mul_le_mul_of_nonneg_left hE hg₀)
    exact (expect_sq_conditionalCenteredStack hμ L (fun z => c.enc₁ z.1.1.val)
      (rectInput₁ c A)).le.trans (by dsimp [K]; simpa only [mul_assoc] using hr)
  · intro Γ _ f
    let L := fun z : RectangleObservation A B Y n => f z.1.2
    have h0 := second_labelEnergy_le W c hn hA hB hp' ht f
    have h1 := success_labelEnergy_supported W c hA hB hp' L
    have hQ := adder_second_label_input_energy W g hg c hA hB f
    dsimp only at h0 h1 hQ
    have hO := h0.trans (add_le_add h1 le_rfl)
    have hO' : labelEnergy μ L Prod.snd (fun t =>
        outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)) ≤ 2*(rectOutputDivergence W c A B + entropyRV μ L / rectSuccess W c A B) +
        54*D/rectSuccess W c A B := by
      refine hO.trans (add_le_add le_rfl ?_)
      have hl := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 54)) hp'.le
      norm_num only [Fintype.card_bool,Nat.cast_ofNat] at *
      convert hl using 1 <;> ring
    have hE := adder_output_size hp₀ hp hd (entropyRV_nonneg hμ L) hKD hbudget hO'
    have hr := hQ.trans (mul_le_mul_of_nonneg_left hE hg₀)
    exact (expect_sq_conditionalCenteredStack hμ L (fun z => c.enc₂ z.1.2.val)
      (rectInput₂ c B)).le.trans (by dsimp [K]; simpa only [mul_assoc] using hr)

end
end DMMAC
