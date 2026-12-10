import DMMACProof.AdderExampleEntropies
import DMMACProof.InformationDensity

/-! The two one-use mutual informations for the generalized adder examples. -/
namespace DMMAC

open InfoTheory Real Finset

private theorem bool_pmf_false_adder {p : Bool → ℝ} (hp : IsPMF p) :
    p false = 1-p true := by
  have h := hp.sum_eq_one
  rw [Fintype.sum_bool] at h
  linarith

theorem adderBool_entropy {p : Bool → ℝ} (hp : IsPMF p) :
    entropy p = binEntropy (p true) := by
  have he : p = fun b => if b then p true else 1-p true := by
    funext b
    cases b <;> simp [bool_pmf_false_adder hp]
  exact (congrArg entropy he).trans (entropy_bernoulli _)

private theorem negMulLog_half : negMulLog (1/2 : ℝ) = log 2/2 := by
  rw [negMulLog,one_div,log_inv]
  ring

private theorem negMulLog_half_inv : negMulLog ((2:ℝ)⁻¹) = log 2/2 := by
  simpa only [one_div] using negMulLog_half

private theorem negMulLog_halved (a : ℝ) : negMulLog (a/2) =
    negMulLog a/2 + a*(log 2/2) := by
  rw [show a/2 = a*(1/2) by ring,negMulLog_mul,negMulLog_half]
  ring

private theorem adderNoise_row_entropy (x : Bool × Bool) :
    entropy (adderNoiseChannel.transition x) = log 2 := by
  obtain ⟨a,b⟩ := x
  rw [entropy_eq_sum_negMulLog,Fin.sum_univ_four]
  cases a <;> cases b <;>
    simp [adderNoiseChannel,binarySum,adderNoiseRows] <;> rw [negMulLog_half_inv] <;> ring

private theorem adderNoise_conditional_entropy {p : Bool → ℝ} (hp : IsPMF p) (b : Bool) :
    entropy (outDist p (fun a => adderNoiseChannel.transition (a,b))) = log 2+entropy p/2 := by
  have he : outDist p (fun a => adderNoiseChannel.transition (a,b)) =
      if b then ![0,p false/2,1/2,p true/2] else ![p false/2,1/2,p true/2,0] := by
    funext y
    cases b <;> fin_cases y <;>
      simp [outDist,adderNoiseChannel,binarySum,adderNoiseRows,bool_pmf_false_adder hp] <;> ring
  rw [he,entropy_eq_sum_negMulLog,entropy_eq_sum_negMulLog,
    Fin.sum_univ_four,Fintype.sum_bool]
  cases b <;> simp [negMulLog_halved] <;>
    rw [negMulLog_half_inv,bool_pmf_false_adder hp] <;> ring

theorem adderNoise_info_first {p₁ p₂ : Bool → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    macInfo₁ p₁ p₂ adderNoiseChannel.transition = entropy p₁/2 := by
  rw [macInfo₁_eq_sum h₁ h₂ adderNoiseChannel.stochastic]
  have he (b : Bool) : mutualInfoOf p₁ (fun a => adderNoiseChannel.transition (a,b)) =
      entropy p₁/2 := by
    rw [mutualInfoOf_eq h₁ (fun a => adderNoiseChannel.stochastic (a,b)),
      adderNoise_conditional_entropy h₁]
    simp_rw [adderNoise_row_entropy]
    rw [← sum_mul,h₁.sum_eq_one,one_mul]
    ring
  simp_rw [he]
  rw [← sum_mul,h₂.sum_eq_one,one_mul]

theorem adderNoise_outputLaw {p₁ p₂ : Bool → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    outputLaw adderNoiseChannel p₁ p₂ = adderNoiseLaw (p₁ true) (p₂ true) := by
  funext y
  fin_cases y <;> simp [outputLaw_eq_sum,adderNoiseChannel,adderNoiseRows,binarySum,adderNoiseLaw,
    bool_pmf_false_adder h₁,bool_pmf_false_adder h₂] <;> ring

theorem adderNoise_info_sum {p₁ p₂ : Bool → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    macInfo₁₂ p₁ p₂ adderNoiseChannel.transition =
      entropy (adderNoiseLaw (p₁ true) (p₂ true))-log 2 := by
  change mutualInfoOf (prodDist p₁ p₂) adderNoiseChannel.transition = _
  rw [mutualInfoOf_eq (h₁.prodDist h₂) adderNoiseChannel.stochastic]
  change entropy (outputLaw adderNoiseChannel p₁ p₂) - _ = _
  rw [adderNoise_outputLaw h₁ h₂]
  simp_rw [adderNoise_row_entropy]
  rw [← sum_mul,(h₁.prodDist h₂).sum_eq_one,one_mul]

private def adderEraseLaw (δ : ℝ) (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![(1-δ)*p 0,(1-δ)*p 1,(1-δ)*p 2,δ]

private theorem adderEraseLaw_entropy (δ : ℝ) (p : Fin 3 → ℝ) (hp : ∑ i, p i = 1) :
    entropy (adderEraseLaw δ p) = binEntropy δ + (1-δ)*entropy p := by
  rw [entropy_eq_sum_negMulLog,entropy_eq_sum_negMulLog,
    Fin.sum_univ_four,Fin.sum_univ_three,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [Fin.sum_univ_three] at hp
  simp only [adderEraseLaw,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,negMulLog_mul]
  linear_combination negMulLog (1-δ) * hp

private theorem adderErase_row_entropy (δ : Set.Ico (0:ℝ) 1) (x : Bool × Bool) :
    entropy ((adderEraseChannel δ).transition x) = binEntropy δ.1 := by
  obtain ⟨a,b⟩ := x
  rw [entropy_eq_sum_negMulLog,Fin.sum_univ_four,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  cases a <;> cases b <;> simp [adderEraseChannel,adderEraseRows,binarySum] <;> ring

private theorem adderErase_conditional_entropy (δ : Set.Ico (0:ℝ) 1)
    {p : Bool → ℝ} (hp : IsPMF p) (b : Bool) :
    entropy (outDist p (fun a => (adderEraseChannel δ).transition (a,b))) =
      binEntropy δ.1 + (1-δ.1)*entropy p := by
  let r : Fin 3 → ℝ := if b then ![0,p false,p true] else ![p false,p true,0]
  have hr : outDist p (fun a => (adderEraseChannel δ).transition (a,b)) = adderEraseLaw δ.1 r := by
    funext y
    cases b <;> fin_cases y <;>
      simp [outDist,adderEraseChannel,adderEraseRows,binarySum,adderEraseLaw,r,
        bool_pmf_false_adder hp] <;> ring
  have hm : ∑ i, r i = 1 := by
    cases b <;> simp [r,Fin.sum_univ_three,bool_pmf_false_adder hp]
  have he : entropy r = entropy p := by
    rw [entropy_eq_sum_negMulLog,entropy_eq_sum_negMulLog,Fin.sum_univ_three,Fintype.sum_bool]
    cases b <;> simp [r] <;> ring
  rw [hr,adderEraseLaw_entropy _ _ hm,he]

theorem adderErase_info_first (δ : Set.Ico (0:ℝ) 1)
    {p₁ p₂ : Bool → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    macInfo₁ p₁ p₂ (adderEraseChannel δ).transition = (1-δ.1)*entropy p₁ := by
  rw [macInfo₁_eq_sum h₁ h₂ (adderEraseChannel δ).stochastic]
  have he (b : Bool) : mutualInfoOf p₁ (fun a => (adderEraseChannel δ).transition (a,b)) =
      (1-δ.1)*entropy p₁ := by
    rw [mutualInfoOf_eq h₁ (fun a => (adderEraseChannel δ).stochastic (a,b)),
      adderErase_conditional_entropy δ h₁]
    simp_rw [adderErase_row_entropy]
    rw [← sum_mul,h₁.sum_eq_one,one_mul]
    ring
  simp_rw [he]
  rw [← sum_mul,h₂.sum_eq_one,one_mul]

theorem adderErase_info_sum (δ : Set.Ico (0:ℝ) 1)
    {p₁ p₂ : Bool → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    macInfo₁₂ p₁ p₂ (adderEraseChannel δ).transition =
      (1-δ.1)*entropy (adderSumLaw (p₁ true) (p₂ true)) := by
  let r := adderSumLaw (p₁ true) (p₂ true)
  have hr : outputLaw (adderEraseChannel δ) p₁ p₂ = adderEraseLaw δ.1 r := by
    funext y
    fin_cases y <;>
      simp [outputLaw_eq_sum,adderEraseChannel,adderEraseRows,binarySum,adderEraseLaw,r,
        adderSumLaw,bool_pmf_false_adder h₁,bool_pmf_false_adder h₂] <;> ring
  have hm : ∑ i, r i = 1 := by
    simp [r,adderSumLaw,Fin.sum_univ_three]
    ring
  change mutualInfoOf (prodDist p₁ p₂) (adderEraseChannel δ).transition = _
  rw [mutualInfoOf_eq (h₁.prodDist h₂) (adderEraseChannel δ).stochastic]
  change entropy (outputLaw (adderEraseChannel δ) p₁ p₂) - _ = _
  rw [hr,adderEraseLaw_entropy _ _ hm]
  simp_rw [adderErase_row_entropy]
  rw [← sum_mul,(h₁.prodDist h₂).sum_eq_one,one_mul]
  dsimp [r]
  ring

end DMMAC

