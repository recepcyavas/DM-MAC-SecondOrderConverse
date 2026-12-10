import DMMACProof.AdderExampleInformation
import DMMACProof.DependentMAC
import DMMACProof.OptimalFace

/-! Capacity, uniqueness, and full support for the examples in Section V. -/
namespace DMMAC

open InfoTheory Real

private theorem adder_pmf_eq_uniform {p : Bool → ℝ} (hp : IsPMF p)
    (h : p true = 1/2) : p = binaryUniform := by
  have hs := hp.sum_eq_one
  rw [Fintype.sum_bool] at hs
  funext b
  cases b <;> simp only [binaryUniform_apply] <;> linarith

private theorem adder_binaryUniform_entropy : entropy binaryUniform = log 2 := by
  rw [adderBool_entropy binaryUniform_isPMF, binaryUniform_apply, binEntropy_eq_log_two]
  norm_num

theorem adder_binaryUniform_fullSupport : FullSupport binaryUniform := fun b => by
  norm_num

private theorem entropy_le_of_square_gap {H H₀ A B s t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (h : H ≤ H₀-A*s^2-B*t^2) : H ≤ H₀ := by
  linarith only [h,mul_nonneg hA.le (sq_nonneg s),mul_nonneg hB.le (sq_nonneg t)]

private theorem zero_of_square_gap_eq {H H₀ A B s t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (h : H ≤ H₀-A*s^2-B*t^2) (he : H = H₀) :
    s = 0 ∧ t = 0 := by
  constructor
  · by_contra hn
    linarith only [h,he,mul_pos hA (sq_pos_of_ne_zero hn),mul_nonneg hB.le (sq_nonneg t)]
  · by_contra hn
    linarith only [h,he,mul_pos hB (sq_pos_of_ne_zero hn),mul_nonneg hA.le (sq_nonneg s)]

private theorem adderNoise_gap_coefficients : 0 < (2-log 3)/4 ∧ 0 < log 3/4 := by
  have h := log_lt_sub_one_of_pos (x := 3) (by norm_num) (by norm_num)
  have h' : 0 < log 3 := log_pos (by norm_num)
  constructor <;> linarith

private theorem adderErase_gap_coefficients : 0 < (1-log 2)/2 ∧ 0 < log 2/2 := by
  have h := log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
  have h' : 0 < log 2 := log_pos (by norm_num)
  constructor <;> linarith

private theorem adderNoise_sum_bound {p₁ p₂ : Bool → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    macInfo₁₂ p₁ p₂ adderNoiseChannel.transition ≤
      macInfo₁₂ binaryUniform binaryUniform adderNoiseChannel.transition ∧
    (macInfo₁₂ p₁ p₂ adderNoiseChannel.transition =
      macInfo₁₂ binaryUniform binaryUniform adderNoiseChannel.transition →
      p₁ = binaryUniform ∧ p₂ = binaryUniform) := by
  rw [adderNoise_info_sum h₁ h₂, adderNoise_info_sum binaryUniform_isPMF binaryUniform_isPMF]
  simp only [binaryUniform_apply]
  obtain ⟨hA,hB⟩ := adderNoise_gap_coefficients
  have h := adderNoiseLaw_entropy_gap (a := p₁ true) (b := p₂ true)
    ⟨h₁.nonneg _,h₁.le_one _⟩ ⟨h₂.nonneg _,h₂.le_one _⟩
  have h' : entropy (adderNoiseLaw (p₁ true) (p₂ true)) ≤ entropy (adderNoiseLaw (1/2) (1/2)) -
      ((2-log 3)/4)*(p₁ true+p₂ true-1)^2-(log 3/4)*(p₁ true-p₂ true)^2 := by
    nlinarith only [h]
  constructor
  · exact sub_le_sub_right (entropy_le_of_square_gap hA hB h') _
  · intro he
    have he' : entropy (adderNoiseLaw (p₁ true) (p₂ true)) =
        entropy (adderNoiseLaw (1/2) (1/2)) := by linarith only [he]
    obtain ⟨hs,ht⟩ := zero_of_square_gap_eq hA hB h' he'
    exact ⟨adder_pmf_eq_uniform h₁ (by linarith only [hs,ht]),
      adder_pmf_eq_uniform h₂ (by linarith only [hs,ht])⟩

private theorem adderErase_sum_bound (δ : Set.Ico (0:ℝ) 1)
    {p₁ p₂ : Bool → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    macInfo₁₂ p₁ p₂ (adderEraseChannel δ).transition ≤
      macInfo₁₂ binaryUniform binaryUniform (adderEraseChannel δ).transition ∧
    (macInfo₁₂ p₁ p₂ (adderEraseChannel δ).transition =
      macInfo₁₂ binaryUniform binaryUniform (adderEraseChannel δ).transition →
      p₁ = binaryUniform ∧ p₂ = binaryUniform) := by
  rw [adderErase_info_sum δ h₁ h₂,
    adderErase_info_sum δ binaryUniform_isPMF binaryUniform_isPMF]
  simp only [binaryUniform_apply]
  obtain ⟨hA,hB⟩ := adderErase_gap_coefficients
  have hs := adderSumLaw_entropy_gap (a := p₁ true) (b := p₂ true)
    ⟨h₁.nonneg _,h₁.le_one _⟩ ⟨h₂.nonneg _,h₂.le_one _⟩
  have h : entropy (adderSumLaw (p₁ true) (p₂ true)) ≤ entropy (adderSumLaw (1/2) (1/2)) -
      ((1-log 2)/2)*(p₁ true+p₂ true-1)^2-(log 2/2)*(p₁ true-p₂ true)^2 := by
    nlinarith only [hs]
  have hδ := sub_pos.mpr δ.2.2
  constructor
  · exact mul_le_mul_of_nonneg_left (entropy_le_of_square_gap hA hB h) hδ.le
  · intro he
    have he' := mul_left_cancel₀ hδ.ne' he
    obtain ⟨hs,ht⟩ := zero_of_square_gap_eq hA hB h he'
    exact ⟨adder_pmf_eq_uniform h₁ (by linarith only [hs,ht]),
      adder_pmf_eq_uniform h₂ (by linarith only [hs,ht])⟩

private theorem adder_optimizer_of_components {Y : Type*} [Fintype Y] [Nonempty Y]
    (W : Channel Bool Bool Y) (α : Set.Ioc (0:ℝ) 1)
    (hfirst : ∀ {p q : Bool → ℝ}, IsPMF p → IsPMF q →
      macInfo₁ p q W.transition ≤ macInfo₁ binaryUniform binaryUniform W.transition)
    (hsum : ∀ {p q : Bool → ℝ}, IsPMF p → IsPMF q →
      macInfo₁₂ p q W.transition ≤ macInfo₁₂ binaryUniform binaryUniform W.transition ∧
        (macInfo₁₂ p q W.transition = macInfo₁₂ binaryUniform binaryUniform W.transition →
          p = binaryUniform ∧ q = binaryUniform)) :
    IsUniqueProductMaximizer W α binaryUniform binaryUniform := by
  have hobj {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
      productObjective W α.1 p q ≤ productObjective W α.1 binaryUniform binaryUniform :=
    add_le_add (mul_le_mul_of_nonneg_left (hfirst hp hq) (sub_nonneg.mpr α.2.2))
      (mul_le_mul_of_nonneg_left (hsum hp hq).1 α.2.1.le)
  have hmax := weightedCapacity_isGreatest_product W α
  have hu := productObjective_le_weightedCapacity W α binaryUniform_isPMF binaryUniform_isPMF
  have hatt : productObjective W α.1 binaryUniform binaryUniform = weightedCapacity W α := by
    refine le_antisymm hu ?_
    obtain ⟨p,q,hp,hq,he⟩ := hmax.1
    rw [← he]
    exact hobj hp hq
  refine ⟨binaryUniform_isPMF,binaryUniform_isPMF,hatt,?_⟩
  intro p q hp hq he
  have hspec := hsum hp hq
  apply hspec.2
  by_contra hn
  have hlt : productObjective W α.1 p q < productObjective W α.1 binaryUniform binaryUniform :=
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hfirst hp hq) (sub_nonneg.mpr α.2.2))
      (mul_lt_mul_of_pos_left (lt_of_le_of_ne hspec.1 hn) α.2.1)
  exact hlt.ne (he.trans hatt.symm)

theorem adderNoise_unique_optimizer (α : Set.Ioc (0:ℝ) 1) :
    IsUniqueProductMaximizer adderNoiseChannel α binaryUniform binaryUniform := by
  apply adder_optimizer_of_components adderNoiseChannel α _ (fun hp hq => adderNoise_sum_bound hp hq)
  intro p q hp hq
  rw [adderNoise_info_first hp hq,adderNoise_info_first binaryUniform_isPMF binaryUniform_isPMF,
    adder_binaryUniform_entropy,adderBool_entropy hp]
  exact div_le_div_of_nonneg_right binEntropy_le_log_two (by norm_num)

theorem adderErase_unique_optimizer (δ : Set.Ico (0:ℝ) 1) (α : Set.Ioc (0:ℝ) 1) :
    IsUniqueProductMaximizer (adderEraseChannel δ) α binaryUniform binaryUniform := by
  apply adder_optimizer_of_components (adderEraseChannel δ) α _ (fun hp hq => adderErase_sum_bound δ hp hq)
  intro p q hp hq
  rw [adderErase_info_first δ hp hq,
    adderErase_info_first δ binaryUniform_isPMF binaryUniform_isPMF,
    adder_binaryUniform_entropy,adderBool_entropy hp]
  exact mul_le_mul_of_nonneg_left binEntropy_le_log_two (sub_nonneg.mpr δ.2.2.le)

theorem adderNoise_capacity (α : Set.Ioc (0:ℝ) 1) :
    weightedCapacity adderNoiseChannel α =
      (1-α.1)/2*log 2 + α.1*(log 4-3/4*log 3) := by
  rw [← (adderNoise_unique_optimizer α).attains,productObjective,
    adderNoise_info_first binaryUniform_isPMF binaryUniform_isPMF,adder_binaryUniform_entropy,
    adderNoise_info_sum binaryUniform_isPMF binaryUniform_isPMF]
  simp only [binaryUniform_apply,adderNoiseLaw_uniform_entropy]
  rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,log_pow]
  norm_num <;> ring

theorem adderErase_capacity (δ : Set.Ico (0:ℝ) 1) (α : Set.Ioc (0:ℝ) 1) :
    weightedCapacity (adderEraseChannel δ) α = (1-δ.1)*(1+α.1/2)*log 2 := by
  rw [← (adderErase_unique_optimizer δ α).attains,productObjective,
    adderErase_info_first δ binaryUniform_isPMF binaryUniform_isPMF,adder_binaryUniform_entropy,
    adderErase_info_sum δ binaryUniform_isPMF binaryUniform_isPMF]
  simp only [binaryUniform_apply,adderSumLaw_uniform_entropy]
  ring

end DMMAC

