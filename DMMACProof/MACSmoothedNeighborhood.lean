import DMMACProof.MACSmoothedInformation

/-! Quantitative comparison at positions near the optimal input distributions. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

private theorem abs_pmf_difference_le_l2 {T : Type*} [Fintype T] (p q : T → ℝ) (t : T) :
    |p t-q t| ≤ pmfL2Distance p q := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  change |p t-q t|^2 ≤ (Real.sqrt (∑ a, (p a-q a)^2))^2
  rw [sq_abs,Real.sq_sqrt (sum_nonneg (fun a _ => sq_nonneg (p a-q a)))]
  exact single_le_sum (fun a _ => sq_nonneg (p a-q a)) (mem_univ t)

/-- The same radius works for the unconditional and user-1 output references. -/
theorem outputRefs_ge_half_near (W : Channel X₁ X₂ Y)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ},
      IsPMF p₁ → IsPMF p₂ →
      pmfL2Distance p₁ s₁+pmfL2Distance p₂ s₂ ≤ ρ →
      (∀ y, (1/2)*outputLaw W s₁ s₂ y ≤ outputLaw W p₁ p₂ y) ∧
      (∀ b y, (1/2)*outputGivenSecond W s₁ b y ≤ outputGivenSecond W p₁ b y) := by
  obtain ⟨m₁,hm₁,_,hmin₁⟩ := fullSupport_pos_lower hf₁ hs₁.le_one
  obtain ⟨m₂,hm₂,_,hmin₂⟩ := fullSupport_pos_lower hf₂ hs₂.le_one
  refine ⟨min m₁ m₂/4,div_pos (lt_min hm₁ hm₂) (by norm_num),?_⟩
  intro p₁ p₂ hp₁ hp₂ hd
  have h₁ (a : X₁) : (3/4)*s₁ a ≤ p₁ a := by
    have hdist := (le_add_of_nonneg_right (Real.sqrt_nonneg _) :
      pmfL2Distance p₁ s₁ ≤ pmfL2Distance p₁ s₁+pmfL2Distance p₂ s₂).trans hd
    have h := (abs_le.mp ((abs_pmf_difference_le_l2 p₁ s₁ a).trans hdist)).1
    have hm := min_le_left m₁ m₂
    linarith only [h,hm,hmin₁ a]
  have h₂ (b : X₂) : (3/4)*s₂ b ≤ p₂ b := by
    have hdist := (le_add_of_nonneg_left (Real.sqrt_nonneg _) :
      pmfL2Distance p₂ s₂ ≤ pmfL2Distance p₁ s₁+pmfL2Distance p₂ s₂).trans hd
    have h := (abs_le.mp ((abs_pmf_difference_le_l2 p₂ s₂ b).trans hdist)).1
    have hm := min_le_right m₁ m₂
    linarith only [h,hm,hmin₂ b]
  constructor
  · intro y
    rw [outputLaw_eq_sum,outputLaw_eq_sum,mul_sum]
    apply sum_le_sum
    intro a _
    rw [mul_sum]
    apply sum_le_sum
    intro b _
    have h := mul_le_mul (h₁ a) (h₂ b) (mul_nonneg (by norm_num) (hs₂.nonneg b)) (hp₁.nonneg a)
    have hm : (1/2)*(s₁ a*s₂ b) ≤ p₁ a*p₂ b := by
      nlinarith only [h,mul_nonneg (hs₁.nonneg a) (hs₂.nonneg b)]
    exact (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hm ((W.stochastic (a,b)).nonneg y))
  · intro b y
    unfold outputGivenSecond outDist
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [h₁ a,hs₁.nonneg a]) ((W.stochastic (a,b)).nonneg y)

/-- Away from the exceptional positions, smoothing changes each one-letter
density by at most a fixed constant times the mixture weight. -/
theorem smoothInfoDensity_near_diff (W : Channel X₁ X₂ Y)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ {n : ℕ}, 2 ≤ n →
      ∀ {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}, IsPMF p₁ → IsPMF p₂ →
      pmfL2Distance p₁ s₁+pmfL2Distance p₂ s₂ ≤ ρ →
      ∀ z j, |smoothInfoDensity W n p₁ s₁ p₂ s₂ z j-infoDensity W p₁ p₂ z j| ≤
        K*smoothingWeight n := by
  obtain ⟨ρ,hρ,hnear⟩ := outputRefs_ge_half_near W hs₁ hs₂ hf₁ hf₂
  obtain ⟨w,hw,_,hwBound⟩ := channel_pos_lower W
  obtain ⟨m₁,hm₁,_,h₁⟩ := fullSupport_pos_lower hf₁ hs₁.le_one
  obtain ⟨m₂,hm₂,_,h₂⟩ := fullSupport_pos_lower hf₂ hs₂.le_one
  let a := m₁*m₂*w/2
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨ρ,2/a,hρ,by positivity,?_⟩
  intro n hn p₁ p₂ hp₁ hp₂ hd z j
  have hτ := smoothingWeight_nonneg n
  have hτ' := smoothingWeight_le_half hn
  by_cases hW : 0 < W.transition z.1 z.2
  · have hbase : 2*a ≤ s₁ z.1.1*s₂ z.1.2*W.transition z.1 z.2 := by
      have hm : m₁*m₂ ≤ s₁ z.1.1*s₂ z.1.2 := mul_le_mul (h₁ _) (h₂ _) hm₂.le (hs₁.nonneg _)
      calc
        _ = m₁*m₂*w := by dsimp [a]; ring
        _ ≤ _ := mul_le_mul hm (hwBound _ _ hW) hw.le (mul_nonneg (hs₁.nonneg _) (hs₂.nonneg _))
    have hsum := hbase.trans (referenceOutput_ge_transition W hs₁ hs₂ z.1 z.2)
    have huser : 2*a ≤ outputGivenSecond W s₁ z.1.2 z.2 := by
      refine hbase.trans ((mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (hs₁.nonneg _) (hs₂.le_one _)) hW.le).trans ?_)
      exact referenceUser_ge_transition W hs₁ z.1 z.2
    obtain ⟨hnearSum,hnear₁⟩ := hnear hp₁ hp₂ hd
    have hLog {p s : Y → ℝ} (hp : IsPMF p) (hs : IsPMF s) (h : a ≤ p z.2) :
        |Real.log (W.transition z.1 z.2/smoothPMF (smoothingWeight n) p s z.2) -
          Real.log (W.transition z.1 z.2/p z.2)| ≤ (2/a)*smoothingWeight n := by
      have hp' := ha.trans_le h
      have hsm := smoothPMF_pos_of_original hτ (hτ'.trans_lt (by norm_num)) hs.nonneg hp'
      rw [Real.log_div hW.ne' hsm.ne',Real.log_div hW.ne' hp'.ne',
        show Real.log (W.transition z.1 z.2) - Real.log (smoothPMF (smoothingWeight n) p s z.2) -
             (Real.log (W.transition z.1 z.2) - Real.log (p z.2)) =
             -(Real.log (smoothPMF (smoothingWeight n) p s z.2)-Real.log (p z.2)) by ring,
        abs_neg]
      exact log_smoothPMF_sub_abs_le hτ hτ' ha hp hs h
    fin_cases j
    · exact hLog (outputGivenSecond_isChannel W hp₁ _) (outputGivenSecond_isChannel W hs₁ _)
        ((show a ≤ (1/2)*outputGivenSecond W s₁ z.1.2 z.2 by linarith only [huser]).trans (hnear₁ _ _))
    · exact hLog (outputLaw_isPMF W hp₁ hp₂) (outputLaw_isPMF W hs₁ hs₂)
        ((show a ≤ (1/2)*outputLaw W s₁ s₂ z.2 by linarith only [hsum]).trans (hnearSum _))
  · have hz := (le_of_not_gt hW).antisymm ((W.stochastic _).nonneg z.2)
    have hb := mul_nonneg (show 0 ≤ 2/a by positivity) hτ
    fin_cases j <;> simpa [smoothInfoDensity,infoDensity,hz] using hb

end
end DMMAC

