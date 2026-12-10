import DMMACProof.MACSmoothedNeighborhood

/-! Uniform comparisons between smoothed densities with nearby input laws. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section

theorem pmfL2Distance_abs_le {T : Type*} [Fintype T] (p q : T → ℝ) (a : T) :
    |p a-q a| ≤ pmfL2Distance p q := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
  change |p a-q a|^2 ≤ (Real.sqrt (∑ x, (p x-q x)^2))^2
  rw [sq_abs,Real.sq_sqrt (sum_nonneg (fun x _ => sq_nonneg (p x-q x)))]
  exact single_le_sum (fun x _ => sq_nonneg (p x-q x)) (mem_univ a)

private theorem abs_log_sub_le_div {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log x-Real.log y| ≤ |x-y|/a := by
  have hx' := ha.trans_le hx
  have hy' := ha.trans_le hy
  have h (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
      Real.log s-Real.log t ≤ (s-t)/t := by
    rw [← Real.log_div hs.ne' ht.ne',sub_div,div_self ht.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hs ht)
  have h₁ := (h x y hx' hy').trans ((div_le_div_of_nonneg_right (le_abs_self _) hy'.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) ha hy))
  have h₂ := (h y x hy' hx').trans ((div_le_div_of_nonneg_right (le_abs_self _) hx'.le).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) ha hx))
  rw [abs_sub_comm y x] at h₂
  exact abs_le.2 ⟨by linarith only [h₂],h₁⟩

private theorem abs_unit_mul_sub {a b c d : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hb,abs_of_nonneg hc]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb')
    (mul_le_of_le_one_left (abs_nonneg _) hc')

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
variable (W : Channel X₁ X₂ Y)
  {s₁ p₁ q₁ : X₁ → ℝ} {s₂ p₂ q₂ : X₂ → ℝ}

private theorem outputLaw_l2_lipschitz (hp₂ : IsPMF p₂) (hq₁ : IsPMF q₁) (y : Y) :
    |outputLaw W p₁ p₂ y-outputLaw W q₁ q₂ y| ≤
      ((Fintype.card X₁:ℝ)*Fintype.card X₂)*(pmfL2Distance p₁ q₁ + pmfL2Distance p₂ q₂) := by
  rw [outputLaw_eq_sum,outputLaw_eq_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : X₁, ∑ _b : X₂, (pmfL2Distance p₁ q₁+pmfL2Distance p₂ q₂) := by
      apply sum_le_sum
      intro a _
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro b _
      rw [← sub_mul,abs_mul,abs_of_nonneg ((W.stochastic (a,b)).nonneg y)]
      exact (mul_le_of_le_one_right (abs_nonneg _) ((W.stochastic (a,b)).le_one y)).trans
        ((abs_unit_mul_sub (hp₂.nonneg b) (hp₂.le_one b) (hq₁.nonneg a) (hq₁.le_one a)).trans
          (add_le_add (pmfL2Distance_abs_le p₁ q₁ a) (pmfL2Distance_abs_le p₂ q₂ b)))
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      ring

private theorem outputGivenSecond_l2_lipschitz (b : X₂) (y : Y) :
    |outputGivenSecond W p₁ b y-outputGivenSecond W q₁ b y| ≤
      (Fintype.card X₁:ℝ)*pmfL2Distance p₁ q₁ := by
  unfold outputGivenSecond outDist
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : X₁, pmfL2Distance p₁ q₁ := by
      apply sum_le_sum
      intro a _
      rw [← sub_mul,abs_mul,abs_of_nonneg ((W.stochastic (a,b)).nonneg y)]
      exact (mul_le_of_le_one_right (abs_nonneg _) ((W.stochastic (a,b)).le_one y)).trans
        (pmfL2Distance_abs_le p₁ q₁ a)
    _ = _ := by simp

private theorem smoothPMF_self_value {T : Type*} (τ : ℝ) (p : T → ℝ) (a : T) :
    smoothPMF τ p p a = p a := by unfold smoothPMF; ring

/-- Smoothing a reference with itself leaves the optimizer density exactly
unchanged, also at triples where the transition probability is zero. -/
theorem smoothInfoDensity_at_optimizer (n : ℕ) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ)
    (z : (X₁ × X₂) × Y) (i : Fin 2) :
    smoothInfoDensity W n s₁ s₁ s₂ s₂ z i = infoDensity W s₁ s₂ z i := by
  fin_cases i <;> simp [smoothInfoDensity,infoDensity,smoothOutputLaw,smoothOutputGivenSecond,
    smoothPMF_self_value]

set_option maxHeartbeats 750000 in
/-- Near the optimizer, the smoothed one-letter densities are uniformly
Lipschitz in the input laws. The bound holds at every positive blocklength. -/
theorem smoothInfoDensity_near_lipschitz
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ {n : ℕ}, 0 < n →
      ∀ {p₁ q₁ : X₁ → ℝ} {p₂ q₂ : X₂ → ℝ},
        IsPMF p₁ → IsPMF p₂ → IsPMF q₁ → IsPMF q₂ →
        pmfL2Distance p₁ s₁+pmfL2Distance p₂ s₂ ≤ ρ →
        pmfL2Distance q₁ s₁+pmfL2Distance q₂ s₂ ≤ ρ →
        ∀ z i, |smoothInfoDensity W n p₁ s₁ p₂ s₂ z i-smoothInfoDensity W n q₁ s₁ q₂ s₂ z i| ≤
          K*(pmfL2Distance p₁ q₁+pmfL2Distance p₂ q₂) := by
  obtain ⟨ρ,hρ,hnear⟩ := outputRefs_ge_half_near W hs₁ hs₂ hf₁ hf₂
  obtain ⟨w,hw,_,hb⟩ := channel_pos_lower W
  obtain ⟨m₁,hm₁,_,h₁⟩ := fullSupport_pos_lower hf₁ hs₁.le_one
  obtain ⟨m₂,hm₂,_,h₂⟩ := fullSupport_pos_lower hf₂ hs₂.le_one
  let a := m₁*m₂*w/2
  have ha : 0 < a := by dsimp [a]; positivity
  let C := (Fintype.card X₁:ℝ)*((Fintype.card X₂:ℝ)+1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨ρ,C/a,hρ,div_nonneg hC ha.le,?_⟩
  intro n hn p₁ q₁ p₂ q₂ hp₁ hp₂ hq₁ hq₂ hp hq z i
  let d := pmfL2Distance p₁ q₁+pmfL2Distance p₂ q₂
  have hd₁ : 0 ≤ pmfL2Distance p₁ q₁ := Real.sqrt_nonneg _
  have hd₂ : 0 ≤ pmfL2Distance p₂ q₂ := Real.sqrt_nonneg _
  have hd : 0 ≤ d := add_nonneg hd₁ hd₂
  have hτ := smoothingWeight_nonneg n
  have hτ' := smoothingWeight_le_one hn
  by_cases hW : 0 < W.transition z.1 z.2
  · have hterm : 2*a ≤ s₁ z.1.1*s₂ z.1.2*W.transition z.1 z.2 := by
      have hm := mul_le_mul (h₁ z.1.1) (h₂ z.1.2) hm₂.le (hs₁.nonneg _)
      calc
        _ = m₁*m₂*w := by dsimp [a]; ring
        _ ≤ _ := mul_le_mul hm (hb _ _ hW) hw.le (mul_nonneg (hs₁.nonneg _) (hs₂.nonneg _))
    have hsum := hterm.trans (referenceOutput_ge_transition W hs₁ hs₂ z.1 z.2)
    have huser : 2*a ≤ outputGivenSecond W s₁ z.1.2 z.2 := by
      refine hterm.trans ((mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (hs₁.nonneg _) (hs₂.le_one _)) hW.le).trans ?_)
      exact referenceUser_ge_transition W hs₁ z.1 z.2
    obtain ⟨hpSum,hpUser⟩ := hnear hp₁ hp₂ hp
    obtain ⟨hqSum,hqUser⟩ := hnear hq₁ hq₂ hq
    have hLog {p q s : Y → ℝ}
        (hp' : a ≤ p z.2) (hq' : a ≤ q z.2) (hs' : a ≤ s z.2)
        (h : |p z.2-q z.2| ≤ C*d) :
        |Real.log (W.transition z.1 z.2/smoothPMF (smoothingWeight n) p s z.2) -
          Real.log (W.transition z.1 z.2/smoothPMF (smoothingWeight n) q s z.2)| ≤ (C/a)*d := by
      let τ := smoothingWeight n
      let x := smoothPMF τ p s z.2
      let y := smoothPMF τ q s z.2
      have hx : a ≤ x := by
        have hh := add_le_add (mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr hτ'))
          (mul_le_mul_of_nonneg_left hs' hτ)
        dsimp [x,smoothPMF]; linarith only [hh]
      have hy : a ≤ y := by
        have hh := add_le_add (mul_le_mul_of_nonneg_left hq' (sub_nonneg.mpr hτ'))
          (mul_le_mul_of_nonneg_left hs' hτ)
        dsimp [y,smoothPMF]; linarith only [hh]
      have hxy : |y-x| ≤ C*d := by
        rw [abs_sub_comm,show x-y = (1-τ)*(p z.2-q z.2) by dsimp [x,y,smoothPMF]; ring,
          abs_mul,abs_of_nonneg (sub_nonneg.mpr hτ')]
        exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hτ)).trans h
      change |Real.log (W.transition z.1 z.2/x)-Real.log (W.transition z.1 z.2/y)| ≤ _
      rw [Real.log_div hW.ne' (ha.trans_le hx).ne',Real.log_div hW.ne' (ha.trans_le hy).ne',
        show Real.log (W.transition z.1 z.2)-Real.log x -
             (Real.log (W.transition z.1 z.2)-Real.log y) = Real.log y-Real.log x by ring]
      exact (abs_log_sub_le_div ha hy hx).trans
        ((div_le_div_of_nonneg_right hxy ha.le).trans_eq (by ring))
    fin_cases i
    · have h := outputGivenSecond_l2_lipschitz (p₁ := p₁) (q₁ := q₁) W z.1.2 z.2
      have hm : (Fintype.card X₁:ℝ)*pmfL2Distance p₁ q₁ ≤ C*d := by
        apply mul_le_mul _ (le_add_of_nonneg_right hd₂) hd₁ hC
        dsimp [C]
        exact le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))
      exact hLog ((show a ≤ (1/2)*outputGivenSecond W s₁ z.1.2 z.2 by linarith only [huser]).trans (hpUser _ _))
        ((show a ≤ (1/2)*outputGivenSecond W s₁ z.1.2 z.2 by linarith only [huser]).trans (hqUser _ _))
        (by linarith only [huser,ha]) (h.trans hm)
    · have h := outputLaw_l2_lipschitz (p₁ := p₁) (q₂ := q₂) W hp₂ hq₁ z.2
      have hm : ((Fintype.card X₁:ℝ)*Fintype.card X₂)*d ≤ C*d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
          (Nat.cast_nonneg _)) hd
      exact hLog ((show a ≤ (1/2)*outputLaw W s₁ s₂ z.2 by linarith only [hsum]).trans (hpSum _))
        ((show a ≤ (1/2)*outputLaw W s₁ s₂ z.2 by linarith only [hsum]).trans (hqSum _))
        (by linarith only [hsum,ha]) (h.trans hm)
  · have hz := (le_of_not_gt hW).antisymm ((W.stochastic _).nonneg z.2)
    have h := mul_nonneg (div_nonneg hC ha.le) hd
    fin_cases i <;> simpa [smoothInfoDensity,hz] using h

end
end DMMAC

