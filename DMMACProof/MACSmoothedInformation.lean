import DMMACProof.ReferenceSmoothing
import DMMACProof.BadPositions

/-! The two smoothed one-letter MAC densities, including channels with zeros. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

def smoothOutputLaw (W : Channel X₁ X₂ Y) (n : ℕ)
    (p₁ s₁ : X₁ → ℝ) (p₂ s₂ : X₂ → ℝ) : Y → ℝ :=
  smoothPMF (smoothingWeight n) (outputLaw W p₁ p₂) (outputLaw W s₁ s₂)

def smoothOutputGivenSecond (W : Channel X₁ X₂ Y) (n : ℕ)
    (p₁ s₁ : X₁ → ℝ) (x₂ : X₂) : Y → ℝ :=
  smoothPMF (smoothingWeight n) (outputGivenSecond W p₁ x₂) (outputGivenSecond W s₁ x₂)

def smoothInfoDensity (W : Channel X₁ X₂ Y) (n : ℕ)
    (p₁ s₁ : X₁ → ℝ) (p₂ s₂ : X₂ → ℝ) (z : (X₁ × X₂) × Y) : Fin 2 → ℝ :=
  ![Real.log (W.transition z.1 z.2 / smoothOutputGivenSecond W n p₁ s₁ z.1.2 z.2),
    Real.log (W.transition z.1 z.2 / smoothOutputLaw W n p₁ s₁ p₂ s₂ z.2)]

theorem smoothOutputLaw_isPMF (W : Channel X₁ X₂ Y) {n : ℕ} (hn : 0 < n)
    {p₁ s₁ : X₁ → ℝ} {p₂ s₂ : X₂ → ℝ}
    (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂) (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) :
    IsPMF (smoothOutputLaw W n p₁ s₁ p₂ s₂) :=
  smoothPMF_isPMF (smoothingWeight_nonneg n) (smoothingWeight_le_one hn)
    (outputLaw_isPMF W hp₁ hp₂) (outputLaw_isPMF W hs₁ hs₂)

theorem smoothOutputGivenSecond_isPMF (W : Channel X₁ X₂ Y) {n : ℕ} (hn : 0 < n)
    {p₁ s₁ : X₁ → ℝ} (hp₁ : IsPMF p₁) (hs₁ : IsPMF s₁) (x₂ : X₂) :
    IsPMF (smoothOutputGivenSecond W n p₁ s₁ x₂) :=
  smoothPMF_isPMF (smoothingWeight_nonneg n) (smoothingWeight_le_one hn)
    (outputGivenSecond_isChannel W hp₁ x₂) (outputGivenSecond_isChannel W hs₁ x₂)

theorem fullSupport_pos_lower {T : Type*} [Fintype T] [Nonempty T] {p : T → ℝ}
    (hp : ∀ x, 0 < p x) (hb : ∀ x, p x ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x, c ≤ p x := by
  let c := (univ : Finset T).inf' univ_nonempty p
  have hc : ∀ x, c ≤ p x := fun x => inf'_le _ (mem_univ x)
  exact ⟨c,(lt_inf'_iff univ_nonempty).2 (fun x _ => hp x),
    (hc (Classical.choice inferInstance)).trans (hb _),hc⟩

theorem channel_pos_lower (W : Channel X₁ X₂ Y) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ ∀ x y, 0 < W.transition x y → w ≤ W.transition x y := by
  let f (z : (X₁ × X₂) × Y) := if 0 < W.transition z.1 z.2 then W.transition z.1 z.2 else 1
  obtain ⟨w,hw,hw',hf⟩ := fullSupport_pos_lower (p := f)
    (fun x => by dsimp [f]; split_ifs with h; exact h; exact zero_lt_one)
    (fun x => by dsimp [f]; split_ifs; exact (W.stochastic x.1).le_one x.2; exact le_rfl)
  exact ⟨w,hw,hw',fun x y h => by simpa [f,h] using hf (x,y)⟩

theorem referenceOutput_ge_transition (W : Channel X₁ X₂ Y)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (x : X₁ × X₂) (y : Y) :
    s₁ x.1*s₂ x.2*W.transition x y ≤ outputLaw W s₁ s₂ y := by
  unfold outputLaw outDist
  exact single_le_sum (f := fun z => prodDist s₁ s₂ z*W.transition z y)
    (fun z _ => mul_nonneg (mul_nonneg (hs₁.nonneg _) (hs₂.nonneg _)) ((W.stochastic z).nonneg y))
    (mem_univ x)

theorem referenceUser_ge_transition (W : Channel X₁ X₂ Y)
    {s₁ : X₁ → ℝ} (hs₁ : IsPMF s₁) (x : X₁ × X₂) (y : Y) :
    s₁ x.1*W.transition x y ≤ outputGivenSecond W s₁ x.2 y := by
  unfold outputGivenSecond outDist
  exact single_le_sum (f := fun a => s₁ a*W.transition (a,x.2) y)
    (fun a _ => mul_nonneg (hs₁.nonneg _) ((W.stochastic (a,x.2)).nonneg y)) (mem_univ x.1)

theorem smoothOutputLaw_ge_transition (W : Channel X₁ X₂ Y)
    {n : ℕ} (hn : 0 < n) {p₁ s₁ : X₁ → ℝ} {p₂ s₂ : X₂ → ℝ}
    (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂) (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (x : X₁ × X₂) (y : Y) :
    smoothingWeight n*(s₁ x.1*s₂ x.2*W.transition x y) ≤ smoothOutputLaw W n p₁ s₁ p₂ s₂ y :=
  (mul_le_mul_of_nonneg_left (referenceOutput_ge_transition W hs₁ hs₂ x y)
    (smoothingWeight_nonneg n)).trans (smoothPMF_ge_reference (smoothingWeight_le_one hn)
      (outputLaw_isPMF W hp₁ hp₂).nonneg y)

theorem smoothOutputGivenSecond_ge_transition (W : Channel X₁ X₂ Y)
    {n : ℕ} (hn : 0 < n) {p₁ s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ}
    (hp₁ : IsPMF p₁) (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (x : X₁ × X₂) (y : Y) :
    smoothingWeight n*(s₁ x.1*s₂ x.2*W.transition x y) ≤
      smoothOutputGivenSecond W n p₁ s₁ x.2 y := by
  have h : s₁ x.1*s₂ x.2 ≤ s₁ x.1 := mul_le_of_le_one_right (hs₁.nonneg _) (hs₂.le_one _)
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right h ((W.stochastic x).nonneg y)).trans
      (referenceUser_ge_transition W hs₁ x y)) (smoothingWeight_nonneg n)).trans
    (smoothPMF_ge_reference (smoothingWeight_le_one hn)
      (outputGivenSecond_isChannel W hp₁ _).nonneg y)

private theorem log_ratio_bound {n : ℕ} (hn : 0 < n) {a b w m₁ m₂ : ℝ}
    (hw : 0 < w) (hw' : w ≤ 1) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hm₁' : m₁ ≤ 1) (hm₂' : m₂ ≤ 1)
    (ha : w ≤ a) (hb : b ≤ 1) (hlo : smoothingWeight n*(m₁*m₂*a) ≤ b) :
    |Real.log (a/b)| ≤ 2*Real.log n+Real.log (1/(w*m₁*m₂)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha' := hw.trans_le ha
  have hb' := (mul_pos (smoothingWeight_pos hn) (mul_pos (mul_pos hm₁ hm₂) ha')).trans_le hlo
  have hr : 0 < a/b := div_pos ha' hb'
  have hl : w ≤ a/b := (le_div_iff₀ hb').2 ((mul_le_of_le_one_right hw.le hb).trans ha)
  have hu : a/b ≤ (n:ℝ)^2/(m₁*m₂) := by
    apply (div_le_div_iff₀ hb' (mul_pos hm₁ hm₂)).2
    unfold smoothingWeight at hlo
    have h := (div_le_iff₀ (sq_pos_of_pos hn')).1 (by
      convert hlo using 1 <;> ring : (m₁*m₂*a)/(n:ℝ)^2 ≤ b)
    nlinarith only [h]
  have hlog₀ := Real.log_le_log hw hl
  have hlog₁ := Real.log_le_log hr hu
  rw [Real.log_div (sq_pos_of_pos hn').ne' (mul_pos hm₁ hm₂).ne',
    Real.log_pow,Real.log_mul hm₁.ne' hm₂.ne'] at hlog₁
  have hLn : 0 ≤ Real.log (n:ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn)
  have hLw := Real.log_nonpos hw.le hw'
  have hL₁ := Real.log_nonpos hm₁.le hm₁'
  have hL₂ := Real.log_nonpos hm₂.le hm₂'
  rw [one_div, Real.log_inv,Real.log_mul (mul_pos hw hm₁).ne' hm₂.ne',Real.log_mul hw.ne' hm₁.ne']
  exact abs_le.2 ⟨by linarith,by linarith⟩

/-- Uniform log bound on every symbol triple. The null rows have density zero. -/
theorem smoothInfoDensity_abs_le (W : Channel X₁ X₂ Y) {n : ℕ} (hn : 0 < n)
    {p₁ s₁ : X₁ → ℝ} {p₂ s₂ : X₂ → ℝ}
    (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂) (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    {w m₁ m₂ : ℝ} (hw : 0 < w) (hw' : w ≤ 1)
    (hwBound : ∀ x y, 0 < W.transition x y → w ≤ W.transition x y)
    (hm₁ : 0 < m₁) (hm₁' : m₁ ≤ 1) (h₁ : ∀ x, m₁ ≤ s₁ x)
    (hm₂ : 0 < m₂) (hm₂' : m₂ ≤ 1) (h₂ : ∀ x, m₂ ≤ s₂ x)
    (z : (X₁ × X₂) × Y) (j : Fin 2) :
    |smoothInfoDensity W n p₁ s₁ p₂ s₂ z j| ≤ 2*Real.log n+Real.log (1/(w*m₁*m₂)) := by
  by_cases hW : 0 < W.transition z.1 z.2
  · have hmult : m₁*m₂ ≤ s₁ z.1.1*s₂ z.1.2 :=
      mul_le_mul (h₁ _) (h₂ _) hm₂.le (hs₁.nonneg _)
    have hlo := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmult hW.le) (smoothingWeight_nonneg n)
    fin_cases j
    · change |Real.log (_/smoothOutputGivenSecond W n p₁ s₁ z.1.2 z.2)| ≤ _
      exact log_ratio_bound hn hw hw' hm₁ hm₂ hm₁' hm₂' (hwBound _ _ hW)
        ((smoothOutputGivenSecond_isPMF W hn hp₁ hs₁ _).le_one _)
        (hlo.trans (smoothOutputGivenSecond_ge_transition W hn hp₁ hs₁ hs₂ _ _))
    · change |Real.log (_/smoothOutputLaw W n p₁ s₁ p₂ s₂ z.2)| ≤ _
      exact log_ratio_bound hn hw hw' hm₁ hm₂ hm₁' hm₂' (hwBound _ _ hW)
        ((smoothOutputLaw_isPMF W hn hp₁ hp₂ hs₁ hs₂).le_one _)
        (hlo.trans (smoothOutputLaw_ge_transition W hn hp₁ hp₂ hs₁ hs₂ _ _))
  · have hz : W.transition z.1 z.2 = 0 := le_antisymm (le_of_not_gt hW) ((W.stochastic _).nonneg _)
    have hlog : 0 ≤ Real.log (1/(w*m₁*m₂)) := Real.log_nonneg ((one_le_div (by positivity)).2 (by
      exact (mul_le_of_le_one_right (mul_nonneg hw.le hm₁.le) hm₂').trans
        ((mul_le_of_le_one_right hw.le hm₁').trans hw')))
    have hlen : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hbound : 0 ≤ 2*Real.log n + Real.log (1/(w*m₁*m₂)) := by linarith
    fin_cases j <;> simpa [smoothInfoDensity,hz] using hbound

end
end DMMAC

