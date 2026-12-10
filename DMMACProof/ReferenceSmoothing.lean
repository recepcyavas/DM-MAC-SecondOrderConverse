import DMMACProof.RetainedLetters
import InfoTheoryLib.RelativeEntropy.InformationInequality

/-! Smoothing finite reference laws while keeping their original support visible. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section

def smoothingWeight (n : ℕ) : ℝ := 1 / (n:ℝ)^2

theorem smoothingWeight_nonneg (n : ℕ) : 0 ≤ smoothingWeight n := by
  unfold smoothingWeight
  positivity

theorem smoothingWeight_pos {n : ℕ} (hn : 0 < n) : 0 < smoothingWeight n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold smoothingWeight
  positivity

theorem smoothingWeight_le_one {n : ℕ} (hn : 0 < n) : smoothingWeight n ≤ 1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold smoothingWeight
  apply (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hn'))).2
  nlinarith

theorem smoothingWeight_le_half {n : ℕ} (hn : 2 ≤ n) : smoothingWeight n ≤ 1/2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold smoothingWeight
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith : (0:ℝ) < n))).2
  nlinarith

theorem mul_smoothingWeight {n : ℕ} (hn : 0 < n) :
    (n:ℝ)*smoothingWeight n = 1/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold smoothingWeight
  field_simp <;> ring

theorem neg_log_one_sub_le {τ : ℝ} (h₀ : 0 ≤ τ) (h₁ : τ ≤ 1/2) :
    -Real.log (1-τ) ≤ 2*τ := by
  have h : 0 < 1-τ := by linarith
  have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr h)
  rw [one_div,Real.log_inv] at hlog
  have he : (1-τ)⁻¹ - 1 = τ/(1-τ) := by field_simp <;> ring
  rw [he] at hlog
  exact hlog.trans ((div_le_iff₀ h).2 (by nlinarith [mul_nonneg h₀ (show 0 ≤ 1-2*τ by linarith)]))

variable {T : Type*}

def smoothPMF (τ : ℝ) (p s : T → ℝ) (x : T) : ℝ := (1-τ)*p x+τ*s x

theorem smoothPMF_isPMF [Fintype T] {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    {p s : T → ℝ} (hp : IsPMF p) (hs : IsPMF s) : IsPMF (smoothPMF τ p s) := by
  constructor
  · intro x
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hτ') (hp.nonneg x))
      (mul_nonneg hτ (hs.nonneg x))
  · simp only [smoothPMF,sum_add_distrib,← mul_sum,hp.sum_eq_one,hs.sum_eq_one,mul_one]
    ring

theorem smoothPMF_ge_original {τ : ℝ} (hτ : 0 ≤ τ) {p s : T → ℝ}
    (hs : ∀ x, 0 ≤ s x) (x : T) :
    (1-τ)*p x ≤ smoothPMF τ p s x :=
  le_add_of_nonneg_right (mul_nonneg hτ (hs x))

theorem smoothPMF_ge_reference {τ : ℝ} (hτ : τ ≤ 1) {p s : T → ℝ}
    (hp : ∀ x, 0 ≤ p x) (x : T) :
    τ*s x ≤ smoothPMF τ p s x :=
  le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hτ) (hp x))

theorem smoothPMF_pos_of_original {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ < 1)
    {p s : T → ℝ} (hs : ∀ x, 0 ≤ s x) {x : T} (hx : 0 < p x) :
    0 < smoothPMF τ p s x :=
  (mul_pos (sub_pos.mpr hτ') hx).trans_le (smoothPMF_ge_original hτ hs x)

theorem smoothPMF_relativeEntropy_bias [Fintype T] {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ < 1)
    {p s : T → ℝ} (hp : IsPMF p) (hs : IsPMF s) :
    0 ≤ relEntropyReal p (smoothPMF τ p s) ∧
      relEntropyReal p (smoothPMF τ p s) ≤ -Real.log (1-τ) := by
  have habs : AbsCont p (smoothPMF τ p s) := by
    intro x hx
    by_contra hn
    have h := smoothPMF_pos_of_original hτ hτ' hs.nonneg (lt_of_le_of_ne (hp.nonneg x) (Ne.symm hn))
    exact h.ne' hx
  refine ⟨relEntropyReal_nonneg hp (smoothPMF_isPMF hτ hτ'.le hp hs) habs, ?_⟩
  rw [relEntropyReal_eq_expect, ← expect_const hp (-Real.log (1-τ))]
  unfold expect
  apply sum_le_sum
  intro x _
  by_cases hx : p x = 0
  · simp [hx]
  · have hp' : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hx)
    have hq := smoothPMF_pos_of_original hτ hτ' hs.nonneg hp'
    have hden := smoothPMF_ge_original (p := p) hτ hs.nonneg x
    have hm : p x / smoothPMF τ p s x ≤ (1-τ)⁻¹ := by
      rw [← one_div]
      apply (div_le_div_iff₀ hq (sub_pos.mpr hτ')).2
      simpa [mul_comm] using hden
    have hl := Real.log_le_log (div_pos hp' hq) hm
    rw [Real.log_inv] at hl
    exact mul_le_mul_of_nonneg_right hl hp'.le

/-- The smoothed log ratio exceeds the original one by no more than the
reciprocal lower bound from the original law. -/
theorem log_smoothPMF_div_le {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ < 1)
    {p s : T → ℝ} (hs : ∀ x, 0 ≤ s x) {x : T} (hx : 0 < p x) :
    Real.log (smoothPMF τ p s x / p x) ≤ τ*s x/p x := by
  have hpos := smoothPMF_pos_of_original hτ hτ' hs hx
  calc
    _ ≤ smoothPMF τ p s x / p x - 1 := Real.log_le_sub_one_of_pos (div_pos hpos hx)
    _ = τ*s x/p x - τ := by unfold smoothPMF; field_simp <;> ring
    _ ≤ _ := sub_le_self _ hτ

/-- On a region where the original reference is bounded below, the log
reference changes by at most a constant times the mixture weight. -/
theorem log_smoothPMF_sub_abs_le [Fintype T] {τ a : ℝ}
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1/2) (ha : 0 < a)
    {p s : T → ℝ} (hp : IsPMF p) (hs : IsPMF s) {x : T} (hx : a ≤ p x) :
    |Real.log (smoothPMF τ p s x)-Real.log (p x)| ≤ (2/a)*τ := by
  let q := smoothPMF τ p s x
  have hp' : 0 < p x := ha.trans_le hx
  have hq' : 0 < q := smoothPMF_pos_of_original hτ (by linarith) hs.nonneg hp'
  have hq : a/2 ≤ q := by
    calc
      a/2 = (1/2)*a := by ring
      _ ≤ (1-τ)*p x := mul_le_mul (by linarith) hx ha.le (by linarith)
      _ ≤ q := smoothPMF_ge_original hτ hs.nonneg x
  have ha' : a/2 ≤ p x := (by linarith : a/2 ≤ a).trans hx
  have hdelta : q-p x = τ*(s x-p x) := by unfold q smoothPMF; ring
  have hbound₁ : q-p x ≤ τ := by
    rw [hdelta]
    exact (mul_le_mul_of_nonneg_left (by linarith [hs.le_one x,hp.nonneg x] : s x-p x ≤ 1)
      hτ).trans_eq (mul_one _)
  have hbound₂ : p x-q ≤ τ := by
    rw [← neg_sub, hdelta, ← mul_neg]
    exact (mul_le_mul_of_nonneg_left (by linarith [hp.le_one x,hs.nonneg x] : -(s x-p x) ≤ 1)
      hτ).trans_eq (mul_one _)
  have hLog (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      Real.log a-Real.log b ≤ (a-b)/b := by
    rw [← Real.log_div ha.ne' hb.ne', sub_div, div_self hb.ne']
    exact Real.log_le_sub_one_of_pos (div_pos ha hb)
  have h₁' := (hLog q (p x) hq' hp').trans
    ((div_le_div_of_nonneg_right hbound₁ hp'.le).trans
      (div_le_div_of_nonneg_left hτ (by positivity) ha'))
  have h₂' := (hLog (p x) q hp' hq').trans
    ((div_le_div_of_nonneg_right hbound₂ hq'.le).trans
      (div_le_div_of_nonneg_left hτ (by positivity) hq))
  have he : τ/(a/2) = (2/a)*τ := by ring
  rw [he] at h₁' h₂'
  exact abs_le.2 ⟨by linarith only [h₂'],h₁'⟩

end
end DMMAC

