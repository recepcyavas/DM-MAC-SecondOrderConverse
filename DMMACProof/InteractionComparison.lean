import DMMACProof.ConditionalCharacteristic

/-! Averaging the interaction characteristic-function comparison across cells. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

def gaussianCF (v : ℝ) : ℂ := Complex.exp (-((v/2:ℝ):ℂ))

theorem gaussianCF_nonexpansive {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ‖gaussianCF v-gaussianCF w‖ ≤ |v-w|/2 := by
  have h (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) (hab : b ≤ a) :
      Real.exp a - Real.exp b ≤ a-b := by
    have h1 := Real.add_one_le_exp (b-a)
    have h2 : Real.exp a ≤ 1 := Real.exp_le_one_iff.2 ha
    have hid : Real.exp a*Real.exp (b-a) = Real.exp b := by rw [← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
    rw [hid] at h3
    have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hab)
    nlinarith only [h3,h4]
  have he : ‖gaussianCF v-gaussianCF w‖ =
      |Real.exp (-(v/2))-Real.exp (-(w/2))| := by
    unfold gaussianCF
    rw [← Complex.ofReal_neg,← Complex.ofReal_neg,← Complex.ofReal_exp,← Complex.ofReal_exp,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [he]
  by_cases hvw : v ≤ w
  · have hneg : -(w/2) ≤ -(v/2) := by linarith
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hneg)),abs_of_nonpos (sub_nonpos.mpr hvw)]
    have hh := h _ _ (by linarith) (by linarith) hneg
    linarith only [hh]
  · have hle : w ≤ v := (lt_of_not_ge hvw).le
    have hneg : -(v/2) ≤ -(w/2) := by linarith
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hneg)),
      abs_of_nonneg (sub_nonneg.mpr hle)]
    have hh := h _ _ (by linarith) (by linarith) hneg
    linarith only [hh]

theorem gaussianCF_norm_le {v : ℝ} (hv : 0 ≤ v) : ‖gaussianCF v‖ ≤ 1 := by
  unfold gaussianCF
  rw [Complex.norm_exp]
  exact Real.exp_le_one_iff.2 (by simp; positivity)

/-- The averaging step in (inter_bound), with the exceptional cells controlled
by the absolute error in their interaction variance. -/
theorem interaction_comparison {L : Type*} [Fintype L]
    {p : L → ℝ} (hp : IsPMF p) (φ : L → ℂ) (hφ : ∀ l, ‖φ l‖ ≤ 1)
    (v : L → ℝ) (hv : ∀ l, 0 ≤ v l) (v₀ δ : ℝ) (h₀ : 0 ≤ v₀) (hδ : 0 ≤ δ)
    (hgood : ∀ l, v l ≤ v₀+1 → ‖φ l-gaussianCF (v l)‖ ≤ δ) :
    expect p (fun l => ‖φ l-gaussianCF v₀‖) ≤
      δ+(5/2:ℝ)*expect p (fun l => |v l-v₀|) := by
  have h (l : L) : ‖φ l-gaussianCF v₀‖ ≤ δ+(5/2:ℝ)*|v l-v₀| := by
    by_cases h : v l ≤ v₀+1
    · rw [show φ l-gaussianCF v₀ = (φ l-gaussianCF (v l))+(gaussianCF (v l)-gaussianCF v₀) by ring]
      have he := (norm_add_le _ _).trans (add_le_add (hgood l h) (gaussianCF_nonexpansive (hv l) h₀))
      linarith only [he,abs_nonneg (v l-v₀)]
    · have h' : 1 ≤ |v l-v₀| := by
        have hne := le_of_not_ge h
        exact (show 1 ≤ v l-v₀ by linarith).trans (le_abs_self _)
      have hb : ‖φ l-gaussianCF v₀‖ ≤ 2 := (norm_sub_le _ _).trans (by
        linarith only [hφ l,gaussianCF_norm_le h₀])
      linarith only [h',hb,hδ]
  refine (expect_mono hp.nonneg h).trans_eq ?_
  rw [expect_add,expect_const hp,expect_const_mul]

end
end DMMAC
