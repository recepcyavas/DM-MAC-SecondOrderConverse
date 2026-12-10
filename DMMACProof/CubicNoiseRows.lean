import DMMACProof.CubicOutputPartition

/-! Apply the three-block bound to the anchor and two side-row linear forms. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {I J K Y : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype Y]

/-- Apply one side-row matrix to the centered one-letter readouts. -/
def cubicSideRows {J' : Type*} [Fintype J'] (k : I → J' → ℝ)
    (f : J' → Y → ℝ) (s : J' → ℝ) (i : I) (y : J' → Y) : ℝ :=
  ∑ j, k i j * (f j (y j)-s j)

/-- Appendix D's fixed-message variance bound, with the exact variance
constants for each centered one-letter readout and each side matrix. -/
theorem cubic_output_noise_rows
    (p₀ : I → Y → ℝ) (p₁ : J → Y → ℝ) (p₂ : K → Y → ℝ)
    (h₀ : ∀ t, IsPMF (p₀ t)) (h₁ : ∀ t, IsPMF (p₁ t)) (h₂ : ∀ t, IsPMF (p₂ t))
    (f₀ : I → Y → ℝ) (f₁ : J → Y → ℝ) (f₂ : K → Y → ℝ)
    (s₀ : I → ℝ) (s₁ : J → ℝ) (s₂ : K → ℝ)
    (k₁ : I → J → ℝ) (k₂ : I → K → ℝ) {c b : ℝ} (hc : 0 ≤ c)
    (hf₀ : ∀ i y, |f₀ i y| ≤ c) (hf₁ : ∀ i y, |f₁ i y| ≤ c) (hf₂ : ∀ i y, |f₂ i y| ≤ c)
    (hs₀ : ∀ i, |s₀ i| ≤ c)
    (hk₁ : ∀ w : I → ℝ, ∑ j, (∑ i, w i*k₁ i j)^2 ≤ b^2*∑ i, (w i)^2)
    (hk₂ : ∀ w : I → ℝ, ∑ j, (∑ i, w i*k₂ i j)^2 ≤ b^2*∑ i, (w i)^2) :
    let R := fun (i : I) (y : I → Y) => f₀ i (y i)-s₀ i
    let U := cubicSideRows k₁ f₁ s₁
    let V := cubicSideRows k₂ f₂ s₂
    variance (prodDist (prodPMF p₀) (prodDist (prodPMF p₁) (prodPMF p₂))) (cubicReadout R U V) ≤
      c^2 * (∑ i, expect (prodPMF p₁) (fun y => (U i y)^2) *
        expect (prodPMF p₂) (fun y => (V i y)^2)) +
      (c^2*b^2)*(2*c)^2 * (∑ i, expect (prodPMF p₂) (fun y => (V i y)^2)) +
      (c^2*b^2)*(2*c)^2 * (∑ i, expect (prodPMF p₁) (fun y => (U i y)^2)) := by
  intro R U V
  refine cubicReadout_noise_variance (prodPMF_isPMF h₀) (prodPMF_isPMF h₁) (prodPMF_isPMF h₂)
    R U V (mul_nonneg (by norm_num) hc) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ ?_ ?_ ?_
  · intro w
    exact product_anchored_readout_variance p₀ f₀ s₀ w h₀ hc hf₀
  · intro w
    exact product_side_readout_variance p₁ f₁ s₁ k₁ w h₁ hc hf₁ hk₁
  · intro w
    exact product_side_readout_variance p₂ f₂ s₂ k₂ w h₂ hc hf₂ hk₂
  · intro i y
    change |f₀ i (y i)-s₀ i| ≤ 2*c
    obtain ⟨ha,hb⟩ := abs_le.1 (hf₀ i (y i))
    obtain ⟨hd,he⟩ := abs_le.1 (hs₀ i)
    exact abs_le.2 ⟨by linarith only [ha,he],by linarith only [hb,hd]⟩

end
end DMMAC
