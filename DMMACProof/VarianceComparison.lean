import DMMACProof.Achievability
import DMMACProof.MaximalErrorComparison

/-! The part of the sum-coordinate dispersion due to output noise. -/
namespace DMMAC

open InfoTheory Finset
open scoped BigOperators

variable {Y X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

omit [Nonempty Y] in
/-- Changing the center adds the squared difference of the center and the mean. -/
private theorem shift_of_row_mean {p : Y → ℝ} (hp : IsPMF p) (f : Y → ℝ) (c : ℝ) :
    ∑ y, p y * (f y - c)^2 =
      (∑ y, p y * (f y - ∑ z, p z * f z)^2) + (∑ y, p y * f y - c)^2 := by
  have expand (t : ℝ) : ∑ y, p y * (f y - t)^2 =
      (∑ y, p y * (f y)^2) - (2*t) * (∑ y, p y * f y) + t^2 := by
    calc
      _ = ∑ y, (p y * (f y)^2 - (2*t) * (p y * f y) + t^2 * p y) := by
        apply sum_congr rfl
        intro _ _
        ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hp.sum_eq_one, mul_one]
  rw [expand c, expand (∑ z, p z * f z)]
  ring

/-- The paper's sum-coordinate dispersion is the conditional noise variance
plus the squared conditional mean of the constant-composition residual. -/
theorem sum_dispersion_decomposition (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    dispersion W p₁ p₂ 1 1 = noiseSumVariance W p₁ p₂ +
      ∑ a, ∑ b, p₁ a * p₂ b *
        (∑ y, W.transition (a,b) y * ccResidual W p₁ p₂ (infoDensity W p₁ p₂) ((a,b),y) 1)^2 := by
  classical
  let f := infoDensity W p₁ p₂
  let r := ccResidual W p₁ p₂ f
  let center (a : X₁) (b : X₂) := meanGivenFirst W p₂ (fun z => f z 1) a +
    meanGivenSecond W p₁ (fun z => f z 1) b - expect (macJoint p₁ p₂ W.transition) (fun z => f z 1)
  have hr (a : X₁) (b : X₂) (y : Y) :
      r ((a,b),y) 1 = f ((a,b),y) 1 - center a b := by
    simp only [r, ccResidual, center]
    ring
  have hmean (a : X₁) (b : X₂) :
      (∑ y, W.transition (a,b) y * r ((a,b),y) 1) =
      (∑ y, W.transition (a,b) y * f ((a,b),y) 1) - center a b := by
    simp only [hr, mul_sub, sum_sub_distrib, ← sum_mul, (W.stochastic (a,b)).sum_eq_one, one_mul]
  have hv : dispersion W p₁ p₂ 1 1 =
      ∑ a, ∑ b, p₁ a * p₂ b * ∑ y, W.transition (a,b) y * (r ((a,b),y) 1)^2 := by
    rw [dispersion, ccDispersion_eq_residual W h₁ h₂]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Fintype.sum_prod_type, InfoTheory.macJoint, InfoTheory.jointOf, InfoTheory.prodDist,
      mul_sum]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro y _
    change (p₁ a * p₂ b * W.transition (a,b) y) * (r ((a,b),y) 1 * r ((a,b),y) 1) = _
    ring
  change _ = noiseSumVariance W p₁ p₂ + ∑ a, ∑ b, p₁ a * p₂ b *
    (∑ y, W.transition (a,b) y * r ((a,b),y) 1)^2
  rw [hv, noiseSumVariance, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [← mul_add, hmean]
  simp_rw [hr]
  exact congrArg ((p₁ a * p₂ b) * ·)
    (shift_of_row_mean (W.stochastic (a,b)) (fun y => f ((a,b),y) 1) (center a b))

theorem noiseSumVariance_le_dispersion (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) : noiseSumVariance W p₁ p₂ ≤ dispersion W p₁ p₂ 1 1 := by
  rw [sum_dispersion_decomposition W h₁ h₂]
  apply le_add_of_nonneg_right
  exact sum_nonneg (fun a _ => sum_nonneg (fun b _ =>
    mul_nonneg (mul_nonneg (h₁.nonneg a) (h₂.nonneg b)) (sq_nonneg _)))

/-- At the sum rate, this compares the signed coefficients built from the two
actual variances. It does not identify average and maximal error criteria. -/
theorem noise_sumDispersion_coefficients (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) (ε : Set.Ioo (0:ℝ) 1) :
    (ε.1 ≤ 1/2 → -Real.sqrt (dispersion W p₁ p₂ 1 1) * normalTailInv ε ≤
      -Real.sqrt (noiseSumVariance W p₁ p₂) * normalTailInv ε) ∧
    (1/2 ≤ ε.1 → -Real.sqrt (noiseSumVariance W p₁ p₂) * normalTailInv ε ≤
      -Real.sqrt (dispersion W p₁ p₂ 1 1) * normalTailInv ε) :=
  wk_variance_order ε (noiseSumVariance_le_dispersion W h₁ h₂)

end DMMAC
