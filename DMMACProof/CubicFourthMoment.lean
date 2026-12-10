import DMMACProof.FiniteSubgaussianVariance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! The finite fourth-moment estimate used for the side rows. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
noncomputable section

private theorem pow_four_le_cosh (x : ℝ) : x^4 ≤ 24*(Real.cosh x-1) := by
  have h := (Real.hasSum_cosh x).summable.sum_le_tsum (range 3)
    (fun j _ => div_nonneg
      (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
      (Nat.cast_nonneg _))
  rw [← Real.cosh_eq_tsum] at h
  norm_num [sum_range_succ,Nat.factorial] at h
  nlinarith only [h,sq_nonneg x]

/-- A sub-Gaussian MGF upper bound with exponent (b t^2) yields a fourth
moment at most (48b^2). The even terms of `cosh` suffice. -/
theorem finite_fourthMoment_le_of_mgf {A : Type*} [Fintype A] {p : A → ℝ}
    (hp : IsPMF p) (f : A → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hmgf : ∀ t : ℝ, expect p (fun x => Real.exp (t*f x)) ≤ Real.exp (b*t^2)) :
    expect p (fun x => (f x)^4) ≤ 48*b^2 := by
  have hbnd (t : ℝ) :
      t^4 * expect p (fun x => (f x)^4) ≤ 24*(Real.exp (b*t^2)-1) := by
    have hc : expect p (fun x => Real.cosh (t*f x)) ≤ Real.exp (b*t^2) := by
      have he : (fun x => Real.cosh (t*f x)) = fun x =>
          (1/2:ℝ)*(Real.exp (t*f x) + Real.exp ((-t)*f x)) := by
        funext x
        rw [Real.cosh_eq,neg_mul]
        ring
      rw [he,expect_const_mul,expect_add]
      have hneg := hmgf (-t)
      simp only [neg_sq] at hneg
      linarith only [hmgf t,hneg]
    have h := expect_mono hp.nonneg (fun x => pow_four_le_cosh (t*f x))
    simp_rw [mul_pow,expect_const_mul,expect_sub,expect_const hp] at h
    linarith only [h,hc]
  rcases hb.eq_or_lt with hz | hb'
  · have h0 := hbnd 1
    simpa [← hz] using h0
  · let t := (Real.sqrt b)⁻¹
    have hs := Real.sqrt_pos.2 hb'
    have ht : b*t^2 = 1 := by
      dsimp [t]
      rw [inv_pow,Real.sq_sqrt hb]
      exact mul_inv_cancel₀ hb'.ne'
    have ht4 : t^4 = (b^2)⁻¹ := by
      dsimp [t]
      rw [inv_pow,show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hb]
    have h := hbnd t
    rw [ht,ht4, ← div_eq_inv_mul] at h
    have hh := (div_le_iff₀ (sq_pos_of_pos hb')).1 h
    calc
      _ ≤ 24*(Real.exp 1-1)*b^2 := hh
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_three]) (sq_nonneg b)

end
end DMMAC
