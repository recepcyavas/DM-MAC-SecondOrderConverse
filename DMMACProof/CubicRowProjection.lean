import DMMACProof.CubicCodewordVariance
import DMMACProof.QuadraticAlgebra

/-! The projection bounds for the independent random vectors in the mixed terms. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {A T : Type*} [Fintype A] [Fintype T]

/-- The linear form in row-wise products is a symmetric quadratic form. -/
def cubicSymmetricRows (k : T → T → ℝ) (w : T → ℝ) : Matrix T T ℝ :=
  Matrix.of fun i j => (w i*k i j+w j*k j i)/2

theorem cubicSymmetricRows_symm (k : T → T → ℝ) (w : T → ℝ) :
    (cubicSymmetricRows k w).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply,cubicSymmetricRows,Matrix.of_apply]
  ring

theorem cubicSymmetricRows_eval (k : T → T → ℝ) (w : T → ℝ)
    (z : EuclideanSpace ℝ T) :
    quadEval (cubicSymmetricRows k w) z =
      ∑ i, w i*(z i*(∑ j, k i j*z j)) := by
  have hswap :
      (∑ i, ∑ j, w j*k j i*(z i*z j)) = ∑ i, ∑ j, w i*k i j*(z i*z j) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  unfold quadEval quadPair quadOuter
  simp only [cubicSymmetricRows,Matrix.of_apply,Fintype.sum_prod_type]
  have h (i j : T) :
      (w i*k i j+w j*k j i)/2*(z i*z j) =
        (1/2:ℝ)*(w i*k i j*(z i*z j)+w j*k j i*(z i*z j)) := by ring
  simp_rw [h,← mul_sum,sum_add_distrib]
  rw [hswap]
  simp only [mul_add]
  have he (i : T) : w i*(z i*∑ j, k i j*z j) =
      ∑ j, w i*k i j*(z i*z j) := by
    simp only [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [he]
  ring

/-- The anchor and side positions are disjoint. Thus a coefficient and its
transpose cannot both be nonzero, yielding the factor one half. -/
theorem cubicSymmetricRows_frob_le (k : T → T → ℝ) (w : T → ℝ) {r : ℝ}
    (hsep : ∀ i j, k i j*k j i = 0) (hr : ∀ i, ∑ j, (k i j)^2 ≤ r) :
    quadFrobSq (cubicSymmetricRows k w) ≤ (r/2) * ∑ i, (w i)^2 := by
  have he (i j : T) :
      ((w i*k i j+w j*k j i)/2)^2 =
        (1/4:ℝ)*((w i*k i j)^2+(w j*k j i)^2) := by
    have hzero : (w i*k i j)*(w j*k j i) = 0 := calc
      _ = (w i*w j)*(k i j*k j i) := by ring
      _ = _ := by rw [hsep,mul_zero]
    nlinarith only [hzero]
  have hswap :
      (∑ i, ∑ j, (w j*k j i)^2) = ∑ i, ∑ j, (w i*k i j)^2 := sum_comm
  unfold quadFrobSq
  simp only [cubicSymmetricRows,Matrix.of_apply,Fintype.sum_prod_type]
  simp_rw [he,← mul_sum,sum_add_distrib]
  rw [hswap]
  have hmain : (∑ i, ∑ j, (w i*k i j)^2) ≤ r*∑ i, (w i)^2 := by
    simp only [mul_pow,← mul_sum]
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_comm r ((w i)^2)]
    exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  linarith only [hmain]

theorem cubic_rows_projection_variance {p : A → ℝ} (X : A → EuclideanSpace ℝ T)
    (k : T → T → ℝ) {b r : ℝ} (hb : 0 ≤ b)
    (hsep : ∀ i j, k i j*k j i = 0) (hr : ∀ i, ∑ j, (k i j)^2 ≤ r)
    (hq : ∀ Q : Matrix T T ℝ, Q.IsSymm →
      variance p (fun x => quadEval Q (X x)) ≤ b*quadFrobSq Q) (w : T → ℝ) :
    variance p (fun x => ∑ i, w i*(X x i*(∑ j, k i j*X x j))) ≤
      (b*r/2) * ∑ i, (w i)^2 := by
  simp_rw [← cubicSymmetricRows_eval k w]
  calc
    _ ≤ _ := hq _ (cubicSymmetricRows_symm k w)
    _ ≤ b*((r/2)*∑ i, (w i)^2) :=
      mul_le_mul_of_nonneg_left (cubicSymmetricRows_frob_le k w hsep hr) hb
    _ = _ := by ring

theorem cubic_rows_secondMoment_le {p : A → ℝ} (hp : IsPMF p) (X : T → A → ℝ)
    (k : T → T → ℝ) {b : ℝ}
    (hX : ∀ i x, |X i x| ≤ 1)
    (hlin : ∀ w : T → ℝ, expect p (fun x => (∑ i, w i*X i x)^2) ≤ b*∑ i, (w i)^2)
    (i : T) :
    expect p (fun x => (X i x*(∑ j, k i j*X j x))^2) ≤ b*∑ j, (k i j)^2 := by
  refine (expect_mono hp.nonneg (fun x => ?_)).trans (hlin (k i))
  have hs : (X i x)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (hX i x)
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans_eq (one_mul _)

end
end DMMAC
