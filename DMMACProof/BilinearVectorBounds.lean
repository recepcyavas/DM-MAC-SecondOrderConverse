import DMMACProof.RectangularQuadraticPullback
import DMMACProof.ProductVariance

/-! Finite input moments in the bilinear-form theorem. -/
namespace DMMAC
open InfoTheory Matrix
open Finset hiding expect
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace
open Classical
noncomputable section
variable {M I J : Type*} [Fintype M] [Fintype I] [Fintype J]

/-- The centered vectors, norm bound, and two projection assumptions in Lemma 9. -/
structure BilinearVectorBounds (p : M → ℝ) (Z : M → EuclideanSpace ℝ I)
    (L b T : ℝ) : Prop where
  centered : ∀ i, expect p (fun m => Z m i) = 0
  norm_sq : ∀ m, ‖Z m‖^2 ≤ L
  mgf : ∀ v : EuclideanSpace ℝ I,
    expect p (fun m => Real.exp ⟪v,Z m⟫_ℝ) ≤ Real.exp (b*‖v‖^2)
  quadratic_variance : ∀ Q : Matrix I I ℝ, Q.IsSymm →
    variance p (fun m => quadEval Q (Z m)) ≤ T*quadFrobSq Q

/-- Absorb the bilinear matrix into the second user's word, with explicit
constants for each of the norm and moment bounds. -/
theorem bilinearVectorBounds_image {p : M → ℝ} {Z : M → EuclideanSpace ℝ J}
    {L b T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (h : BilinearVectorBounds p Z L b T)
    (C : Matrix I J ℝ) :
    BilinearVectorBounds p (fun m => matrixImage C (Z m))
      (L*‖C‖^2) (b*‖C‖^2) (T*‖C‖^4) := by
  constructor
  · intro i
    change expect p (fun m => ∑ j, C i j * Z m j) = 0
    rw [expect_sum]
    simp only [expect_const_mul,h.centered,mul_zero,sum_const_zero]
  · intro m
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (matrixImage_norm_le C (Z m)) 2
    rw [mul_pow] at h₁
    exact h₁.trans ((mul_le_mul_of_nonneg_left (h.norm_sq m) (sq_nonneg ‖C‖)).trans_eq (mul_comm _ _))
  · intro v
    simp_rw [matrixImage_adj C]
    refine (h.mgf (matrixImage Cᵀ v)).trans (Real.exp_le_exp.mpr ?_)
    have hnorm : ‖Cᵀ‖ = ‖C‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose C
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (matrixImage_norm_le Cᵀ v) 2
    rw [hnorm,mul_pow] at h₁
    exact (mul_le_mul_of_nonneg_left h₁ hb).trans_eq (by ring)
  · intro Q hQ
    simp_rw [matrixImage_quad C Q]
    have hs : (Cᵀ*Q*C).IsSymm := by
      unfold Matrix.IsSymm
      rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hQ.eq,← Matrix.mul_assoc]
    exact (h.quadratic_variance _ hs).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (matrixImage_frob_pullback C Q) hT)

theorem BilinearVectorBounds.mono {p : M → ℝ} {Z : M → EuclideanSpace ℝ I}
    {L b T L' b' T' : ℝ} (h : BilinearVectorBounds p Z L b T)
    (hL : L ≤ L') (hb : b ≤ b') (hT : T ≤ T') :
    BilinearVectorBounds p Z L' b' T' := by
  refine ⟨h.centered,fun m => (h.norm_sq m).trans hL,?_,?_⟩
  · intro v
    exact (h.mgf v).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (sq_nonneg _)))
  · intro Q hQ
    exact (h.quadratic_variance Q hQ).trans
      (mul_le_mul_of_nonneg_right hT (quadFrobSq_nonneg _))

theorem matrixImage_covariance_bound {p : M → ℝ} {Z : M → EuclideanSpace ℝ J}
    (C : Matrix I J ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v : EuclideanSpace ℝ J, variance p (fun m => ⟪v,Z m⟫_ℝ) ≤ b*‖v‖^2) :
    ∀ v : EuclideanSpace ℝ I,
      variance p (fun m => ⟪v,matrixImage C (Z m)⟫_ℝ) ≤ (b*‖C‖^2)*‖v‖^2 := by
  intro v
  simp_rw [matrixImage_adj]
  have hC := matrixImage_norm_le Cᵀ v
  rw [opNorm_transpose_real] at hC
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hC 2
  rw [mul_pow] at h2
  exact (h _).trans ((mul_le_mul_of_nonneg_left h2 hb).trans_eq (by ring))

end
end DMMAC
