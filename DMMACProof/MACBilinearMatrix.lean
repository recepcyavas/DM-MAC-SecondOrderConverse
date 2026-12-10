import DMMACProof.RectangularQuadraticPullback
import DMMACProof.PartBConditionalGaussian
import DMMACProof.CellBilinearMoments

/-! The matrix and the two finite input vectors of the actual cell interaction. -/
namespace DMMAC
open InfoTheory Matrix
open Finset hiding expect
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace
open Classical
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}

def timeDiagonalMatrix (H : Fin n → I → J → ℝ) : Matrix (Fin n × I) (Fin n × J) ℝ :=
  Matrix.of fun a b => if a.1=b.1 then H a.1 a.2 b.2 else 0

private theorem timeDiagonalMatrix_apply_image (H : Fin n → I → J → ℝ)
    (v : EuclideanSpace ℝ (Fin n × J)) (i : Fin n × I) :
    matrixImage (timeDiagonalMatrix H) v i = ∑ j, H i.1 i.2 j * v (i.1,j) := by
  unfold matrixImage Matrix.mulVec dotProduct
  simp [timeDiagonalMatrix,Fintype.sum_prod_type,ite_mul,sum_ite_irrel]

theorem timeDiagonalMatrix_norm_le (H : Fin n → I → J → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t i j, |H t i j| ≤ B) :
    ‖timeDiagonalMatrix H‖ ≤ Real.sqrt ((Fintype.card I:ℝ)*Fintype.card J*B^2) := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  change ‖matrixImage (timeDiagonalMatrix H) v‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow,Real.sq_sqrt (by positivity),EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type,Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro t _
  have hs (i : I) : (∑ j, H t i j * v (t,j))^2 ≤
      ((Fintype.card J:ℝ)*B^2)*∑ j, (v (t,j))^2 := by
    have he := sum_mul_sq_le_sq_mul_sq univ (H t i) (fun j => v (t,j))
    have h₀ : (∑ j, (H t i j)^2) ≤ (Fintype.card J:ℝ)*B^2 := by
      calc _ ≤ ∑ _j : J, B^2 := sum_le_sum fun j _ => by
             simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h t i j) 2
           _ = _ := by simp
    exact he.trans (mul_le_mul_of_nonneg_right h₀ (sum_nonneg fun _ _ => sq_nonneg _))
  simp_rw [timeDiagonalMatrix_apply_image]
  calc
    _ ≤ ∑ _i : I, ((Fintype.card J:ℝ)*B^2)*∑ j, (v (t,j))^2 := sum_le_sum fun i _ => hs i
    _ = _ := by simp [mul_assoc]

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def projectedDensityMeanMatrix (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (u : Fin 2 → ℝ) :
    Matrix (Fin n × X₁) (Fin n × X₂) ℝ :=
  timeDiagonalMatrix (fun t a b => ∑ k, u k*rectDensityMean W c A B t a b k)

theorem projectedDensityMeanMatrix_bound (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hW : ∀ x y, 0 < W.transition x y) (hA : A.Nonempty) (hB : B.Nonempty)
    (u : Fin 2 → ℝ) :
    ‖projectedDensityMeanMatrix W c A B u‖ ≤ Real.sqrt
      ((Fintype.card X₁:ℝ)*Fintype.card X₂*(densityLogBound W*(∑ k, |u k|))^2) := by
  apply timeDiagonalMatrix_norm_le _ (mul_nonneg (densityLogBound_nonneg W hW) (sum_nonneg fun _ _ => abs_nonneg _))
  intro t a b
  have hM (k : Fin 2) : |rectDensityMean W c A B t a b k| ≤ densityLogBound W := by
    unfold rectDensityMean
    apply abs_le.2
    constructor
    · rw [← expect_const (W.stochastic (a,b)) (-(densityLogBound W))]
      exact expect_mono (W.stochastic (a,b)).nonneg (fun y =>
        (abs_le.mp (infoDensity_abs_le W hW (rectInput₁_isPMF c A hA t)
          (rectInput₂_isPMF c B hB t) ((a,b),y) k)).1)
    · rw [← expect_const (W.stochastic (a,b)) (densityLogBound W)]
      exact expect_mono (W.stochastic (a,b)).nonneg (fun y =>
        (abs_le.mp (infoDensity_abs_le W hW (rectInput₁_isPMF c A hA t)
          (rectInput₂_isPMF c B hB t) ((a,b),y) k)).2)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [abs_mul,mul_comm (densityLogBound W)]
  exact mul_le_mul_of_nonneg_left (hM k) (abs_nonneg _)

/-- The normalized bilinear statistic is exactly the projected interaction in (105). -/
theorem projectedCellInteraction_eq_matrix (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (u : Fin 2 → ℝ) (m : J) (j : K) :
    projectedCellInteraction W c J K u (m.val,j.val) =
      ⟪matrixImage (projectedDensityMeanMatrix W c A B u)
          (centeredCellWord K (fun i => c.enc₂ i.val) j),
        centeredCellWord J (fun i => c.enc₁ i.val) m⟫_ℝ/Real.sqrt (n:ℝ) := by
  unfold projectedCellInteraction
  congr 1
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Fintype.sum_prod_type,
    projectedDensityMeanMatrix,timeDiagonalMatrix_apply_image]
  simp only [cellInteractionRawMessage,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro k _
  change _ = _
  dsimp [centeredCellWord,centeredIndicatorStack,cellInput₁,cellInput₂]
  ring

end
end DMMAC
