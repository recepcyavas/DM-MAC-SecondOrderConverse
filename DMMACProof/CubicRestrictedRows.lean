import DMMACProof.CubicColoredReadout
import DMMACProof.RectangularQuadraticPullback

/-! Restrict the row-matrix bounds to the anchor and side coordinates. -/
namespace DMMAC
open Finset Matrix
open scoped Matrix.Norms.L2Operator
open Classical
noncomputable section

variable {T : Type*} [Fintype T]

/-- The full-size matrix of the restricted rows, padded by zeros. -/
def cubicRestrictedRows (tag : T → Fin 3) (l : Fin 3) (K : T → T → ℝ) (i j : T) : ℝ :=
  if tag i = 0 ∧ tag j = l then K i j else 0

theorem cubicRestrictedRows_disjoint (tag : T → Fin 3) {l : Fin 3} (hl : l ≠ 0)
    (K : T → T → ℝ) (i j : T) :
    cubicRestrictedRows tag l K i j * cubicRestrictedRows tag l K j i = 0 := by
  unfold cubicRestrictedRows
  by_cases h : tag i = 0 ∧ tag j = l
  · simp [h,h.1,h.2,hl]
  · simp [h]

theorem cubicRestrictedRows_sq (tag : T → Fin 3) (l : Fin 3) (K : T → T → ℝ) (i : T) :
    ∑ j, (cubicRestrictedRows tag l K i j)^2 ≤ ∑ j, (K i j)^2 := by
  apply sum_le_sum
  intro j _
  unfold cubicRestrictedRows
  split_ifs <;> simp [sq_nonneg]

/-- Extending a weight by zero to all positions and then restricting the
result can only decrease the squared norm. -/
theorem cubic_restricted_transpose_bound (tag : T → Fin 3) (l : Fin 3) (K : T → T → ℝ) {b : ℝ}
    (h : ∀ w : T → ℝ, ∑ j, (∑ i, w i*K i j)^2 ≤ b^2*∑ i, (w i)^2)
    (w : ColorBlock tag 0 → ℝ) :
    ∑ j : ColorBlock tag l, (∑ i : ColorBlock tag 0, w i*K i.val j.val)^2 ≤
      b^2*∑ i, (w i)^2 := by
  let w' : T → ℝ := fun i => if h : tag i=0 then w ⟨i,h⟩ else 0
  have hw (i : ColorBlock tag 0) : w' i.val = w i := by
    simp [w',i.property]
  have hs (j : T) : (∑ i : ColorBlock tag 0, w i*K i.val j) = ∑ i, w' i*K i j := by
    conv_lhs => arg 2; ext i; rw [← hw i]
    rw [sum_colorBlock tag 0 (fun i => w' i*K i j)]
    exact sum_congr rfl fun i _ => by by_cases hi : tag i=0 <;> simp [w',hi]
  have hw₂ : (∑ i : ColorBlock tag 0, (w i)^2) = ∑ i, (w' i)^2 := by
    conv_lhs => arg 2; ext i; rw [← hw i]
    rw [sum_colorBlock tag 0 (fun i => (w' i)^2)]
    exact sum_congr rfl fun i _ => by by_cases hi : tag i=0 <;> simp [w',hi]
  simp_rw [hs]
  rw [sum_colorBlock tag l (fun j => (∑ i, w' i*K i j)^2),hw₂]
  exact (sum_le_sum (fun j _ => by split_ifs <;> simp [sq_nonneg])).trans (h w')

theorem cubic_transpose_bound_of_opNorm (K : Matrix T T ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hK : ‖K‖ ≤ b) (w : T → ℝ) :
    ∑ j, (∑ i, w i*K i j)^2 ≤ b^2*∑ i, (w i)^2 := by
  let v : EuclideanSpace ℝ T := WithLp.toLp 2 w
  have h := matrixImage_norm_le Kᵀ v
  rw [opNorm_transpose_real] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg v))
  have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).2 h'
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at hsq
  simpa [matrixImage,Matrix.mulVec,dotProduct,mul_comm] using hsq

end
end DMMAC
