import DMMACProof.CubicVarianceAssembly

/-! Conditional codeword variance with the row bounds from Appendix D. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {A B T : Type*} [Fintype A] [Fintype B] [Fintype T]

def cubicWordRow (K : T → T → ℝ) (X : A → EuclideanSpace ℝ T) (i : T) (m : A) : ℝ :=
  ∑ j, K i j * X m j

private theorem expect_fourth_row_le {p : A → ℝ} (X : A → EuclideanSpace ℝ T)
    (K : T → T → ℝ) {b : ℝ} (hb : 0 ≤ b) (i : T)
    (hK : ∑ j, (K i j)^2 ≤ b/4)
    (h : ∀ w : T → ℝ, expect p (fun x => (∑ j, w j*X x j)^4) ≤ 16*b^2*(∑ j, (w j)^2)^2) :
    expect p (fun x => (cubicWordRow K X i x)^4) ≤ (b^2)^2 := by
  refine (h (K i)).trans ?_
  have hs := (sq_le_sq₀ (sum_nonneg (fun j (_ : j ∈ univ) => sq_nonneg (K i j)))
    (by linarith only [hb])).2 hK
  calc
    _ ≤ 16*b^2*(b/4)^2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

private theorem cubic_same_user_snd_variance_le {p : A → ℝ} {q : B → ℝ}
    (hp : IsPMF p) (hq : IsPMF q)
    (X : T → A → ℝ) (Y U V : T → B → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hY : ∀ i y, |Y i y| ≤ 1)
    (hX : ∀ w : T → ℝ, expect p (fun x => (∑ i, w i * X i x)^2) ≤ b*∑ i, (w i)^2) :
    variance (prodDist p q) (fun xy => ∑ i, X i xy.1 * Y i xy.2 * U i xy.2 * V i xy.2) ≤
      b * ∑ i, expect q (fun y => (U i y)^2 * (V i y)^2) := by
  have hswap :
      (fun xy : A × B => ∑ i, X i xy.1 * Y i xy.2 * U i xy.2 * V i xy.2) =
        fun xy => (fun yx : B × A => ∑ i, Y i yx.1 * X i yx.2 * U i yx.1 * V i yx.1)
          ((Equiv.prodComm A B) xy) := by
    funext xy
    exact sum_congr rfl fun i _ => by
      change X i xy.1 * Y i xy.2 * U i xy.2 * V i xy.2 =
        Y i xy.2 * X i xy.1 * U i xy.2 * V i xy.2
      rw [mul_comm (X i xy.1)]
  rw [hswap,variance_transfer_equiv (Equiv.prodComm A B) (prodDist p q) (prodDist q p)
    (fun _ => mul_comm _ _)
    (fun yx => ∑ i, Y i yx.1 * X i yx.2 * U i yx.1 * V i yx.1)]
  exact cubic_same_user_variance_le hq hp Y X U V hb hY hX

private theorem cubic_word_mixed_fourth_cap {μ : A → ℝ} (hμ : IsPMF μ)
    (Z : A → EuclideanSpace ℝ T) (K₁ K₂ : T → T → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hrow₁ : ∀ i, ∑ j, (K₁ i j)^2 ≤ b/4) (hrow₂ : ∀ i, ∑ j, (K₂ i j)^2 ≤ b/4)
    (h4 : ∀ w : T → ℝ, expect μ (fun z => (∑ j, w j*Z z j)^4) ≤ 16*b^2*(∑ j, (w j)^2)^2) :
    (∑ i, expect μ (fun z => (cubicWordRow K₁ Z i z)^2*(cubicWordRow K₂ Z i z)^2)) ≤
      (Fintype.card T:ℝ)*b^4 := by
  calc
    _ ≤ ∑ _ : T, b^4 := by
      apply sum_le_sum
      intro i _
      have h := expect_product_squares_le_of_fourth hμ (cubicWordRow K₁ Z i)
        (cubicWordRow K₂ Z i) (sq_nonneg b) (sq_nonneg b)
        (expect_fourth_row_le Z K₁ hb i (hrow₁ i) h4)
        (expect_fourth_row_le Z K₂ hb i (hrow₂ i) h4)
      exact h.trans_eq (by ring)
    _ = _ := by simp [nsmul_eq_mul]

private theorem cubic_word_weighted_second_cap {μ : A → ℝ} (hμ : IsPMF μ)
    (Z : A → EuclideanSpace ℝ T) (K : T → T → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hZ : ∀ i z, |Z z i| ≤ 1)
    (hlin : ∀ w : T → ℝ, expect μ (fun z => (∑ j, w j*Z z j)^2) ≤ b*∑ j, (w j)^2)
    (hK : ∀ i, ∑ j, (K i j)^2 ≤ b/4) :
    (∑ i, expect μ (fun z => (Z z i*cubicWordRow K Z i z)^2)) ≤ (Fintype.card T:ℝ)*(b*(b/4)) := by
  calc
    _ ≤ ∑ _ : T, b*(b/4) := sum_le_sum fun i _ =>
      (cubic_rows_secondMoment_le hμ (fun i z => Z z i) K hZ hlin i).trans
        (mul_le_mul_of_nonneg_left (hK i) hb)
    _ = _ := by simp [nsmul_eq_mul]

/-- The four codeword contributions in Appendix D, with the offset
second moment left in its separate form. -/
theorem cubic_codeword_variance_from_rows
    {p : A → ℝ} {q : B → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (X : A → EuclideanSpace ℝ T) (Y : B → EuclideanSpace ℝ T)
    (K₁ K₂ : T → T → ℝ) (d θ : T → ℝ) {b qBound B₀ : ℝ}
    (hb : 0 ≤ b) (hQ : 0 ≤ qBound)
    (hX : ∀ i x, |X x i| ≤ 1) (hY : ∀ i y, |Y y i| ≤ 1)
    (hLinX : ∀ w : T → ℝ, expect p (fun x => (∑ j, w j*X x j)^2) ≤ b*∑ j, (w j)^2)
    (hLinY : ∀ w : T → ℝ, expect q (fun y => (∑ j, w j*Y y j)^2) ≤ b*∑ j, (w j)^2)
    (hFourthX : ∀ w : T → ℝ,
      expect p (fun x => (∑ j, w j*X x j)^4) ≤ 16*b^2*(∑ j, (w j)^2)^2)
    (hFourthY : ∀ w : T → ℝ,
      expect q (fun y => (∑ j, w j*Y y j)^4) ≤ 16*b^2*(∑ j, (w j)^2)^2)
    (hQuadX : ∀ Q : Matrix T T ℝ, Q.IsSymm →
      variance p (fun x => quadEval Q (X x)) ≤ qBound*quadFrobSq Q)
    (hQuadY : ∀ Q : Matrix T T ℝ, Q.IsSymm →
      variance q (fun y => quadEval Q (Y y)) ≤ qBound*quadFrobSq Q)
    (hsep₁ : ∀ i j, K₁ i j*K₁ j i=0) (hsep₂ : ∀ i j, K₂ i j*K₂ j i=0)
    (hrow₁ : ∀ i, ∑ j, (K₁ i j)^2 ≤ b/4) (hrow₂ : ∀ i, ∑ j, (K₂ i j)^2 ≤ b/4) :
    let U₁ := cubicWordRow K₁ X
    let U₂ := cubicWordRow K₂ X
    let V₁ := cubicWordRow K₁ Y
    let V₂ := cubicWordRow K₂ Y
    (expect (prodDist p q) (fun xy =>
      (∑ i, (d i*X xy.1 i+θ i)*(U₁ i xy.1+V₁ i xy.2)*(U₂ i xy.1+V₂ i xy.2))^2) ≤ B₀) →
    variance (prodDist p q) (fun xy =>
      ∑ i, (X xy.1 i*Y xy.2 i+d i*X xy.1 i+θ i)*
        (U₁ i xy.1+V₁ i xy.2)*(U₂ i xy.1+V₂ i xy.2)) ≤
          5*(2*b^5*(Fintype.card T:ℝ) + qBound*b^3*(Fintype.card T:ℝ)/8 + B₀) := by
  intro U₁ U₂ V₁ V₂ h₀
  let N : ℝ := Fintype.card T
  let Q := qBound*(b/4)/2
  let L := N*(b*(b/4))
  have hQ₀ : 0 ≤ Q := by dsimp [Q]; positivity
  have h11 := cubic_same_user_variance_le hp hq (fun i x => X x i) (fun i y => Y y i)
    U₁ U₂ hb hX hLinY
  have h22 := cubic_same_user_snd_variance_le hp hq (fun i x => X x i) (fun i y => Y y i)
    V₁ V₂ hb hY hLinX
  have h12 := independent_dot_variance_le hp hq (fun i x => X x i*U₁ i x)
    (fun i y => Y y i*V₂ i y)
    (cubic_rows_projection_variance X K₁ hQ hsep₁ hrow₁ hQuadX)
    (cubic_rows_projection_variance Y K₂ hQ hsep₂ hrow₂ hQuadY)
  have h21 := independent_dot_variance_le hp hq (fun i x => X x i*U₂ i x)
    (fun i y => Y y i*V₁ i y)
    (cubic_rows_projection_variance X K₂ hQ hsep₂ hrow₂ hQuadX)
    (cubic_rows_projection_variance Y K₁ hQ hsep₁ hrow₁ hQuadY)
  have h11' := h11.trans (mul_le_mul_of_nonneg_left
    (cubic_word_mixed_fourth_cap hp X K₁ K₂ hb hrow₁ hrow₂ hFourthX) hb)
  have h22' := h22.trans (mul_le_mul_of_nonneg_left
    (cubic_word_mixed_fourth_cap hq Y K₁ K₂ hb hrow₁ hrow₂ hFourthY) hb)
  have h12' := h12.trans (add_le_add
    (mul_le_mul_of_nonneg_left (cubic_word_weighted_second_cap hp X K₁ hb hX hLinX hrow₁) hQ₀)
    (mul_le_mul_of_nonneg_left (cubic_word_weighted_second_cap hq Y K₂ hb hY hLinY hrow₂) hQ₀))
  have h21' := h21.trans (add_le_add
    (mul_le_mul_of_nonneg_left (cubic_word_weighted_second_cap hp X K₂ hb hX hLinX hrow₂) hQ₀)
    (mul_le_mul_of_nonneg_left (cubic_word_weighted_second_cap hq Y K₁ hb hY hLinY hrow₁) hQ₀))
  refine (cubic_codeword_mean_variance_le hp hq (fun i x => X x i) (fun i y => Y y i)
    U₁ U₂ V₁ V₂ d θ h11' h12' h21' h22' h₀).trans_eq ?_
  ring

end
end DMMAC
