import DMMACProof.RowInverse

/-! Algebra of the two-use law in Lemma 7. -/
namespace DMMAC
open InfoTheory Matrix
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The two marginal laws of an input pair can differ across positions. -/
def pairFirst {X : Type*} [Fintype X] (j : X × X → ℝ) (a : X) := ∑ b, j (a,b)
def pairSecond {X : Type*} [Fintype X] (j : X × X → ℝ) (b : X) := ∑ a, j (a,b)

/-- The signed departure from a product of the two marginals. -/
def pairResidual {X : Type*} [Fintype X] (j : X × X → ℝ) : X × X → ℝ :=
  j - prodDist (pairFirst j) (pairSecond j)

theorem pairFirst_isPMF {X : Type*} [Fintype X] {j : X × X → ℝ} (hj : IsPMF j) :
    IsPMF (pairFirst j) :=
  ⟨fun _ => sum_nonneg fun _ _ => hj.nonneg _, (Fintype.sum_prod_type j).symm.trans hj.sum_eq_one⟩

theorem pairSecond_isPMF {X : Type*} [Fintype X] {j : X × X → ℝ} (hj : IsPMF j) :
    IsPMF (pairSecond j) := by
  refine ⟨fun _ => sum_nonneg fun _ _ => hj.nonneg _,?_⟩
  unfold pairSecond
  rw [sum_comm,← Fintype.sum_prod_type j]
  exact hj.sum_eq_one

theorem pairResidual_first {X : Type*} [Fintype X] {j : X × X → ℝ} (hj : IsPMF j) (a : X) :
    pairFirst (pairResidual j) a = 0 := by
  unfold pairFirst pairResidual
  change (∑ b, (j (a,b) - pairFirst j a * pairSecond j b)) = 0
  rw [sum_sub_distrib,← mul_sum,(pairSecond_isPMF hj).sum_eq_one,mul_one]
  exact sub_self _

theorem pairResidual_second {X : Type*} [Fintype X] {j : X × X → ℝ} (hj : IsPMF j) (b : X) :
    pairSecond (pairResidual j) b = 0 := by
  unfold pairSecond pairResidual
  change (∑ a, (j (a,b) - pairFirst j a * pairSecond j b)) = 0
  rw [sum_sub_distrib,← sum_mul,(pairFirst_isPMF hj).sum_eq_one,one_mul]
  exact sub_self _

private theorem expect_prod_separate {X Z : Type*} [Fintype X] [Fintype Z]
    (p : X → ℝ) (q : Z → ℝ) (f : X → ℝ) (g : Z → ℝ) :
    expect (prodDist p q) (fun z => f z.1*g z.2) = expect p f * expect q g := by
  simp only [InfoTheory.expect,prodDist,Fintype.sum_prod_type]
  rw [sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

private theorem expect_channel_row (W : Channel X₁ X₂ Y) (p : X₁ → ℝ) (q : X₂ → ℝ) (y : Y) :
    expect p (fun a => expect q (fun b => W.transition (a,b) y)) = outputLaw W p q y := by
  simp only [InfoTheory.expect,outputLaw_eq_sum,sum_mul]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

theorem twoUseOutput_prod (W : Channel X₁ X₂ Y) (p p' : X₁ → ℝ) (q q' : X₂ → ℝ) :
    twoUseOutput W (prodDist p p') (prodDist q q') =
      prodDist (outputLaw W p q) (outputLaw W p' q') := by
  funext yy
  unfold twoUseOutput
  have hq (a : X₁ × X₁) := expect_prod_separate q q'
    (fun b => W.transition (a.1,b) yy.1) (fun b => W.transition (a.2,b) yy.2)
  simp_rw [hq]
  rw [expect_prod_separate p p' (fun a => expect q (fun b => W.transition (a,b) yy.1))
    (fun a => expect q' (fun b => W.transition (a,b) yy.2))]
  simp only [expect_channel_row,prodDist]

private theorem expect_weight_sub {X : Type*} [Fintype X] (a b f : X → ℝ) :
    expect (a-b) f = expect a f - expect b f := by
  simp [expect,Pi.sub_apply,mul_sub,sum_sub_distrib]


theorem twoUseOutput_expand (W : Channel X₁ X₂ Y) (j₁ : X₁ × X₁ → ℝ) (j₂ : X₂ × X₂ → ℝ) :
    let p := prodDist (pairFirst j₁) (pairSecond j₁)
    let q := prodDist (pairFirst j₂) (pairSecond j₂)
    twoUseOutput W j₁ j₂ - twoUseOutput W p q =
      twoUseOutput W (pairResidual j₁) q +
      twoUseOutput W p (pairResidual j₂) +
      twoUseOutput W (pairResidual j₁) (pairResidual j₂) := by
  ext yy
  simp only [twoUseOutput, pairResidual, Pi.add_apply,Pi.sub_apply]
  simp_rw [expect_weight_sub,expect_sub]
  ring

/-- The linear response at the product of the two users' time marginals. -/
def twoUseLinear (W : Channel X₁ X₂ Y) (p p' : X₁ → ℝ) (q q' : X₂ → ℝ)
    (R₁ : X₁ × X₁ → ℝ) (R₂ : X₂ × X₂ → ℝ) : Y × Y → ℝ :=
  twoUseOutput W R₁ (prodDist q q') + twoUseOutput W (prodDist p p') R₂

private theorem twoUseOutput_rightProd (W : Channel X₁ X₂ Y) (R₁ : X₁ × X₁ → ℝ)
    (q q' : X₂ → ℝ) (y y' : Y) :
    twoUseOutput W R₁ (prodDist q q') (y,y') =
      ∑ a, ∑ a', R₁ (a,a') * (outputGivenFirst W q a y * outputGivenFirst W q' a' y') := by
  unfold twoUseOutput
  have hq (a : X₁ × X₁) := expect_prod_separate q q'
    (fun b => W.transition (a.1,b) y) (fun b => W.transition (a.2,b) y')
  simp_rw [hq]
  simp only [expect,Fintype.sum_prod_type,outputGivenFirst,outDist]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro a' _
  simp only [mul_comm (W.transition _ _) (q _),mul_comm (W.transition _ _) (q' _)]
  ring

private theorem twoUseOutput_leftProd (W : Channel X₁ X₂ Y) (p p' : X₁ → ℝ)
    (R₂ : X₂ × X₂ → ℝ) (y y' : Y) :
    twoUseOutput W (prodDist p p') R₂ (y,y') =
      ∑ b, ∑ b', R₂ (b,b') * (outputGivenSecond W p b y * outputGivenSecond W p' b' y') := by
  unfold twoUseOutput
  have h : expect (prodDist p p') (fun a => expect R₂ (fun b =>
      W.transition (a.1,b.1) y*W.transition (a.2,b.2) y')) =
      expect R₂ (fun b => expect (prodDist p p') (fun a =>
        W.transition (a.1,b.1) y*W.transition (a.2,b.2) y')) := by
    simp only [expect,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro _ _
    apply sum_congr rfl
    intro _ _
    ring
  rw [h]
  have hp (b : X₂ × X₂) := expect_prod_separate p p'
    (fun a => W.transition (a,b.1) y) (fun a => W.transition (a,b.2) y')
  simp_rw [hp]
  simp only [expect,Fintype.sum_prod_type,outputGivenSecond,outDist]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro b' _
  simp only [mul_comm (W.transition _ _) (p _),mul_comm (W.transition _ _) (p' _)]
  ring

/-- The rectangular matrix representation in the proof of Lemma 7. -/
theorem twoUseLinear_eq_matrix (W : Channel X₁ X₂ Y) (p p' : X₁ → ℝ) (q q' : X₂ → ℝ)
    (R₁ : X₁ × X₁ → ℝ) (R₂ : X₂ × X₂ → ℝ) (y y' : Y) :
    twoUseLinear W p p' q q' R₁ R₂ (y,y') =
      ((stackedOutput W p q)ᵀ *
        Matrix.fromBlocks (Matrix.of fun a a' => R₁ (a,a')) 0 0
          (Matrix.of fun b b' => R₂ (b,b')) *
        stackedOutput W p' q') y y' := by
  unfold twoUseLinear
  rw [Pi.add_apply,twoUseOutput_rightProd,twoUseOutput_leftProd]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_sum_type,stackedOutput,
    Sum.elim_inl,Sum.elim_inr,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.of_apply,Matrix.zero_apply,
    mul_zero, sum_const_zero, add_zero, zero_add, sum_mul]
  congr 1 <;> rw [sum_comm] <;>
    (repeat' (apply sum_congr rfl; intro _ _)) <;> ring

/-- The rank condition recovers every column whose first user's entries sum to zero. -/
private theorem stacked_left_cancel {I : Type*} [Fintype I] (W : Channel X₁ X₂ Y)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hp : IsPMF p) (hr : outputRankCondition W p q)
    (A : Matrix (X₁ ⊕ X₂) I ℝ) (hz : ∀ i, ∑ a, A (Sum.inl a) i = 0)
    (h : (stackedOutput W p q)ᵀ * A = 0) : A = 0 := by
  ext i j
  have ht : (stackedOutput W p q)ᵀ.mulVecLin
      (Sum.elim (fun a => A (Sum.inl a) j) (fun b => A (Sum.inr b) j)) = 0 := by
    ext y
    have he := congrFun (congrFun h y) j
    simpa only [Matrix.mul_apply,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
      Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Matrix.zero_apply,Pi.zero_apply] using he
  have ht' := outputRank_tangent_injective W hp hr _ _ (hz j) ht
  cases i with
  | inl a => exact congrFun ht'.1 a
  | inr b => exact congrFun ht'.2 b

/-- The linear term has trivial kernel on the signed residuals with zero marginals. -/
theorem twoUseLinear_injective (W : Channel X₁ X₂ Y) {p : X₁ → ℝ} {q : X₂ → ℝ}
    (hp : IsPMF p) (hr : outputRankCondition W p q)
    (R₁ : X₁ × X₁ → ℝ) (R₂ : X₂ × X₂ → ℝ)
    (hf : ∀ a, pairFirst R₁ a = 0) (hs : ∀ a, pairSecond R₁ a = 0)
    (h : twoUseLinear W p p q q R₁ R₂ = 0) :
    R₁ = 0 ∧ R₂ = 0 := by
  let P := stackedOutput W p q
  let R : Matrix (X₁ ⊕ X₂) (X₁ ⊕ X₂) ℝ := Matrix.fromBlocks
    (Matrix.of fun a a' => R₁ (a,a')) 0 0 (Matrix.of fun b b' => R₂ (b,b'))
  have hc (j) : ∑ a, R (Sum.inl a) j = 0 := by
    cases j with
    | inl a => exact hs a
    | inr b => simp [R]
  have hrt (j) : ∑ a, Rᵀ (Sum.inl a) j = 0 := by
    cases j with
    | inl a => exact hf a
    | inr b => simp [R]
  have hm : Pᵀ * (R*P) = 0 := by
    rw [← Matrix.mul_assoc]
    ext y y'
    simpa only [twoUseLinear_eq_matrix,Matrix.zero_apply,Pi.zero_apply] using congrFun h (y,y')
  have hcol (y : Y) : ∑ a, (R*P) (Sum.inl a) y = 0 := by
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← sum_mul,hc,zero_mul,sum_const_zero]
  have hzero : R*P = 0 := stacked_left_cancel W hp hr _ hcol hm
  have hzt : Pᵀ*Rᵀ = 0 := by rw [← Matrix.transpose_mul,hzero,Matrix.transpose_zero]
  have hR : Rᵀ = 0 := stacked_left_cancel W hp hr _ hrt hzt
  constructor
  · funext a
    exact congrFun (congrFun hR (Sum.inl a.2)) (Sum.inl a.1)
  · funext b
    exact congrFun (congrFun hR (Sum.inr b.2)) (Sum.inr b.1)

/-- Scaling either signed input law scales the two-use output by the same factor. -/
theorem twoUseOutput_smul_left (W : Channel X₁ X₂ Y) (a : ℝ)
    (r₁ : X₁ × X₁ → ℝ) (r₂ : X₂ × X₂ → ℝ) :
    twoUseOutput W (a • r₁) r₂ = a • twoUseOutput W r₁ r₂ := by
  funext y
  simp only [twoUseOutput,expect,Pi.smul_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro _ _
  ring

theorem twoUseOutput_smul_right (W : Channel X₁ X₂ Y) (a : ℝ)
    (r₁ : X₁ × X₁ → ℝ) (r₂ : X₂ × X₂ → ℝ) :
    twoUseOutput W r₁ (a • r₂) = a • twoUseOutput W r₁ r₂ := by
  have he (f : X₂ × X₂ → ℝ) : expect (a • r₂) f = a*expect r₂ f := by
    simp only [expect,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro _ _
    ring
  funext y
  simp only [twoUseOutput,he,expect_const_mul,Pi.smul_apply,smul_eq_mul]

end
end DMMAC
