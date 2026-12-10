import DMMACProof.InformationDensity

/-! The channel hypotheses of Theorem 2, manuscript v6.8, (26)–(28). -/

namespace DMMAC

open InfoTheory Finset
open scoped BigOperators
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- Stack the conditional output rows for the first and second users. -/
def stackedOutput (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    Matrix (X₁ ⊕ X₂) Y ℝ :=
  fun i => Sum.elim (outputGivenFirst W p₂) (outputGivenSecond W p₁) i

/-- Equation (26), with the rank over the reals. -/
def outputRankCondition (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : Prop :=
  (stackedOutput W p₁ p₂).rank = Fintype.card X₁ + Fintype.card X₂ - 1

theorem outputRank_card (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h : outputRankCondition W p₁ p₂) :
    Fintype.card X₁ + Fintype.card X₂ - 1 ≤ Fintype.card Y :=
  h ▸ (stackedOutput W p₁ p₂).rank_le_card_width

theorem first_rows_average (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) (y : Y) :
    ∑ a, p₁ a * outputGivenFirst W p₂ a y = outputLaw W p₁ p₂ y := by
  simp [outputLaw_eq_sum, outputGivenFirst, outDist, mul_sum, mul_assoc]

theorem second_rows_average (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) (y : Y) :
    ∑ b, p₂ b * outputGivenSecond W p₁ b y = outputLaw W p₁ p₂ y := by
  rw [outputLaw_eq_sum]
  simp only [outputGivenSecond, outDist, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

/-- The row map evaluated on a pair of signed input increments. -/
theorem stackedOutput_apply (W : Channel X₁ X₂ Y) (p₁ u : X₁ → ℝ) (p₂ v : X₂ → ℝ) (y : Y) :
    (stackedOutput W p₁ p₂).transpose.mulVecLin (Sum.elim u v) y =
      (∑ a, u a * outputGivenFirst W p₂ a y) + ∑ b, v b * outputGivenSecond W p₁ b y := by
  simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, stackedOutput]

/-- Each user's rows average to the same output law, giving the stated row relation. -/
theorem stackedOutput_rowRelation (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    Sum.elim p₁ (-p₂) ∈ (stackedOutput W p₁ p₂).transpose.mulVecLin.ker := by
  apply LinearMap.mem_ker.mpr
  ext y
  rw [stackedOutput_apply, first_rows_average]
  simp [← second_rows_average W p₁ p₂ y, neg_mul]

/-- Under (26), the displayed relation spans the whole left kernel. -/
theorem stackedOutput_ker (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (hr : outputRankCondition W p₁ p₂) :
    (stackedOutput W p₁ p₂).transpose.mulVecLin.ker =
      Submodule.span ℝ {Sum.elim p₁ (-p₂)} := by
  let A := stackedOutput W p₁ p₂
  have hn := A.transpose.mulVecLin.finrank_range_add_finrank_ker
  have hr' : Module.finrank ℝ (LinearMap.range A.transpose.mulVecLin) =
      Fintype.card X₁ + Fintype.card X₂ - 1 := by
    change A.transpose.rank = _
    rw [Matrix.rank_transpose]
    exact hr
  rw [hr', Module.finrank_pi, Fintype.card_sum] at hn
  have hpos : 0 < Fintype.card X₁ := Fintype.card_pos
  have hdim : Module.finrank ℝ A.transpose.mulVecLin.ker = 1 := by omega
  apply eq_span_singleton_of_mem_of_finrank_eq_one hdim (stackedOutput_rowRelation W p₁ p₂)
  intro hz
  have hp : p₁ = 0 := funext (fun a => congrFun hz (Sum.inl a))
  have := h₁.sum_eq_one
  simp [hp] at this

/-- A zero-sum change of both marginals with zero first output variation is zero. -/
theorem outputRank_tangent_injective (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (hr : outputRankCondition W p₁ p₂) (u : X₁ → ℝ) (v : X₂ → ℝ)
    (hu : ∑ a, u a = 0)
    (hd : (stackedOutput W p₁ p₂).transpose.mulVecLin (Sum.elim u v) = 0) :
    u = 0 ∧ v = 0 := by
  have hmem := LinearMap.mem_ker.mpr hd
  rw [stackedOutput_ker W h₁ hr] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hleft (a : X₁) : c * p₁ a = u a := congrFun hc (Sum.inl a)
  have hzero : c = 0 := by
    calc c = ∑ a, c * p₁ a := by rw [← mul_sum, h₁.sum_eq_one, mul_one]
         _ = ∑ a, u a := sum_congr rfl (fun a _ => hleft a)
         _ = 0 := hu
  rw [hzero, zero_smul] at hc
  exact ⟨funext (fun a => (congrFun hc (Sum.inl a)).symm),
    funext (fun b => (congrFun hc (Sum.inr b)).symm)⟩

/-- Along any pair of signed perturbations, the coefficient of the linear term
is the displayed stacked-row map; the remaining term is exactly quadratic. -/
theorem outputLaw_perturbation (W : Channel X₁ X₂ Y) (p₁ u : X₁ → ℝ) (p₂ v : X₂ → ℝ)
    (t : ℝ) (y : Y) :
    outputLaw W (fun a => p₁ a + t * u a) (fun b => p₂ b + t * v b) y =
      outputLaw W p₁ p₂ y + t * (stackedOutput W p₁ p₂).transpose.mulVecLin (Sum.elim u v) y +
      t^2 * outputLaw W u v y := by
  rw [stackedOutput_apply, first_rows_average, second_rows_average]
  simp only [outputLaw_eq_sum, mul_add, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

/-- The differential in the paper's first-order identifiability statement,
taken on the ambient signed arrays; in particular it applies to feasible
one-sided perturbations at boundary points of the probability simplices. -/
theorem outputLaw_hasDerivAt (W : Channel X₁ X₂ Y) (p₁ u : X₁ → ℝ) (p₂ v : X₂ → ℝ) :
    HasDerivAt (fun t : ℝ => outputLaw W (fun a => p₁ a + t * u a) (fun b => p₂ b + t * v b))
      ((stackedOutput W p₁ p₂).transpose.mulVecLin (Sum.elim u v)) 0 := by
  apply hasDerivAt_pi.mpr
  intro y
  simp_rw [outputLaw_perturbation]
  simpa [Pi.add_def] using (((hasDerivAt_const (0 : ℝ) (outputLaw W p₁ p₂ y)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const ((stackedOutput W p₁ p₂).transpose.mulVecLin
      (Sum.elim u v) y))).add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (outputLaw W u v y)))

/-- The law of two successive symbols of one user, with prescribed marginals. -/
structure HasTwoMarginals {X : Type*} [Fintype X] (j : X × X → ℝ) (p : X → ℝ) : Prop where
  pmf : IsPMF j
  first (x : X) : ∑ x', j (x,x') = p x
  second (x' : X) : ∑ x, j (x,x') = p x'

/-- Equation (27). The two users are independent; their two-symbol laws may have memory. -/
def twoUseOutput (W : Channel X₁ X₂ Y) (j₁ : X₁ × X₁ → ℝ) (j₂ : X₂ × X₂ → ℝ)
    (yy : Y × Y) : ℝ :=
  expect j₁ fun a => expect j₂ fun b =>
    W.transition (a.1,b.1) yy.1 * W.transition (a.2,b.2) yy.2

/-- The four input sums of equation (27). -/
theorem twoUseOutput_eq_sum (W : Channel X₁ X₂ Y) (j₁ : X₁ × X₁ → ℝ)
    (j₂ : X₂ × X₂ → ℝ) (y y' : Y) :
    twoUseOutput W j₁ j₂ (y,y') =
      ∑ a, ∑ a', ∑ b, ∑ b', j₁ (a,a') * j₂ (b,b') *
        W.transition (a,b) y * W.transition (a',b') y' := by
  simp only [twoUseOutput, InfoTheory.expect, Fintype.sum_prod_type, sum_mul]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

theorem twoUseOutput_isPMF (W : Channel X₁ X₂ Y) {j₁ : X₁ × X₁ → ℝ} {j₂ : X₂ × X₂ → ℝ}
    (h₁ : IsPMF j₁) (h₂ : IsPMF j₂) : IsPMF (twoUseOutput W j₁ j₂) := by
  let K (x : (X₁ × X₁) × (X₂ × X₂)) :=
    prodDist (W.transition (x.1.1,x.2.1)) (W.transition (x.1.2,x.2.2))
  have hK : IsChannel K := fun x => (W.stochastic _).prodDist (W.stochastic _)
  have eqn : twoUseOutput W j₁ j₂ = outDist (prodDist j₁ j₂) K := by
    funext yy
    simp only [twoUseOutput, InfoTheory.expect, outDist, prodDist, K, Fintype.sum_prod_type, sum_mul]
    repeat' (apply sum_congr rfl; intro _ _)
    ring
  rw [eqn]
  exact outDist_isPMF (h₁.prodDist h₂) hK

/-- Equation (28), with the quantifiers over both two-symbol laws explicit. -/
def twoUseCondition (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : Prop :=
  ∀ j₁ j₂, HasTwoMarginals j₁ p₁ → HasTwoMarginals j₂ p₂ →
    twoUseOutput W j₁ j₂ = prodDist (outputLaw W p₁ p₂) (outputLaw W p₁ p₂) →
    j₁ = prodDist p₁ p₁ ∧ j₂ = prodDist p₂ p₂

private theorem sum_expect' {X Z : Type*} [Fintype X] [Fintype Z]
    (p : X → ℝ) (f : X → Z → ℝ) :
    (∑ z, expect p (fun x => f x z)) = expect p (fun x => ∑ z, f x z) := by
  simp only [InfoTheory.expect,sum_mul]
  rw [sum_comm]

private theorem expect_first {X : Type*} [Fintype X] {j : X × X → ℝ} {p : X → ℝ}
    (h : HasTwoMarginals j p) (f : X → ℝ) :
    expect j (fun x => f x.1) = expect p f := by
  simp only [InfoTheory.expect,Fintype.sum_prod_type,← mul_sum,h.first]

private theorem expect_second {X : Type*} [Fintype X] {j : X × X → ℝ} {p : X → ℝ}
    (h : HasTwoMarginals j p) (f : X → ℝ) :
    expect j (fun x => f x.2) = expect p f := by
  simp only [InfoTheory.expect,Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [← mul_sum,h.second]

private theorem expect_channel (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) (y : Y) :
    expect p₁ (fun a => expect p₂ (fun b => W.transition (a,b) y)) = outputLaw W p₁ p₂ y := by
  simp only [InfoTheory.expect,outputLaw_eq_sum,sum_mul]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

theorem twoUseOutput_first (W : Channel X₁ X₂ Y) {j₁ : X₁ × X₁ → ℝ} {j₂ : X₂ × X₂ → ℝ}
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (h₁ : HasTwoMarginals j₁ p₁) (h₂ : HasTwoMarginals j₂ p₂)
    (y : Y) : ∑ y', twoUseOutput W j₁ j₂ (y,y') = outputLaw W p₁ p₂ y := by
  simp only [twoUseOutput, sum_expect', ← mul_sum, (W.stochastic _).sum_eq_one, mul_one]
  calc
    _ = expect j₁ (fun a => expect p₂ (fun b => W.transition (a.1,b) y)) :=
      congrArg (expect j₁) (funext (fun a => expect_first h₂ (fun b => W.transition (a.1,b) y)))
    _ = _ := (expect_first h₁ _).trans (expect_channel W p₁ p₂ y)

theorem twoUseOutput_second (W : Channel X₁ X₂ Y) {j₁ : X₁ × X₁ → ℝ} {j₂ : X₂ × X₂ → ℝ}
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (h₁ : HasTwoMarginals j₁ p₁) (h₂ : HasTwoMarginals j₂ p₂)
    (y' : Y) : ∑ y, twoUseOutput W j₁ j₂ (y,y') = outputLaw W p₁ p₂ y' := by
  simp only [twoUseOutput, sum_expect', ← sum_mul, (W.stochastic _).sum_eq_one, one_mul]
  calc
    _ = expect j₁ (fun a => expect p₂ (fun b => W.transition (a.2,b) y')) :=
      congrArg (expect j₁) (funext (fun a => expect_second h₂ (fun b => W.transition (a.2,b) y')))
    _ = _ := (expect_second h₁ _).trans (expect_channel W p₁ p₂ y')

private theorem expect_prod_separable {X Z : Type*} [Fintype X] [Fintype Z]
    (p : X → ℝ) (q : Z → ℝ) (f : X → ℝ) (g : Z → ℝ) :
    expect (prodDist p q) (fun z => f z.1 * g z.2) = expect p f * expect q g := by
  simp only [InfoTheory.expect,prodDist,Fintype.sum_prod_type]
  rw [sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem twoUseOutput_product (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    twoUseOutput W (prodDist p₁ p₁) (prodDist p₂ p₂) =
      prodDist (outputLaw W p₁ p₂) (outputLaw W p₁ p₂) := by
  funext yy
  have h2 (a : X₁ × X₁) := expect_prod_separable p₂ p₂
    (fun b => W.transition (a.1,b) yy.1) (fun b => W.transition (a.2,b) yy.2)
  unfold twoUseOutput
  simp_rw [h2]
  rw [expect_prod_separable p₁ p₁ (fun a => expect p₂ (fun b => W.transition (a,b) yy.1))
    (fun a => expect p₂ (fun b => W.transition (a,b) yy.2))]
  simp [expect_channel,prodDist]

end
end DMMAC
