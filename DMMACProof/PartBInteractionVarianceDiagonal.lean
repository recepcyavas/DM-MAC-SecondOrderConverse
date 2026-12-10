import DMMACProof.PartBInteractionVariance
import DMMACProof.NoiseInteractionDispersion
import DMMACProof.PartCReferenceShift

/-! The diagonal interaction term and the cost of replacing the cell marginals. -/

namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- The covariance of the indicator of a draw from a finite distribution. -/
def categoricalCovariance (p : X → ℝ) (a : X × X) : ℝ :=
  (if a.1=a.2 then p a.1 else 0)-p a.1*p a.2

private theorem categoricalCovariance_abs_le (p : X → ℝ) (hp : IsPMF p) (a : X × X) :
    |categoricalCovariance p a| ≤ 1 := by
  have hp' : 0 ≤ p a.1 * p a.2 := mul_nonneg (hp.nonneg _) (hp.nonneg _)
  have hq : p a.1*p a.2 ≤ 1 := by
    simpa using mul_le_mul (hp.le_one a.1) (hp.le_one a.2) (hp.nonneg a.2) zero_le_one
  unfold categoricalCovariance
  by_cases he : a.1 = a.2 <;> simp only [he,ite_true,ite_false,abs_le] <;>
    constructor <;> nlinarith [hp.nonneg a.1,hp.nonneg a.2,hp.le_one a.1,hp.le_one a.2,sq_nonneg (p a.2)]

private theorem pmf_entry_distance_le (p q : X → ℝ) (a : X) :
    |p a-q a| ≤ pmfL2Distance p q := by
  unfold pmfL2Distance
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (fun x _ => sq_nonneg (p x-q x)) (mem_univ a)

private theorem categoricalCovariance_difference (p q : X → ℝ) (hp : IsPMF p) (hq : IsPMF q)
    (a : X × X) :
    |categoricalCovariance p a-categoricalCovariance q a| ≤ 3*pmfL2Distance p q := by
  let d := pmfL2Distance p q
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hx := pmf_entry_distance_le p q a.1
  have hy := pmf_entry_distance_le p q a.2
  have hprod : |p a.1*p a.2-q a.1*q a.2| ≤ d+d := by
    rw [show p a.1*p a.2-q a.1*q a.2 =
      (p a.1-q a.1)*p a.2+q a.1*(p a.2-q a.2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (hp.nonneg _),abs_of_nonneg (hq.nonneg _)]
    refine add_le_add ?_ ?_
    · exact (mul_le_of_le_one_right (abs_nonneg _) (hp.le_one _)).trans hx
    · exact (mul_le_of_le_one_left (abs_nonneg _) (hq.le_one _)).trans hy
  let x := if a.1=a.2 then p a.1 else 0
  let y := if a.1=a.2 then q a.1 else 0
  have hdiag : |x-y| ≤ d := by
    by_cases h : a.1=a.2
    · simpa [x,y,h,d] using hx
    · simpa [x,y,h] using hd
  change |(x-p a.1*p a.2)-(y-q a.1*q a.2)| ≤ 3*d
  rw [show (x-p a.1*p a.2)-(y-q a.1*q a.2) = (x-y)-(p a.1*p a.2-q a.1*q a.2) by ring]
  exact (abs_sub _ _).trans (by linarith only [hdiag,hprod])

/-- The covariance contribution of one time position. -/
def interactionOneUseTerm (H : X → Z → ℝ) (p : X → ℝ) (q : Z → ℝ) : ℝ :=
  ∑ a : X × X, ∑ b : Z × Z, (H a.1 b.1 * H a.2 b.2) *
    (categoricalCovariance p a * categoricalCovariance q b)

theorem interactionOneUseTerm_abs_le (H : X → Z → ℝ)
    {p : X → ℝ} {q : Z → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    {b : ℝ} (hb : 0 ≤ b) (hH : ∀ x y, |H x y| ≤ b) :
    |interactionOneUseTerm H p q| ≤
      b^2*(Fintype.card (X × X):ℝ)*(Fintype.card (Z × Z):ℝ) := by
  unfold interactionOneUseTerm
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : X × X, ∑ _z : Z × Z, b^2 := by
      apply sum_le_sum
      intro a _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro z _
      simp only [abs_mul]
      refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_).trans ?_
      · exact (mul_le_mul (categoricalCovariance_abs_le p hp a) (categoricalCovariance_abs_le q hq z)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · rw [pow_two]
        exact mul_le_mul (hH _ _) (hH _ _) (abs_nonneg _) hb
    _ = _ := by simp; ring

/-- Replacing the cell's diagonal blocks by the retained one-letter blocks
costs only the distances between the two pairs of marginals. -/
theorem interactionOneUseTerm_difference (H : X → Z → ℝ)
    {p p' : X → ℝ} {q q' : Z → ℝ} (hp : IsPMF p) (hp' : IsPMF p')
    (hq : IsPMF q) (hq' : IsPMF q') {b : ℝ} (hb : 0 ≤ b)
    (hH : ∀ x y, |H x y| ≤ b) :
    |interactionOneUseTerm H p q-interactionOneUseTerm H p' q'| ≤
      (3*b^2*(Fintype.card (X × X):ℝ)*(Fintype.card (Z × Z):ℝ)) *
        (pmfL2Distance p p' + pmfL2Distance q q') := by
  let d₁ := pmfL2Distance p p'
  let d₂ := pmfL2Distance q q'
  have Hbound (a : X × X) (z : Z × Z) :
      |(H a.1 z.1*H a.2 z.2)*(categoricalCovariance p a*categoricalCovariance q z) -
        (H a.1 z.1*H a.2 z.2)*(categoricalCovariance p' a*categoricalCovariance q' z)| ≤
        b^2* (3*d₁+3*d₂) := by
    let x := categoricalCovariance p a
    let x' := categoricalCovariance p' a
    let y := categoricalCovariance q z
    let y' := categoricalCovariance q' z
    have hxy : |x*y-x'*y'| ≤ 3*d₁+3*d₂ := by
      rw [show x*y-x'*y'=(x-x')*y+x'*(y-y') by ring]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul]
      exact add_le_add
        ((mul_le_of_le_one_right (abs_nonneg _) (categoricalCovariance_abs_le q hq z)).trans
          (categoricalCovariance_difference p p' hp hp' a))
        ((mul_le_of_le_one_left (abs_nonneg _) (categoricalCovariance_abs_le p' hp' a)).trans
          (categoricalCovariance_difference q q' hq hq' z))
    change |(H a.1 z.1*H a.2 z.2)*(x*y)-(H a.1 z.1*H a.2 z.2)*(x'*y')| ≤ _
    rw [← mul_sub,abs_mul,abs_mul]
    exact mul_le_mul (by rw [pow_two]; exact mul_le_mul (hH _ _) (hH _ _) (abs_nonneg _) hb)
      hxy (abs_nonneg _) (sq_nonneg _)
  unfold interactionOneUseTerm
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : X × X, ∑ _z : Z × Z, b^2*(3*d₁+3*d₂) := by
      apply sum_le_sum
      intro a _
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => Hbound a z)
    _ = _ := by simp [d₁,d₂]; ring

variable {M : Type*} [Fintype M] {n : ℕ}

theorem interactionCellBlock_diagonal (J : Finset M) (x : M → Fin n → X)
    (t : Fin n) :
    interactionCellBlock J x (t,t) = categoricalCovariance (cellSymbolPMF J x t) := by
  funext a
  rcases a with ⟨u,v⟩
  unfold interactionCellBlock categoricalCovariance pairResidual
  rw [cellInputPair_first,cellInputPair_second]
  change cellInputPair J x t t (u,v)-cellSymbolPMF J x t u*cellSymbolPMF J x t v =
    (if u=v then cellSymbolPMF J x t u else 0)-cellSymbolPMF J x t u*cellSymbolPMF J x t v
  congr 1
  by_cases huv : u=v
  · subst v
    rw [if_pos rfl,← dist_cellUniform_symbol J x t]
    simp [cellInputPair,InfoTheory.dist]
  · rw [if_neg huv]
    unfold cellInputPair InfoTheory.dist
    apply sum_eq_zero
    intro m _
    rw [if_neg]
    exact fun h => huv ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))

private theorem categoricalCovariance_eq_expect {p : X → ℝ} (hp : IsPMF p) (a b : X) :
    expect p (fun x =>
      ((if x=a then 1 else 0)-p a)*((if x=b then 1 else 0)-p b)) =
      categoricalCovariance p (a,b) := by
  let f (x : X) : ℝ := if x=a then 1 else 0
  let g (x : X) : ℝ := if x=b then 1 else 0
  have he (x : X) : (f x-p a)*(g x-p b) = f x*g x-p a*g x-p b*f x+p a*p b := by ring
  change expect p (fun x => (f x-p a)*(g x-p b)) = _
  simp_rw [he,expect_add,expect_sub,expect_const_mul,expect_const hp]
  have hf : expect p f = p a := by simp [expect,f,ite_mul]
  have hg : expect p g = p b := by simp [expect,g,ite_mul]
  have hfg : expect p (fun x => f x*g x) = (if a=b then p a else 0) := by
    by_cases h : a=b
    · subst b; simp [expect,f,g,ite_mul,mul_ite]
    · rw [if_neg h]
      unfold expect
      apply sum_eq_zero
      intro x _
      by_cases hx : x=a
      · subst x; simp [f,g,h]
      · simp [f,hx]
  rw [hf,hg,hfg]
  unfold categoricalCovariance
  ring

private theorem centered_indicator_inner (p : X → ℝ) (f : X → ℝ) (a : X) :
    (∑ x, f x*((if a=x then 1 else 0)-p x)) = f a-expect p f := by
  simp [expect,mul_sub,mul_ite,sum_sub_distrib]

/-- The interaction table centered separately in the two input coordinates. -/
def centeredInteractionTable (H : X → Z → ℝ) (p : X → ℝ) (q : Z → ℝ) (a : X × Z) : ℝ :=
  H a.1 a.2 - expect q (H a.1) - expect p (fun x => H x a.2) +
    expect (prodDist p q) (fun z => H z.1 z.2)

private theorem centeredInteractionTable_eq (H : X → Z → ℝ) (p : X → ℝ) (q : Z → ℝ)
    (a : X × Z) :
    (∑ x, ∑ y, H x y * (((if a.1=x then 1 else 0)-p x)*((if a.2=y then 1 else 0)-q y))) =
      centeredInteractionTable H p q a := by
  let u (x : X) := (if a.1=x then (1:ℝ) else 0)-p x
  let v (y : Z) := (if a.2=y then (1:ℝ) else 0)-q y
  have he (x : X) : ∑ y, H x y*(u x*v y) = (H x a.2-expect q (H x))*u x := by
    rw [← centered_indicator_inner q (H x) a.2, sum_mul]
    apply sum_congr rfl
    intro y _
    dsimp [v]
    ring
  change (∑ x, ∑ y, H x y*(u x*v y)) = _
  rw [show (∑ x, ∑ y, H x y*(u x*v y)) =
    ∑ x, (H x a.2-expect q (H x))*u x from sum_congr rfl (fun x _ => he x)]
  change (∑ x, (H x a.2-expect q (H x))*((if a.1=x then 1 else 0)-p x)) = _
  rw [centered_indicator_inner]
  unfold centeredInteractionTable
  rw [expect_sub,expect_prod_fst]
  ring

theorem interactionOneUseTerm_eq_mean_sq (H : X → Z → ℝ) {p : X → ℝ} {q : Z → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) :
    interactionOneUseTerm H p q = expect (prodDist p q) (fun z => (centeredInteractionTable H p q z)^2) := by
  simp_rw [← centeredInteractionTable_eq]
  have h := bilinear_secondMoment p q (Matrix.of H)
    (fun a x => (if a=x then (1:ℝ) else 0)-p x) (fun b y => (if b=y then (1:ℝ) else 0)-q y)
  simp only [Matrix.of_apply,Fintype.sum_prod_type] at h
  rw [h]
  simp only [categoricalCovariance_eq_expect hp,categoricalCovariance_eq_expect hq]
  let V (z : (X × X) × (Z × Z)) :=
    (H z.1.1 z.2.1 * H z.1.2 z.2.2) *
      (categoricalCovariance p z.1 * categoricalCovariance q z.2)
  change (∑ a : X × X, ∑ z : Z × Z, V (a,z)) = _
  rw [← Fintype.sum_prod_type (fun z : (X × X) × (Z × Z) => V z)]
  let U (z : (X × Z) × (X × Z)) := V ((z.1.1,z.2.1),(z.1.2,z.2.2))
  have hu : (∑ z : (X × Z) × (X × Z), U z) =
      ∑ a : X, ∑ b : Z, ∑ a' : X, ∑ b' : Z, V ((a,a'),(b,b')) := by
    simp only [Fintype.sum_prod_type,U]
  rw [← hu]
  refine Fintype.sum_equiv (Equiv.prodProdProdComm X X Z Z) _ _ ?_
  rintro ⟨⟨a,a'⟩,⟨b,b'⟩⟩
  rfl

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {M₁ M₂ : ℕ}

/-- The projection of the interaction covariance onto a prescribed direction. -/
def interactionDirectionalDispersion (W : Channel X₁ X₂ Y) (p : X₁ → ℝ) (q : X₂ → ℝ)
    (u : Fin 2 → ℝ) : ℝ :=
  dotProduct u ((interactionDispersion W p q (infoDensity W p q)).mulVec u)

private def projectedChannelMean (W : Channel X₁ X₂ Y)
    (f : MACObservation X₁ X₂ Y → Fin 2 → ℝ) (u : Fin 2 → ℝ) (a : X₁) (b : X₂) : ℝ :=
  ∑ k, u k*expect (W.transition (a,b)) (fun y => f ((a,b),y) k)

private theorem projected_interactionResidual (W : Channel X₁ X₂ Y)
    (p : X₁ → ℝ) (q : X₂ → ℝ) (f : MACObservation X₁ X₂ Y → Fin 2 → ℝ)
    (u : Fin 2 → ℝ) (z : X₁ × X₂) :
    (∑ k, u k*interactionResidual W p q f z k) =
      centeredInteractionTable (projectedChannelMean W f u) p q z := by
  unfold interactionResidual centeredInteractionTable meanGivenFirst meanGivenSecond projectedChannelMean
  simp only [macJoint,finite_joint_expect]
  simp_rw [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,expect_sum,expect_const_mul]

private theorem projected_interactionDispersion_eq (W : Channel X₁ X₂ Y)
    (p : X₁ → ℝ) (q : X₂ → ℝ) (f : MACObservation X₁ X₂ Y → Fin 2 → ℝ)
    (u : Fin 2 → ℝ) :
    expect (prodDist p q) (fun z => (∑ k, u k*interactionResidual W p q f z k)^2) =
      dotProduct u ((interactionDispersion W p q f).mulVec u) := by
  unfold dotProduct Matrix.mulVec interactionDispersion
  simp only [Matrix.of_apply,dotProduct]
  simp_rw [pow_two,sum_mul_sum,expect_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold expect
  simp only [sum_mul,mul_sum]
  apply sum_congr rfl
  intro x _
  ring

theorem interactionDirectionalDispersion_nonneg (W : Channel X₁ X₂ Y)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hp : IsPMF p) (hq : IsPMF q) (u : Fin 2 → ℝ) :
    0 ≤ interactionDirectionalDispersion W p q u := by
  unfold interactionDirectionalDispersion
  rw [← projected_interactionDispersion_eq]
  exact expect_nonneg (hp.prodDist hq).nonneg (fun _ => sq_nonneg _)

theorem interactionDirectionalDispersion_eq_oneUse (W : Channel X₁ X₂ Y)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hp : IsPMF p) (hq : IsPMF q) (u : Fin 2 → ℝ) :
    interactionDirectionalDispersion W p q u =
      interactionOneUseTerm (projectedChannelMean W (infoDensity W p q) u) p q := by
  unfold interactionDirectionalDispersion
  rw [← projected_interactionDispersion_eq,interactionOneUseTerm_eq_mean_sq _ hp hq]
  simp_rw [projected_interactionResidual]

theorem retained_interactionOneUseTerm_eq_dispersion (W : Channel X₁ X₂ Y)
    (c : Code X₁ X₂ Y n M₁ M₂) (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (hA : A.Nonempty) (hB : B.Nonempty) (u : Fin 2 → ℝ) (t : Fin n) :
    interactionOneUseTerm (partBInteractionTable W c A B u t)
      (rectInput₁ c A t) (rectInput₂ c B t) =
        interactionDirectionalDispersion W (rectInput₁ c A t) (rectInput₂ c B t) u := by
  rw [interactionDirectionalDispersion_eq_oneUse W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)]
  rfl

/-- Common bound on the projected conditional mean table for all probability marginals. -/
def interactionTableBound (W : Channel X₁ X₂ Y) (u : Fin 2 → ℝ) : ℝ :=
  densityLogBound W * (∑ k, |u k|)

theorem interactionTableBound_nonneg (W : Channel X₁ X₂ Y)
    (hW : ∀ x y, 0 < W.transition x y) (u : Fin 2 → ℝ) :
    0 ≤ interactionTableBound W u :=
  mul_nonneg (densityLogBound_nonneg W hW) (sum_nonneg (fun _ _ => abs_nonneg _))

private theorem projectedChannelMean_abs_le (W : Channel X₁ X₂ Y)
    (hW : ∀ x y, 0 < W.transition x y) {p : X₁ → ℝ} {q : X₂ → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (u : Fin 2 → ℝ) (a : X₁) (b : X₂) :
    |projectedChannelMean W (infoDensity W p q) u a b| ≤ interactionTableBound W u := by
  have hD (k : Fin 2) : |expect (W.transition (a,b))
      (fun y => infoDensity W p q ((a,b),y) k)| ≤ densityLogBound W := by
    have h := W.stochastic (a,b)
    have hval (y : Y) := infoDensity_abs_le W hW hp hq ((a,b),y) k
    apply abs_le.2
    constructor
    · rw [← expect_const h (-(densityLogBound W))]
      exact expect_mono h.nonneg (fun y => (abs_le.1 (hval y)).1)
    · rw [← expect_const h (densityLogBound W)]
      exact expect_mono h.nonneg (fun y => (abs_le.1 (hval y)).2)
  unfold projectedChannelMean interactionTableBound
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  exact sum_le_sum (fun k _ => by
    rw [abs_mul,mul_comm (densityLogBound W)]
    exact mul_le_mul_of_nonneg_left (hD k) (abs_nonneg _))

theorem partBInteractionTable_abs_le (W : Channel X₁ X₂ Y)
    (hW : ∀ x y, 0 < W.transition x y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (u : Fin 2 → ℝ) (t : Fin n) (a : X₁) (b : X₂) :
    |partBInteractionTable W c A B u t a b| ≤ interactionTableBound W u :=
  projectedChannelMean_abs_le W hW (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t) u a b

theorem interactionDirectionalDispersion_abs_le (W : Channel X₁ X₂ Y)
    (hW : ∀ x y, 0 < W.transition x y) {p : X₁ → ℝ} {q : X₂ → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (u : Fin 2 → ℝ) :
    |interactionDirectionalDispersion W p q u| ≤
      (interactionTableBound W u)^2*(Fintype.card (X₁ × X₁):ℝ)*(Fintype.card (X₂ × X₂):ℝ) := by
  rw [interactionDirectionalDispersion_eq_oneUse W hp hq u]
  exact interactionOneUseTerm_abs_le _ hp hq (interactionTableBound_nonneg W hW u)
    (projectedChannelMean_abs_le W hW hp hq u)


end
end DMMAC
