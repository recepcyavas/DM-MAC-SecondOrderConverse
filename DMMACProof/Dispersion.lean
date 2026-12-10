import DMMACProof.Model
import InfoTheoryLib.Network.MACRegion

/-! The two conditional-mean corrections in the constant-composition dispersion. -/

namespace DMMAC

open InfoTheory
open Finset hiding expect
open scoped BigOperators

noncomputable section

variable {Ω X₁ X₂ Y : Type*} [Fintype Ω] [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- One channel use, with the two input symbols paired as in InfoTheory.macJoint. -/
abbrev MACObservation (X₁ X₂ Y : Type*) := (X₁ × X₂) × Y

/-- The conditional mean given the first user's symbol, using the channel row even at
input symbols of zero probability. Such rows receive zero weight in covariances. -/
def meanGivenFirst (W : Channel X₁ X₂ Y) (p₂ : X₂ → ℝ) (f : MACObservation X₁ X₂ Y → ℝ) (a : X₁) : ℝ :=
  expect p₂ fun b => expect (W.transition (a,b)) fun y => f ((a,b),y)

/-- The corresponding conditional mean given the second user's symbol. -/
def meanGivenSecond (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (f : MACObservation X₁ X₂ Y → ℝ) (b : X₂) : ℝ :=
  expect p₁ fun a => expect (W.transition (a,b)) fun y => f ((a,b),y)

/-- The covariance of a vector under a finite pmf, using its first and second moments. -/
def finiteCovariance {ι : Type*} (p : Ω → ℝ) (f : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => expect p (fun z => f z i * f z j) -
    expect p (fun z => f z i) * expect p (fun z => f z j)

/-- Equation (16), applied to an arbitrary two-component statistic. -/
def ccDispersion (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (f : MACObservation X₁ X₂ Y → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  finiteCovariance (macJoint p₁ p₂ W.transition) f -
    finiteCovariance p₁ (fun a i => meanGivenFirst W p₂ (fun z => f z i) a) -
    finiteCovariance p₂ (fun b i => meanGivenSecond W p₁ (fun z => f z i) b)

private def liftFirst (a : X₁ → ℝ) (z : MACObservation X₁ X₂ Y) : ℝ := a z.1.1
private def liftSecond (b : X₂ → ℝ) (z : MACObservation X₁ X₂ Y) : ℝ := b z.1.2

/-- Subtract both one-user means and restore the overall mean once. -/
def ccResidual (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (f : MACObservation X₁ X₂ Y → Fin 2 → ℝ) (z : MACObservation X₁ X₂ Y) (i : Fin 2) : ℝ :=
  f z i - meanGivenFirst W p₂ (fun t => f t i) z.1.1 -
    meanGivenSecond W p₁ (fun t => f t i) z.1.2 + expect (macJoint p₁ p₂ W.transition) (fun t => f t i)

private def pairing (p : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  expect p fun z => f z * g z

private theorem pairing_comm (p f g : Ω → ℝ) : pairing p f g = pairing p g f := by
  unfold pairing
  simp_rw [mul_comm (f _) (g _)]

private theorem pairing_sub_left (p f g h : Ω → ℝ) :
    pairing p (f-g) h = pairing p f h - pairing p g h := by
  simp [pairing, expect, sub_mul, sum_sub_distrib]

private theorem pairing_add_left (p f g h : Ω → ℝ) :
    pairing p (f+g) h = pairing p f h + pairing p g h := by
  simp [pairing, expect, add_mul, sum_add_distrib]

private theorem pairing_sub_right (p f g h : Ω → ℝ) :
    pairing p f (g-h) = pairing p f g - pairing p f h := by
  rw [pairing_comm, pairing_sub_left, pairing_comm p g, pairing_comm p h]

private theorem pairing_add_right (p f g h : Ω → ℝ) :
    pairing p f (g+h) = pairing p f g + pairing p f h := by
  rw [pairing_comm, pairing_add_left, pairing_comm p g, pairing_comm p h]

private theorem expect_constant {p : Ω → ℝ} (hp : IsPMF p) (c : ℝ) :
    expect p (fun _ => c) = c := by
  simp [expect, ← mul_sum, hp.sum_eq_one]

private theorem pairing_const_right (p f : Ω → ℝ) (c : ℝ) :
    pairing p f (fun _ => c) = expect p f * c := by
  unfold pairing expect
  rw [sum_mul]
  apply sum_congr rfl
  intro z _
  ring

private theorem pairing_const_left (p f : Ω → ℝ) (c : ℝ) :
    pairing p (fun _ => c) f = c * expect p f := by
  rw [pairing_comm, pairing_const_right, mul_comm]

private theorem joint_expect_first (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (f : MACObservation X₁ X₂ Y → ℝ) :
    expect (macJoint p₁ p₂ W.transition) f = expect p₁ (meanGivenFirst W p₂ f) := by
  simp only [expect, meanGivenFirst, macJoint, jointOf, prodDist, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro y _
  ring

private theorem joint_expect_second (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (f : MACObservation X₁ X₂ Y → ℝ) :
    expect (macJoint p₁ p₂ W.transition) f = expect p₂ (meanGivenSecond W p₁ f) := by
  simp only [expect, meanGivenSecond, macJoint, jointOf, prodDist, Fintype.sum_prod_type, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro y _
  ring

private theorem first_lift_first (W : Channel X₁ X₂ Y) {p₂ : X₂ → ℝ} (h₂ : IsPMF p₂)
    (a : X₁ → ℝ) : meanGivenFirst W p₂ (liftFirst a) = a := by
  funext x
  simp [meanGivenFirst, liftFirst, expect_constant (W.stochastic _), expect_constant h₂]

private theorem second_lift_second (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} (h₁ : IsPMF p₁)
    (b : X₂ → ℝ) : meanGivenSecond W p₁ (liftSecond b) = b := by
  funext x
  simp [meanGivenSecond, liftSecond, expect_constant (W.stochastic _), expect_constant h₁]

private theorem second_lift_first (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (a : X₁ → ℝ) :
    meanGivenSecond W p₁ (liftFirst a) = fun _ => expect p₁ a := by
  funext x
  simp [meanGivenSecond, liftFirst, expect_constant (W.stochastic _)]

private theorem joint_pair_first (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (f : MACObservation X₁ X₂ Y → ℝ) (a : X₁ → ℝ) :
    pairing (macJoint p₁ p₂ W.transition) f (liftFirst a) = pairing p₁ (meanGivenFirst W p₂ f) a := by
  unfold pairing
  rw [joint_expect_first]
  simp only [meanGivenFirst, liftFirst, expect, sum_mul]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro y _
  ring

private theorem joint_pair_second (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (f : MACObservation X₁ X₂ Y → ℝ) (b : X₂ → ℝ) :
    pairing (macJoint p₁ p₂ W.transition) f (liftSecond b) = pairing p₂ (meanGivenSecond W p₁ f) b := by
  unfold pairing
  rw [joint_expect_second]
  simp only [meanGivenSecond, liftSecond, expect, sum_mul]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro y _
  ring

/-- Testing against any real function of the first symbol characterizes the
first conditional mean on every atom of positive marginal probability. -/
theorem meanGivenFirst_expect_test (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (f : MACObservation X₁ X₂ Y → ℝ) (a : X₁ → ℝ) :
    expect (macJoint p₁ p₂ W.transition) (fun z => f z * a z.1.1) =
      expect p₁ (fun x => meanGivenFirst W p₂ f x * a x) :=
  joint_pair_first W p₁ p₂ f a

/-- The corresponding characterization for the second symbol. -/
theorem meanGivenSecond_expect_test (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (f : MACObservation X₁ X₂ Y → ℝ) (b : X₂ → ℝ) :
    expect (macJoint p₁ p₂ W.transition) (fun z => f z * b z.1.2) =
      expect p₂ (fun x => meanGivenSecond W p₁ f x * b x) :=
  joint_pair_second W p₁ p₂ f b

private theorem residual_pairing (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) (f g : MACObservation X₁ X₂ Y → ℝ) :
    let μ := macJoint p₁ p₂ W.transition
    let A := meanGivenFirst W p₂
    let B := meanGivenSecond W p₁
    let r (h : MACObservation X₁ X₂ Y → ℝ) := h - liftFirst (A h) - liftSecond (B h) + fun _ => expect μ h
    pairing μ (r f) (r g) =
      (pairing μ f g - expect μ f * expect μ g) -
      (pairing p₁ (A f) (A g) - expect p₁ (A f) * expect p₁ (A g)) -
      (pairing p₂ (B f) (B g) - expect p₂ (B f) * expect p₂ (B g)) := by
  intro μ A B r
  have hμ : IsPMF μ := macJoint_isPMF h₁ h₂ W.stochastic
  have e₁ (a : X₁ → ℝ) : expect μ (liftFirst a) = expect p₁ a := by
    rw [joint_expect_first, first_lift_first W h₂]
  have e₂ (b : X₂ → ℝ) : expect μ (liftSecond b) = expect p₂ b := by
    rw [joint_expect_second, second_lift_second W h₁]
  have aa (a a' : X₁ → ℝ) : pairing μ (liftFirst a) (liftFirst a') = pairing p₁ a a' := by
    rw [joint_pair_first, first_lift_first W h₂]
  have bb (b b' : X₂ → ℝ) : pairing μ (liftSecond b) (liftSecond b') = pairing p₂ b b' := by
    rw [joint_pair_second, second_lift_second W h₁]
  have ab (a : X₁ → ℝ) (b : X₂ → ℝ) :
      pairing μ (liftFirst a) (liftSecond b) = expect p₁ a * expect p₂ b := by
    rw [joint_pair_second, second_lift_first, pairing_const_left]
  have ba (a : X₁ → ℝ) (b : X₂ → ℝ) :
      pairing μ (liftSecond b) (liftFirst a) = expect p₁ a * expect p₂ b :=
    (pairing_comm _ _ _).trans (ab a b)
  have af (a : X₁ → ℝ) (h : MACObservation X₁ X₂ Y → ℝ) :
      pairing μ (liftFirst a) h = pairing p₁ a (A h) := by
    rw [pairing_comm, joint_pair_first, pairing_comm p₁]
  have bf (b : X₂ → ℝ) (h : MACObservation X₁ X₂ Y → ℝ) :
      pairing μ (liftSecond b) h = pairing p₂ b (B h) := by
    rw [pairing_comm, joint_pair_second, pairing_comm p₂]
  simp only [r, pairing_add_left, pairing_sub_left, pairing_add_right, pairing_sub_right]
  simp only [pairing_const_right, pairing_const_left, expect_constant hμ]
  simp only [aa, bb, ab, ba, e₁, e₂]
  simp only [af, bf]
  simp only [μ, A, B, joint_pair_first, joint_pair_second]
  simp only [← joint_expect_first W p₁ p₂, ← joint_expect_second W p₁ p₂]
  ring

/-- The subtractions in (16) amount to taking the second moment of the residual.
In particular, this representation needs no inverse covariance or support condition. -/
theorem ccDispersion_eq_residual (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) (f : MACObservation X₁ X₂ Y → Fin 2 → ℝ) :
    ccDispersion W p₁ p₂ f =
      ∑ z, macJoint p₁ p₂ W.transition z •
        Matrix.vecMulVec (ccResidual W p₁ p₂ f z) (ccResidual W p₁ p₂ f z) := by
  ext i j
  simp only [ccDispersion, finiteCovariance, Matrix.sub_apply, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  have h := (residual_pairing W h₁ h₂ (fun z => f z i) (fun z => f z j)).symm
  change _ = ∑ z, macJoint p₁ p₂ W.transition z * (ccResidual W p₁ p₂ f z i * ccResidual W p₁ p₂ f z j)
  refine h.trans ?_
  unfold pairing expect
  apply sum_congr rfl
  intro z _
  exact mul_comm _ _

theorem ccDispersion_posSemidef (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂) (f : MACObservation X₁ X₂ Y → Fin 2 → ℝ) :
    (ccDispersion W p₁ p₂ f).PosSemidef := by
  rw [ccDispersion_eq_residual W hp₁ hp₂]
  apply Matrix.posSemidef_sum
  intro z _
  have h : (Matrix.vecMulVec (ccResidual W p₁ p₂ f z) (ccResidual W p₁ p₂ f z)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (ccResidual W p₁ p₂ f z)
  exact h.smul ((macJoint_isPMF hp₁ hp₂ W.stochastic).nonneg z)

end
end DMMAC
