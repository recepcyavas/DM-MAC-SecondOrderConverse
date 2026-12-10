import DMMACProof.Achievability
import DMMACProof.MemorylessMoments
import DMMACProof.ProductVariance

/-! Finite scalar variance identities for the paired-channel example. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Total variance for a finite law followed by a finite channel. -/
theorem variance_jointOf {p : A → ℝ} {K : A → B → ℝ}
    (hp : IsPMF p) (hK : IsChannel K) (f : A × B → ℝ) :
    variance (jointOf p K) f =
      expect p (fun a => variance (K a) (fun b => f (a,b))) +
        variance p (fun a => expect (K a) (fun b => f (a,b))) := by
  simp_rw [variance_eq (jointOf_isPMF hp hK), variance_eq (hK _), variance_eq hp,
    finite_joint_expect, expect_sub]
  ring

/-- The variance of a sum of two independent quantities. -/
theorem variance_add_independent {p : A → ℝ} {q : B → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (f : A → ℝ) (g : B → ℝ) :
    variance (prodDist p q) (fun z => f z.1 + g z.2) = variance p f + variance q g := by
  have hmean : expect (prodDist p q) (fun z => f z.1 + g z.2) = expect p f + expect q g := by
    rw [expect_add, expect_prod_fst p q (fun z => f z.1),
      expect_prod_snd p q (fun z => g z.2)]
    simp only [expect_const hp, expect_const hq]
  have hproduct : expect (prodDist p q) (fun z => f z.1 * g z.2) = expect p f * expect q g := by
    rw [expect_prod_fst]
    simp_rw [expect_const_mul]
    rw [show (fun a => f a * expect q g) = (fun a => expect q g * f a) by
      funext a; rw [mul_comm]]
    rw [expect_const_mul, mul_comm]
  have hsquares :
      expect (prodDist p q) (fun z => (f z.1 + g z.2)^2) =
        expect p (fun a => (f a)^2) + expect q (fun b => (g b)^2) +
          2*(expect p f * expect q g) := by
    rw [show (fun z : A × B => (f z.1 + g z.2)^2) =
        (fun z : A × B => (f z.1)^2 + (g z.2)^2 + 2*(f z.1*g z.2)) by
      funext z; ring]
    rw [expect_add, expect_add, expect_const_mul, hproduct,
      expect_prod_fst p q (fun z => (f z.1)^2), expect_prod_snd p q (fun z => (g z.2)^2)]
    simp only [expect_const hp, expect_const hq]
  rw [variance_eq (hp.prodDist hq), variance_eq hp, variance_eq hq, hmean, hsquares]
  ring

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- When both one-user conditional means are constant, neither
constant-composition correction contributes to the sum dispersion. -/
theorem dispersion_sum_eq_variance_of_constant_means
    (W : Channel X₁ X₂ Y) {p : X₁ → ℝ} {q : X₂ → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (a b : ℝ)
    (hfirst : ∀ x, meanGivenFirst W q (fun z => infoDensity W p q z 1) x = a)
    (hsecond : ∀ x, meanGivenSecond W p (fun z => infoDensity W p q z 1) x = b) :
    dispersion W p q 1 1 =
      variance (macJoint p q W.transition) (fun z => infoDensity W p q z 1) := by
  rw [variance_eq (macJoint_isPMF hp hq W.stochastic)]
  simp only [dispersion, ccDispersion, Matrix.sub_apply, finiteCovariance, Matrix.of_apply,
    hfirst, hsecond, expect_const hp, expect_const hq]
  ring

end
end DMMAC
