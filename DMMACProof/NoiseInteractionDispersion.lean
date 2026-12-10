import DMMACProof.Dispersion
import DMMACProof.MemorylessMoments

/-! The one-use decomposition of dispersion in (109)–(110). -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

def noiseDispersion (W : Channel X₁ X₂ Y) (p : X₁ → ℝ) (q : X₂ → ℝ)
    (f : MACObservation X₁ X₂ Y → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => expect (prodDist p q) (fun a =>
    finiteCovariance (W.transition a) (fun y => f (a,y)) i j)

def interactionResidual (W : Channel X₁ X₂ Y) (p : X₁ → ℝ) (q : X₂ → ℝ)
    (f : MACObservation X₁ X₂ Y → Fin 2 → ℝ) (a : X₁ × X₂) (k : Fin 2) : ℝ :=
  expect (W.transition a) (fun y => f (a,y) k) -
    meanGivenFirst W q (fun z => f z k) a.1 -
    meanGivenSecond W p (fun z => f z k) a.2 +
    expect (macJoint p q W.transition) (fun z => f z k)

def interactionDispersion (W : Channel X₁ X₂ Y) (p : X₁ → ℝ) (q : X₂ → ℝ)
    (f : MACObservation X₁ X₂ Y → Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => expect (prodDist p q) (fun a =>
    interactionResidual W p q f a i * interactionResidual W p q f a j)

private theorem expect_translated_pair {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsPMF p)
    (f g : Ω → ℝ) (a b : ℝ) :
    expect p (fun x => (f x-a)*(g x-b)) =
      (expect p (fun x => f x*g x)-expect p f*expect p g) +
        (expect p f-a)*(expect p g-b) := by
  have he : (fun x => (f x-a)*(g x-b)) = fun x => f x*g x-b*f x-a*g x+a*b := by
    funext x
    ring
  rw [he,expect_add,expect_sub,expect_sub,expect_const_mul,expect_const_mul,expect_const hp]
  ring

/-- Conditional channel noise and the centered input interaction add to the
constant-composition dispersion, including for singular covariance matrices. -/
theorem ccDispersion_eq_noise_add_interaction (W : Channel X₁ X₂ Y) {p : X₁ → ℝ} {q : X₂ → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (f : MACObservation X₁ X₂ Y → Fin 2 → ℝ) :
    ccDispersion W p q f = noiseDispersion W p q f + interactionDispersion W p q f := by
  rw [ccDispersion_eq_residual W hp hq f]
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,
    Matrix.add_apply,noiseDispersion,interactionDispersion,Matrix.of_apply]
  have he : (∑ z, macJoint p q W.transition z * (ccResidual W p q f z i * ccResidual W p q f z j)) =
      expect (macJoint p q W.transition) (fun z => ccResidual W p q f z i * ccResidual W p q f z j) := by
    unfold expect
    apply sum_congr rfl
    intro z _
    rw [mul_comm]
  rw [he]
  change expect (jointOf (prodDist p q) W.transition)
    (fun z => ccResidual W p q f z i * ccResidual W p q f z j) = _
  rw [finite_joint_expect,← expect_add]
  apply congrArg (expect (prodDist p q))
  funext a
  let d (k : Fin 2) := meanGivenFirst W q (fun z => f z k) a.1 +
    meanGivenSecond W p (fun z => f z k) a.2 -
    expect (macJoint p q W.transition) (fun z => f z k)
  have h (k : Fin 2) (y : Y) : ccResidual W p q f (a,y) k = f (a,y) k-d k := by
    unfold ccResidual d
    ring
  have hg (k : Fin 2) : interactionResidual W p q f a k =
      expect (W.transition a) (fun y => f (a,y) k)-d k := by
    unfold interactionResidual d
    ring
  simp_rw [h,hg]
  exact expect_translated_pair (W.stochastic a) _ _ _ _

end
end DMMAC
