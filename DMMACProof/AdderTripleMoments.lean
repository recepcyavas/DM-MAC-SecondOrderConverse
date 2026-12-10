import DMMACProof.ProductVariance
import DMMACProof.GeneralizedAdder

/-! Exact pair and triple moments for the two cell-dependent adder readouts. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect

noncomputable section

variable {M N I : Type*} [Fintype M] [Fintype N]

private def separateProduct (f : M → ℝ) (g : N → ℝ) (z : M × N) : ℝ :=
  f z.1 * g z.2

private theorem adder_expect_mul (p : M → ℝ) (q : N → ℝ) (f : M → ℝ) (g : N → ℝ) :
    expect (prodDist p q) (separateProduct f g) = expect p f*expect q g := by
  unfold separateProduct
  rw [expect_prod_fst]
  simp_rw [expect_const_mul]
  unfold expect
  rw [sum_mul]
  apply sum_congr rfl
  intro m _
  ring

/-- One entry of the covariance matrix of a centered scalar codeword. -/
def centeredScalarCov (p : M → ℝ) (X : M → I → ℝ) (i s : I) : ℝ :=
  expect p (fun m => X m i * X m s)

/-- Conditional mean of the first readout with its cell mean removed. -/
def adderCenteredReadout₁ (x z d : ℝ) : ℝ := x*z+d*x

/-- Conditional mean of the second readout with its cell mean removed. -/
def adderCenteredReadout₂ (x z d : ℝ) : ℝ := x*z-d*z

/-- Equation (readout1), expressed for bits and arbitrary cell means. -/
theorem adder_readout₁_value (x z a b : ℝ) :
    x*z - a*(x+z) = adderCenteredReadout₁ (x-a) (z-b) (b-a) - a^2 := by
  unfold adderCenteredReadout₁
  ring

/-- Equation (readout2), expressed for bits and arbitrary cell means. -/
theorem adder_readout₂_value (x z a b : ℝ) :
    x*z - b*(x+z) = adderCenteredReadout₂ (x-a) (z-b) (b-a) - b^2 := by
  unfold adderCenteredReadout₂
  ring

/-- Covariance of the two readouts at separate positions after conditioning
on the independent input codewords. -/
theorem adder_readout_pair_product (p : M → ℝ) (q : N → ℝ)
    (X : M → I → ℝ) (Z : N → I → ℝ) (d e : ℝ) (i s : I)
    (hX : ∀ k, expect p (fun m => X m k) = 0)
    (hZ : ∀ k, expect q (fun m => Z m k) = 0) :
    expect (prodDist p q) (fun z =>
      adderCenteredReadout₁ (X z.1 i) (Z z.2 i) d *
      adderCenteredReadout₂ (X z.1 s) (Z z.2 s) e) =
      centeredScalarCov p X i s * centeredScalarCov q Z i s := by
  have he : (fun z : M × N =>
      adderCenteredReadout₁ (X z.1 i) (Z z.2 i) d *
      adderCenteredReadout₂ (X z.1 s) (Z z.2 s) e) =
    fun z => separateProduct (fun x => X x i*X x s) (fun y => Z y i*Z y s) z -
      e*separateProduct (fun x => X x i) (fun y => Z y i*Z y s) z +
      d*separateProduct (fun x => X x i*X x s) (fun y => Z y s) z -
      (d*e)*separateProduct (fun x => X x i) (fun y => Z y s) z := by
    funext z
    unfold adderCenteredReadout₁ adderCenteredReadout₂ separateProduct
    ring
  rw [he]
  simp only [expect_sub,expect_add,expect_const_mul,adder_expect_mul,hX,hZ]
  simp [centeredScalarCov]

/-- Covariance with the sum readout, corresponding to (omega_cov2). -/
theorem adder_readout_pair_offset (p : M → ℝ) {q : N → ℝ} (hq : IsPMF q)
    (X : M → I → ℝ) (Z : N → I → ℝ) (d : ℝ) (i s : I)
    (hX : ∀ k, expect p (fun m => X m k) = 0)
    (hZ : ∀ k, expect q (fun m => Z m k) = 0) :
    expect (prodDist p q) (fun z =>
      adderCenteredReadout₁ (X z.1 i) (Z z.2 i) d * (X z.1 s + Z z.2 s)) =
      d * centeredScalarCov p X i s := by
  have he : (fun z : M × N =>
      adderCenteredReadout₁ (X z.1 i) (Z z.2 i) d * (X z.1 s + Z z.2 s)) =
    fun z => separateProduct (fun x => X x i*X x s) (fun y => Z y i) z +
      separateProduct (fun x => X x i) (fun y => Z y i*Z y s) z +
      d*separateProduct (fun x => X x i*X x s) (fun _ => 1) z +
      d*separateProduct (fun x => X x i) (fun y => Z y s) z := by
    funext z
    unfold adderCenteredReadout₁ separateProduct
    ring
  rw [he]
  simp_rw [expect_add,expect_const_mul,adder_expect_mul,hX,hZ,expect_const hq]
  simp [centeredScalarCov]

set_option maxHeartbeats 1200000 in
/-- The triple expectation after the independent channel outputs have been
replaced by their conditional means, as in (triple_mean). -/
theorem adder_readout_triple_mean {p : M → ℝ} {q : N → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (X : M → I → ℝ) (Z : N → I → ℝ) (d θ : ℝ) (i s t : I)
    (hX : ∀ k, expect p (fun m => X m k) = 0)
    (hZ : ∀ k, expect q (fun m => Z m k) = 0) :
    expect (prodDist p q) (fun z =>
      (adderCenteredReadout₁ (X z.1 i) (Z z.2 i) d + θ) *
        (X z.1 s+Z z.2 s) * (X z.1 t+Z z.2 t)) =
      centeredScalarCov p X i s*centeredScalarCov q Z i t +
      centeredScalarCov p X i t*centeredScalarCov q Z i s +
      d*expect p (fun m => X m i*X m s*X m t) +
      θ*(centeredScalarCov p X s t+centeredScalarCov q Z s t) := by
  have he : (fun z : M × N =>
    (adderCenteredReadout₁ (X z.1 i) (Z z.2 i) d + θ) *
      (X z.1 s+Z z.2 s) * (X z.1 t+Z z.2 t)) =
    fun z =>
       separateProduct (fun x => X x i*X x s*X x t) (fun y => Z y i) z +
       separateProduct (fun x => X x i*X x s) (fun y => Z y i*Z y t) z +
       separateProduct (fun x => X x i*X x t) (fun y => Z y i*Z y s) z +
       separateProduct (fun x => X x i) (fun y => Z y i*Z y s*Z y t) z +
       d*separateProduct (fun x => X x i*X x s*X x t) (fun _ => 1) z +
       d*separateProduct (fun x => X x i*X x s) (fun y => Z y t) z +
       d*separateProduct (fun x => X x i*X x t) (fun y => Z y s) z +
       d*separateProduct (fun x => X x i) (fun y => Z y s*Z y t) z +
       θ*separateProduct (fun x => X x s*X x t) (fun _ => 1) z +
       θ*separateProduct (fun x => X x s) (fun y => Z y t) z +
       θ*separateProduct (fun x => X x t) (fun y => Z y s) z +
       θ*separateProduct (fun _ => 1) (fun y => Z y s*Z y t) z := by
    funext z
    unfold adderCenteredReadout₁ separateProduct
    ring
  rw [he]
  simp_rw [expect_add,expect_const_mul,adder_expect_mul,hX,hZ,expect_const hp,expect_const hq]
  simp [centeredScalarCov,mul_add,add_assoc]

end
end DMMAC
