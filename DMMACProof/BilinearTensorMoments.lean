import DMMACProof.ProductVariance

/-! Tensor moments for the bilinear-form approximation in Appendix C. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section

variable {D M : Type*} [Fintype D] [Fintype M]

/-- Moment tensor indexed by ordered tuples of coordinates. -/
def tensorMoment (p : M → ℝ) (Z : M → D → ℝ) (k : ℕ) (i : Fin k → D) : ℝ :=
  expect p (fun m => ∏ r, Z m (i r))

private theorem expect_prod_separable' (p : M → ℝ) (f g : M → ℝ) :
    expect (prodDist p p) (fun z => f z.1 * g z.2) = expect p f * expect p g := by
  rw [expect_prod_fst]
  simp_rw [expect_const_mul]
  simp only [expect,sum_mul]
  apply sum_congr rfl
  intro m _
  ring

/-- The squared norm of the moment tensor is the moment of the inner product
with an independent copy. This identity holds at every integer order. -/
theorem tensorMoment_normSq (p : M → ℝ) (Z : M → D → ℝ) (k : ℕ) :
    (∑ i : Fin k → D, (tensorMoment p Z k i)^2) =
      expect (prodDist p p) (fun z => (∑ d, Z z.1 d * Z z.2 d)^k) := by
  have hpow (z : M × M) :
      (∑ d, Z z.1 d * Z z.2 d)^k =
        ∑ i : Fin k → D, (∏ r, Z z.1 (i r))*(∏ r, Z z.2 (i r)) := by
    have hprod : (∑ d, Z z.1 d * Z z.2 d)^k = ∏ _r : Fin k, ∑ d, Z z.1 d * Z z.2 d := by simp
    rw [hprod]
    conv_rhs =>
      arg 2
      ext i
      rw [← prod_mul_distrib]
    exact Fintype.prod_sum (fun (_ : Fin k) (d : D) => Z z.1 d*Z z.2 d)
  simp_rw [hpow]
  rw [expect_sum]
  apply sum_congr rfl
  intro i _
  let f := fun m => ∏ r, Z m (i r)
  change (expect p f)^2 = expect (prodDist p p) (fun z => f z.1*f z.2)
  rw [expect_prod_separable' p f f,pow_two]

end
end DMMAC
