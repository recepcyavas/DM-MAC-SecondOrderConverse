import DMMACProof.ProductVariance

/-! The second moment of the two-user interaction term in (126). -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section

variable {M N I J : Type*} [Fintype M] [Fintype N] [Fintype I] [Fintype J]

private theorem expect_prod_factor (p : M → ℝ) (q : N → ℝ) (f : M → ℝ) (g : N → ℝ) :
    expect (prodDist p q) (fun z => f z.1*g z.2) = expect p f*expect q g := by
  rw [expect_prod_fst]
  simp_rw [expect_const_mul]
  unfold expect
  rw [sum_mul]
  apply sum_congr rfl
  intro m _
  ring

/-- The signed arrays may depend across coordinates within each user. Independence
of the users factors the second moment into one second moment from each user. -/
theorem bilinear_secondMoment (p : M → ℝ) (q : N → ℝ) (H : Matrix I J ℝ)
    (a : M → I → ℝ) (b : N → J → ℝ) :
    expect (prodDist p q) (fun z => (∑ u : I × J, H u.1 u.2 * (a z.1 u.1 * b z.2 u.2))^2) =
      ∑ u : I × J, ∑ v : I × J, H u.1 u.2 * H v.1 v.2 *
        (expect p (fun x => a x u.1*a x v.1) * expect q (fun y => b y u.2*b y v.2)) := by
  let f (u : I × J) (z : M × N) := H u.1 u.2 * (a z.1 u.1 * b z.2 u.2)
  change expect (prodDist p q) (fun z => (∑ u, f u z)^2) = _
  simp_rw [pow_two,sum_mul_sum,expect_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  let g : M → ℝ := fun x => a x u.1*a x v.1
  let h : N → ℝ := fun y => b y u.2*b y v.2
  have he : (fun z => f u z * f v z) = fun z => (H u.1 u.2*H v.1 v.2)*(g z.1*h z.2) := by
    funext z
    dsimp [f,g,h]
    ring
  rw [he,expect_const_mul,expect_prod_factor]

end
end DMMAC
