import DMMACProof.MemorylessMoments
import DMMACProof.Dispersion

/-! Exact characteristic-function identities for the Gaussian approximation. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

def cf (x : ℝ) : ℂ := Complex.exp (Complex.I * (x:ℂ))

private theorem cf_add (a b : ℝ) : cf (a+b) = cf a * cf b := by
  simp [cf,mul_add,Complex.exp_add]

theorem norm_cf (x : ℝ) : ‖cf x‖ = 1 := by
  simp [cf,Complex.norm_exp,Complex.mul_re]

def expectComplex {T : Type*} [Fintype T] (p : T → ℝ) (f : T → ℂ) : ℂ :=
  ∑ x, (p x:ℂ)*f x

theorem norm_expectComplex_le {T : Type*} [Fintype T]
    {p : T → ℝ} (hp : IsPMF p) (f : T → ℂ) :
    ‖expectComplex p f‖ ≤ expect p (fun x => ‖f x‖) := by
  apply (norm_sum_le _ _).trans_eq
  unfold expect
  apply sum_congr rfl
  intro x _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp.nonneg x)]
  ring

/-- The product identity at fixed messages, before the Taylor estimate. -/
theorem product_output_charFun {Y : Type*} [Fintype Y] {n : ℕ}
    (p : Fin n → Y → ℝ) (g : Fin n → Y → ℝ) :
    expectComplex (prodPMF p) (fun y => cf (∑ t, g t (y t))) =
      ∏ t, expectComplex (p t) (fun a => cf (g t a)) := by
  have h (y : Fin n → Y) : cf (∑ t, g t (y t)) = ∏ t, cf (g t (y t)) := by
    simp [cf,mul_sum,Complex.exp_sum]
  unfold expectComplex prodPMF
  simp_rw [h,Complex.ofReal_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun t a => (p t a : ℂ)*cf (g t a))).symm

/-- The conditional characteristic-function comparison in (cf_split).
The first term measures the channel given both messages and the second
measures the interaction of the two messages. -/
theorem joint_charFun_split {M Y : Type*} [Fintype M] [Fintype Y]
    (p : M → ℝ) (hp : IsPMF p) (K : M → Y → ℝ) (J : M → ℝ) (N : M → Y → ℝ)
    (a b : ℂ) (hb : ‖b‖ ≤ 1) :
    ‖expectComplex (jointOf p K) (fun z => cf (J z.1+N z.1 z.2)) - a*b‖ ≤
      expect p (fun m => ‖expectComplex (K m) (fun y => cf (N m y)) - b‖) +
      ‖expectComplex p (fun m => cf (J m)) - a‖ := by
  let g := fun m => expectComplex (K m) (fun y => cf (N m y))
  let f := fun m => cf (J m)
  have he : expectComplex (jointOf p K) (fun z => cf (J z.1 + N z.1 z.2)) =
      expectComplex p (fun m => f m * g m) := by
    simp only [expectComplex,jointOf,Complex.ofReal_mul,Fintype.sum_prod_type,cf_add,g,f,mul_sum]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro y _
    ring
  have hsplit : expectComplex p (fun m => f m * g m) - a*b =
      expectComplex p (fun m => f m * (g m-b)) + (expectComplex p f-a)*b := by
    unfold expectComplex
    simp only [mul_sub,sum_sub_distrib,sub_mul,sum_mul]
    ring
  rw [he,hsplit]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · have h := norm_expectComplex_le hp (fun m => f m * (g m-b))
    simp only [norm_mul,f,norm_cf,one_mul] at h
    exact h
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hb

end
end DMMAC
