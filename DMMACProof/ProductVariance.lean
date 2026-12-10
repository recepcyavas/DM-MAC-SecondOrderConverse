import DMMACProof.Dispersion
import InfoTheoryLib.Probability.Variance

/-! Two independent finite inputs, as used for the variance bounds in Appendix B. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B]

theorem expect_prod_fst (p : A → ℝ) (q : B → ℝ) (f : A × B → ℝ) :
    expect (prodDist p q) f = expect p (fun a => expect q (fun b => f (a,b))) := by
  simp only [InfoTheory.expect, prodDist, Fintype.sum_prod_type, sum_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

theorem expect_prod_snd (p : A → ℝ) (q : B → ℝ) (f : A × B → ℝ) :
    expect (prodDist p q) f = expect q (fun b => expect p (fun a => f (a,b))) := by
  simp only [InfoTheory.expect, prodDist, Fintype.sum_prod_type, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

/-- Finite two-variable Efron–Stein, in the conditional-variance form. -/
theorem variance_prod_le_cond {p : A → ℝ} {q : B → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (f : A × B → ℝ) :
    variance (prodDist p q) f ≤ expect p (fun a => variance q (fun b => f (a,b))) +
      expect q (fun b => variance p (fun a => f (a,b))) := by
  let u := fun a => expect q (fun b => f (a,b))
  let v := fun b => expect p (fun a => f (a,b))
  have hm : expect p u = expect q v :=
    (expect_prod_fst p q f).symm.trans (expect_prod_snd p q f)
  have htotal : variance (prodDist p q) f = expect p (fun a => variance q (fun b => f (a,b))) +
      variance p u := by
    simp_rw [variance_eq (hp.prodDist hq), variance_eq hq, variance_eq hp,
      expect_prod_fst p q, expect_sub]
    dsimp [u]
    ring
  have hpoint (a : A) : (u a - expect p u)^2 ≤ expect q (fun b => (f (a,b)-v b)^2) := by
    have h := variance_nonneg hq.nonneg (fun b => f (a,b) - v b)
    rw [variance_eq hq, expect_sub] at h
    rw [hm]
    exact sub_nonneg.mp h
  rw [htotal]
  apply add_le_add_right
  calc
    variance p u ≤ expect p (fun a => expect q (fun b => (f (a,b)-v b)^2)) :=
      expect_mono hp.nonneg hpoint
    _ = expect q (fun b => variance p (fun a => f (a,b))) :=
      (expect_prod_fst p q (fun z => (f z - v z.2)^2)).symm.trans (expect_prod_snd _ _ _)

end
end DMMAC
