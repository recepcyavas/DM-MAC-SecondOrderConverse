import DMMACProof.BilinearTensorMoments
import DMMACProof.SubgaussianMoments

/-! The tensor-moment estimate used for the conditional cumulant remainder. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section

/-- Uniform bound on a moment tensor in terms of a projection MGF scale
and a bound on the squared vector norm. -/
theorem tensorMoment_subgaussian_bound {M D : Type*} [Fintype M] [Fintype D]
    {p : M → ℝ} (hp : IsPMF p) (Z : M → D → ℝ) {b L : ℝ} (hb : 0 < b) (hL : 0 < L)
    (hZ : ∀ m, ∑ d, (Z m d)^2 ≤ L)
    (hmgf : ∀ (v : D → ℝ) (t : ℝ),
      expect p (fun m => Real.exp (t*(∑ d, v d*Z m d))) ≤
        Real.exp (b*(∑ d, (v d)^2)*t^2)) (k : ℕ) :
    (∑ i : Fin k → D, (tensorMoment p Z k i)^2) ≤
      (2*Real.exp 1*(k.factorial:ℝ))*(Real.sqrt (b*L))^k := by
  rw [tensorMoment_normSq,expect_prod_snd]
  let s := Real.sqrt (b*L)
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hb hL)
  have hss : s^2 = b*L := Real.sq_sqrt (mul_nonneg hb.le hL.le)
  have hm (m : M) : expect p (fun l => (∑ d, Z l d*Z m d)^k) ≤
      (2*Real.exp 1*(k.factorial:ℝ))*s^k := by
    let f (l : M) := ∑ d, Z l d*Z m d
    change expect p (fun l => (f l)^k) ≤ _
    have he (t : ℝ) : expect p (fun l => Real.exp (t*f l)) ≤ Real.exp (s^2*t^2) := by
      have h := hmgf (Z m) t
      simp only [f,mul_comm (Z m _)] at h ⊢
      refine h.trans (Real.exp_le_exp.mpr ?_)
      rw [hss]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hZ m) hb.le) (sq_nonneg _)
    refine (expect_mono hp.nonneg ?_).trans (subgaussian_abs_moment hp f hs he k)
    intro l
    rw [← abs_pow]
    exact le_abs_self _
  exact (expect_mono hp.nonneg hm).trans_eq (expect_const hp _)

end
end DMMAC
