import DMMACProof.ProductVariance
import DMMACProof.MemorylessMoments

/-! Finite product variance bounds for the three disjoint blocks of Appendix D. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {A B C I : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype I]

theorem variance_prodThree_le_cond
    {p : A → ℝ} {q : B → ℝ} {r : C → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (hr : IsPMF r) (f : A × B × C → ℝ) :
    variance (prodDist p (prodDist q r)) f ≤
      expect q (fun b => expect r (fun c => variance p (fun a => f (a,b,c)))) +
      expect p (fun a => expect r (fun c => variance q (fun b => f (a,b,c)))) +
      expect p (fun a => expect q (fun b => variance r (fun c => f (a,b,c)))) := by
  have h := variance_prod_le_cond hp (hq.prodDist hr) f
  rw [expect_prod_fst] at h
  have h' := expect_mono hp.nonneg (fun a =>
    variance_prod_le_cond hq hr (fun bc => f (a,bc)))
  rw [expect_add] at h'
  linarith only [h,h']

/-- A weighted sum has variance equal to the sum of the weighted row variances. -/
theorem product_linear_variance {Y : Type*} [Fintype Y] {n : ℕ}
    {p : Fin n → Y → ℝ} (hp : ∀ t, IsPMF (p t)) (f : Fin n → Y → ℝ) :
    variance (prodPMF p) (fun y => ∑ t, f t (y t)) =
      ∑ t, variance (p t) (f t) := by
  let u (t : Fin n) (y : Y) := f t y - expect (p t) (f t)
  have h0 (t : Fin n) : ∑ y, p t y * u t y = 0 := by
    calc
      _ = expect (p t) (u t) := sum_congr rfl (fun y _ => mul_comm _ _)
      _ = 0 := by simp [u,expect_sub,expect_const (hp t)]
  have hm (t : Fin n) : expect (prodPMF p) (fun y => f t (y t)) = expect (p t) (f t) := by
    calc
      _ = ∑ y, prodPMF p y * f t (y t) := sum_congr rfl (fun y _ => mul_comm _ _)
      _ = ∑ y, p t y * f t y := sum_prodPMF_mul_eval hp t (f t)
      _ = _ := sum_congr rfl (fun y _ => mul_comm _ _)
  unfold variance
  rw [expect_sum]
  simp only [hm,← sum_sub_distrib]
  change expect (prodPMF p) (fun y => (∑ t, u t (y t))^2) = _
  simp_rw [sq, sum_mul_sum, expect_sum]
  apply sum_congr rfl
  intro i _
  have hcross (j : Fin n) :
      expect (prodPMF p) (fun y => u i (y i) * u j (y j)) =
        if i = j then expect (p i) (fun y => (u i y)^2) else 0 := by
    calc
      _ = ∑ y : Fin n → Y, (∏ t, p t (y t)) * (u i (y i) * u j (y j)) :=
        sum_congr rfl (fun y _ => mul_comm _ _)
      _ = _ := by
        rw [sum_prod_mul_apply_mul_apply hp]
        split_ifs with h
        · subst j
          exact sum_congr rfl (fun y _ => by ring)
        · rw [h0,zero_mul]
  -- Keep the centering on the diagonal in the same form as the preceding sum.
  have hreindex : (∑ j, expect (prodPMF p) (fun y => u i (y i) * u j (y j))) =
      expect (p i) (fun y => (u i y)^2) := by
    simp_rw [hcross]
    simp
  simpa only [sq] using hreindex

theorem variance_bounded_readout {p : A → ℝ} (hp : IsPMF p)
    (f : A → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ y, |f y| ≤ c) :
    variance p f ≤ c^2 := by
  rw [variance_eq hp]
  apply (sub_le_self _ (sq_nonneg _)).trans
  rw [← expect_const hp (c^2)]
  exact expect_mono hp.nonneg fun y => by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hc).2 (hf y)

/-- The diagonal readout of three independent blocks. -/
def cubicReadout (R : I → A → ℝ) (U : I → B → ℝ) (V : I → C → ℝ)
    (y : A × B × C) : ℝ :=
  ∑ i, R i y.1 * U i y.2.1 * V i y.2.2

/-- The three Efron–Stein terms use the variance of a linear form in a
single block. For the two side blocks, the linear variance hypothesis
already includes the squared spectral norm of the respective row matrix. -/
theorem cubicReadout_noise_variance
    {p : A → ℝ} {q : B → ℝ} {r : C → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (hr : IsPMF r)
    (R : I → A → ℝ) (U : I → B → ℝ) (V : I → C → ℝ)
    {a b c d : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hR : ∀ w : I → ℝ, variance p (fun y => ∑ i, w i * R i y) ≤ a * ∑ i, (w i)^2)
    (hU : ∀ w : I → ℝ, variance q (fun y => ∑ i, w i * U i y) ≤ b * ∑ i, (w i)^2)
    (hV : ∀ w : I → ℝ, variance r (fun y => ∑ i, w i * V i y) ≤ c * ∑ i, (w i)^2)
    (hB : ∀ i y, |R i y| ≤ d) :
    variance (prodDist p (prodDist q r)) (cubicReadout R U V) ≤
      a * (∑ i, expect q (fun y => (U i y)^2) * expect r (fun y => (V i y)^2)) +
      b*d^2 * (∑ i, expect r (fun y => (V i y)^2)) +
      c*d^2 * (∑ i, expect q (fun y => (U i y)^2)) := by
  have h := variance_prodThree_le_cond hp hq hr (cubicReadout R U V)
  have h0 (y : B) (z : C) :
      variance p (fun x => cubicReadout R U V (x,y,z)) ≤
        a * ∑ i, (U i y)^2 * (V i z)^2 := by
    have he : (fun x => cubicReadout R U V (x,y,z)) =
        fun x => ∑ i, (U i y * V i z) * R i x := by
      funext x
      unfold cubicReadout
      exact sum_congr rfl fun i _ => by ring
    rw [he]
    simpa only [mul_pow] using hR (fun i => U i y * V i z)
  have h1 (x : A) (z : C) :
      variance q (fun y => cubicReadout R U V (x,y,z)) ≤ b*d^2 * ∑ i, (V i z)^2 := by
    have he : (fun y => cubicReadout R U V (x,y,z)) =
        fun y => ∑ i, (R i x * V i z) * U i y := by
      funext y
      unfold cubicReadout
      exact sum_congr rfl fun i _ => by ring
    rw [he]
    apply (hU (fun i => R i x * V i z)).trans
    simp_rw [mul_pow]
    calc
      _ ≤ b * (∑ i, d^2 * (V i z)^2) := by
        apply mul_le_mul_of_nonneg_left _ hb
        apply sum_le_sum
        intro i _
        have hs : (R i x)^2 ≤ d^2 := by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hd).2 (hB i x)
        exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ = _ := by rw [← mul_sum,mul_assoc]
  have h2 (x : A) (y : B) :
      variance r (fun z => cubicReadout R U V (x,y,z)) ≤ c*d^2 * ∑ i, (U i y)^2 := by
    apply (hV (fun i => R i x * U i y)).trans
    simp_rw [mul_pow]
    calc
      _ ≤ c * (∑ i, d^2 * (U i y)^2) := by
        apply mul_le_mul_of_nonneg_left _ hc
        apply sum_le_sum
        intro i _
        have hs : (R i x)^2 ≤ d^2 := by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hd).2 (hB i x)
        exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ = _ := by rw [← mul_sum,mul_assoc]
  refine h.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · refine (expect_mono hq.nonneg (fun y => expect_mono hr.nonneg (h0 y))).trans_eq ?_
    have hinner (y : B) :
        expect r (fun z => a * ∑ i, (U i y)^2 * (V i z)^2) =
          a * ∑ i, (U i y)^2 * expect r (fun z => (V i z)^2) := by
      rw [expect_const_mul,expect_sum]
      simp_rw [expect_const_mul]
    simp_rw [hinner]
    rw [expect_const_mul,expect_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    have hswap (y : B) :
        (U i y)^2 * expect r (fun z => (V i z)^2) =
          expect r (fun z => (V i z)^2) * (U i y)^2 := mul_comm _ _
    simp_rw [hswap,expect_const_mul]
    ring
  · refine (expect_mono hp.nonneg (fun x => expect_mono hr.nonneg (h1 x))).trans_eq ?_
    rw [expect_const hp,expect_const_mul,expect_sum]
  · refine (expect_mono hp.nonneg (fun x => expect_mono hq.nonneg (h2 x))).trans_eq ?_
    rw [expect_const hp,expect_const_mul,expect_sum]

end
end DMMAC
