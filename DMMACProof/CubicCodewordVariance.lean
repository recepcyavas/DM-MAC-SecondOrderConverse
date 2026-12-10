import DMMACProof.ProductVariance
import DMMACProof.CovarianceColumnEnergy

/-! Variance of the terms in the conditional codeword expectation of the cubic statistic. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

theorem variance_sum_finite_le {p : A → ℝ} (hp : IsPMF p) (f : I → A → ℝ) :
    variance p (fun x => ∑ i, f i x) ≤ (Fintype.card I:ℝ) * ∑ i, variance p (f i) := by
  unfold variance
  rw [expect_sum]
  simp only [← sum_sub_distrib]
  calc
    _ ≤ expect p (fun x => (Fintype.card I:ℝ) * ∑ i, (f i x - expect p (f i))^2) := by
      apply expect_mono hp.nonneg
      intro x
      simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] using
        sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun _ => (1:ℝ))
          (fun i => f i x - expect p (f i))
    _ = _ := by rw [expect_const_mul, expect_sum]

/-- Independent inputs give a covariance bound for the sum of coordinate products. -/
theorem independent_dot_variance_le {p : A → ℝ} {q : B → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (X : I → A → ℝ) (Y : I → B → ℝ) {b₁ b₂ : ℝ}
    (hX : ∀ w : I → ℝ, variance p (fun x => ∑ i, w i * X i x) ≤ b₁*∑ i, (w i)^2)
    (hY : ∀ w : I → ℝ, variance q (fun y => ∑ i, w i * Y i y) ≤ b₂*∑ i, (w i)^2) :
    variance (prodDist p q) (fun xy => ∑ i, X i xy.1 * Y i xy.2) ≤
      b₂ * (∑ i, expect p (fun x => (X i x)^2)) +
      b₁ * (∑ i, expect q (fun y => (Y i y)^2)) := by
  apply (variance_prod_le_cond hp hq _).trans
  apply add_le_add
  · calc
      _ ≤ expect p (fun x => b₂*∑ i, (X i x)^2) :=
        expect_mono hp.nonneg (fun x => hY (fun i => X i x))
      _ = _ := by rw [expect_const_mul,expect_sum]
  · calc
      _ ≤ expect q (fun y => b₁*∑ i, (Y i y)^2) := by
        apply expect_mono hq.nonneg
        intro y
        simpa only [mul_comm (X _ _) (Y _ _)] using hX (fun i => Y i y)
      _ = _ := by rw [expect_const_mul,expect_sum]

/-- In the same-user terms, the other message enters only through a
centered linear form. -/
theorem cubic_same_user_variance_le {p : A → ℝ} {q : B → ℝ}
    (hp : IsPMF p) (hq : IsPMF q)
    (X : I → A → ℝ) (Y : I → B → ℝ) (U V : I → A → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hX : ∀ i x, |X i x| ≤ 1)
    (hY : ∀ w : I → ℝ, expect q (fun y => (∑ i, w i * Y i y)^2) ≤ b*∑ i, (w i)^2) :
    variance (prodDist p q) (fun xy => ∑ i, X i xy.1 * Y i xy.2 * U i xy.1 * V i xy.1) ≤
      b * ∑ i, expect p (fun x => (U i x)^2 * (V i x)^2) := by
  rw [variance_eq (hp.prodDist hq)]
  apply (sub_le_self _ (sq_nonneg _)).trans
  rw [expect_prod_fst]
  have hc (x : A) :
      expect q (fun y => (∑ i, X i x * Y i y * U i x * V i x)^2) ≤
        b * ∑ i, (U i x)^2 * (V i x)^2 := by
    have he (y : B) : (∑ i, X i x * Y i y * U i x * V i x) =
        ∑ i, (X i x * U i x * V i x) * Y i y := sum_congr rfl fun i _ => by ring
    simp_rw [he]
    apply (hY (fun i => X i x * U i x * V i x)).trans
    simp only [mul_pow]
    apply mul_le_mul_of_nonneg_left _ hb
    apply sum_le_sum
    intro i _
    have hs : (X i x)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (hX i x)
    calc
      _ ≤ 1 * (U i x)^2 * (V i x)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by rw [one_mul]
  exact (expect_mono hp.nonneg hc).trans_eq (by rw [expect_const_mul,expect_sum])

/-- Bound a squared sum by its component second-moment bounds without
assuming independence of the components. -/
theorem expect_sum_sq_of_coordinate_bounds {p : A → ℝ} (hp : IsPMF p)
    (f : I → A → ℝ) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, expect p (fun x => (f i x)^2) ≤ (b i)^2) :
    expect p (fun x => (∑ i, f i x)^2) ≤ (∑ i, b i)^2 := by
  have hpair (i j : I) : expect p (fun x => f i x * f j x) ≤ b i*b j := by
    have hCS := expect_cauchy_sq p hp.nonneg (f i) (f j)
    have hprod :
        expect p (fun x => (f i x)^2) * expect p (fun x => (f j x)^2) ≤ (b i*b j)^2 := by
      rw [mul_pow]
      exact mul_le_mul (h i) (h j) (expect_nonneg hp.nonneg (fun x => sq_nonneg _))
        (sq_nonneg _)
    exact le_of_abs_le ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg (hb i) (hb j))).1
      (by rw [sq_abs]; exact hCS.trans hprod))
  simp_rw [sq,sum_mul_sum,expect_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j

/-- Cauchy–Schwarz gives a mixed second-moment bound from two fourth moments. -/
theorem expect_product_squares_le_of_fourth {p : A → ℝ} (hp : IsPMF p)
    (f g : A → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : expect p (fun x => (f x)^4) ≤ a^2) (hg : expect p (fun x => (g x)^4) ≤ b^2) :
    expect p (fun x => (f x)^2*(g x)^2) ≤ a*b := by
  have hh := expect_cauchy_sq p hp.nonneg (fun x => (f x)^2) (fun x => (g x)^2)
  simp only [← pow_mul, show 2*2 = (4:ℕ) by decide] at hh
  have hprod := mul_le_mul hf hg (InfoTheory.expect_nonneg hp.nonneg (fun x => by positivity))
    (sq_nonneg a)
  rw [← mul_pow] at hprod
  exact le_of_abs_le ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg ha hb)).1
    (by rw [sq_abs]; exact hh.trans hprod))

/-- The offset terms use only the row moments and the energy of the two
offset sequences. The (d) offset is coupled to the first row norm. -/
theorem cubic_offset_secondMoment_le {p : A → ℝ} (hp : IsPMF p)
    (X H : I → A → ℝ) (d e u v : I → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hX : ∀ i x, |X i x| ≤ 1) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hH : ∀ i, expect p (fun x => (H i x)^2) ≤ (b*u i*v i)^2) :
    expect p (fun x => (∑ i, (d i*X i x+e i)*H i x)^2) ≤
      2*b^2*((∑ i, (d i*u i)^2)*(∑ i, (v i)^2) +
        (∑ i, (e i)^2)*(∑ i, (u i*v i)^2)) := by
  let F (x : A) := ∑ i, d i * X i x * H i x
  let G (x : A) := ∑ i, e i * H i x
  have he (x : A) : (∑ i, (d i*X i x+e i)*H i x) = F x + G x := by
    simp only [F,G,add_mul,sum_add_distrib]
  have hsplit : expect p (fun x => (F x + G x)^2) ≤
      2*expect p (fun x => (F x)^2) + 2*expect p (fun x => (G x)^2) := by
    calc
      _ ≤ expect p (fun x => 2*(F x)^2 + 2*(G x)^2) :=
        expect_mono hp.nonneg (fun x => by nlinarith only [sq_nonneg (F x - G x)])
      _ = _ := by rw [expect_add,expect_const_mul,expect_const_mul]
  have hd (i : I) :
      expect p (fun x => (d i * X i x * H i x)^2) ≤ (b*(|d i| * u i)*v i)^2 := by
    calc
      _ ≤ expect p (fun x => (d i)^2 * (H i x)^2) := by
        apply expect_mono hp.nonneg
        intro x
        have hx : (X i x)^2 ≤ 1 := by
          simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (hX i x)
        rw [mul_pow,mul_pow]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (sq_nonneg (d i)))
          (sq_nonneg _)
      _ ≤ _ := by
        rw [expect_const_mul]
        refine (mul_le_mul_of_nonneg_left (hH i) (sq_nonneg _)).trans_eq ?_
        simp only [mul_pow,sq_abs]
        ring
  have hε (i : I) :
      expect p (fun x => (e i * H i x)^2) ≤ (b * |e i| * (u i*v i))^2 := by
    simp only [mul_pow,sq_abs,expect_const_mul]
    have hh := mul_le_mul_of_nonneg_left (hH i) (sq_nonneg (e i))
    simp only [mul_pow] at hh
    exact hh.trans_eq (by ring)
  have hF : expect p (fun x => (F x)^2) ≤ b^2 * ((∑ i, (d i*u i)^2)*(∑ i, (v i)^2)) := by
    refine (expect_sum_sq_of_coordinate_bounds hp (fun i x => d i * X i x * H i x)
      (fun i => b*(|d i| * u i)*v i)
      (fun i => mul_nonneg (mul_nonneg hb (mul_nonneg (abs_nonneg _) (hu i))) (hv i)) hd).trans ?_
    simp only [mul_assoc b,← mul_sum,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg b)
    simpa only [mul_pow,sq_abs] using
      sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun i => |d i| * u i) v
  have hG : expect p (fun x => (G x)^2) ≤ b^2 * ((∑ i, (e i)^2)*(∑ i, (u i*v i)^2)) := by
    refine (expect_sum_sq_of_coordinate_bounds hp (fun i x => e i * H i x)
      (fun i => b * |e i| * (u i*v i))
      (fun i => mul_nonneg (mul_nonneg hb (abs_nonneg _)) (mul_nonneg (hu i) (hv i))) hε).trans ?_
    simp only [mul_assoc b,← mul_sum,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg b)
    simpa only [sq_abs,mul_pow] using
      sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun i => |e i|) (fun i => u i*v i)
  simp_rw [he]
  exact hsplit.trans (by linarith only [hF,hG])

end
end DMMAC
