import DMMACProof.ConditionalCharacteristic

/-! The uniform normal approximation of the memoryless noise at fixed messages. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

private theorem product_diff_le {I : Type*} [Fintype I] (a b : I → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖(∏ i, a i)-(∏ i, b i)‖ ≤ ∑ i, ‖a i-b i‖ := by
  suffices H : ∀ s : Finset I, ‖(∏ i ∈ s, a i)-(∏ i ∈ s, b i)‖ ≤ ∑ i ∈ s, ‖a i-b i‖ from H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have hprod : ‖∏ j ∈ t, b j‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun j _ => norm_nonneg (b j)) (fun j _ => hb j)
    have hid : a i * (∏ j ∈ t, a j) - b i * (∏ j ∈ t, b j) =
        a i*((∏ j ∈ t, a j)-(∏ j ∈ t, b j))+(a i-b i)*(∏ j ∈ t, b j) := by ring
    rw [hid]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,add_comm ‖a i-b i‖]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans ih)
      (mul_le_of_le_one_right (norm_nonneg _) hprod)

private theorem expectComplex_sub {A : Type*} [Fintype A] (p : A → ℝ) (f g : A → ℂ) :
    expectComplex p (fun a => f a-g a) = expectComplex p f - expectComplex p g := by
  simp [expectComplex,mul_sub,sum_sub_distrib]

private theorem expectComplex_secondPoly {A : Type*} [Fintype A] {p : A → ℝ} (hp : IsPMF p)
    (f : A → ℝ) (hf : expect p f = 0) :
    expectComplex p (fun x => ∑ k ∈ range 3, (Complex.I*(f x:ℂ))^k/(k.factorial:ℂ)) =
      ((1-expect p (fun x => (f x)^2)/2 : ℝ):ℂ) := by
  simp only [sum_range_succ,Nat.reduceAdd,Nat.factorial,Finset.sum_range_zero,Nat.reduceMul,
    Nat.cast_one,pow_zero,pow_one,div_one,zero_add,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  have hid (x : A) : (Complex.I*(f x:ℂ))^2 = -((f x:ℂ)^2) := by rw [mul_pow,Complex.I_sq]; ring
  simp only [hid,expectComplex,mul_add,sum_add_distrib,mul_one]
  have h0 : ∑ x, (p x:ℂ) = 1 := by exact_mod_cast hp.sum_eq_one
  have h1 : ∑ x, (p x:ℂ)*(Complex.I*(f x:ℂ)) = 0 := by
    simp_rw [show ∀ x, (p x:ℂ)*(Complex.I*(f x:ℂ)) = Complex.I*((f x*p x:ℝ):ℂ) by
      intro x; push_cast; ring, ← mul_sum, ← Complex.ofReal_sum]
    change Complex.I*(↑(expect p f):ℂ) = 0
    simp [hf]
  norm_num [Nat.succ_eq_add_one]
  rw [h0,h1,add_zero]
  have h2 : ∑ x, (p x:ℂ) * (-(f x:ℂ)^2 / 2) =
      -(↑(expect p (fun x => (f x)^2)):ℂ) / 2 := by
    unfold expect
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,sum_div]
    rw [← sum_neg_distrib,sum_div]
    apply sum_congr rfl
    intro x _
    ring
  rw [h2]
  ring

/-- At scale (a) the single-output characteristic function agrees with the
Gaussian characteristic function up to a uniform cubic error. -/
theorem single_noise_char {A : Type*} [Fintype A] {p : A → ℝ} (hp : IsPMF p)
    (g : A → ℝ) (hg : expect p g = 0) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hbound : ∀ y, |g y| ≤ a) :
    ‖expectComplex p (fun x => cf (g x)) -
      Complex.exp (-((expect p (fun x => (g x)^2):ℝ):ℂ)/2)‖ ≤ 2*Real.exp 1*a^3 := by
  let v := expect p (fun x => (g x)^2)
  have hv : 0 ≤ v := expect_nonneg hp.nonneg (fun _ => sq_nonneg _)
  have hv₁ : v ≤ a^2 := (expect_mono hp.nonneg (fun y => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbound y) 2)).trans_eq (expect_const hp _)
  let P := fun y => ∑ k ∈ range 3, (Complex.I*(g y:ℂ))^k/(k.factorial:ℂ)
  have hrow (y : A) : ‖cf (g y)-P y‖ ≤ a^3*Real.exp 1 := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (Complex.I*(g y:ℂ)) 3
    simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hbound y) _)
      (Real.exp_le_exp.mpr ((hbound y).trans ha₁)) (Real.exp_pos _).le (by positivity))
  have hp' : ‖expectComplex p (fun y => cf (g y)) - (1-(v:ℂ)/2)‖ ≤ a^3 * Real.exp 1 := by
    have he := expectComplex_secondPoly hp g hg
    change expectComplex p P = _ at he
    rw [← show expectComplex p P = 1-(v:ℂ)/2 by simpa using he, ← expectComplex_sub]
    exact (norm_expectComplex_le hp _).trans ((expect_mono hp.nonneg hrow).trans_eq (expect_const hp _))
  have hg' : ‖(1-(v:ℂ)/2) - Complex.exp (-(v:ℂ)/2)‖ ≤ a^3*Real.exp 1 := by
    rw [norm_sub_rev]
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (-(v:ℂ)/2) 2
    have hv' : ‖-(v:ℂ)/2‖ = v/2 := by simp [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hv]
    rw [hv'] at h
    simp only [sum_range_succ,Nat.reduceAdd,Nat.factorial,Nat.reduceMul,Nat.cast_one,
      Finset.sum_range_zero,pow_zero,pow_one,div_one,zero_add] at h
    have hsmall : (v/2)^2 ≤ a^3 := by
      have hA : a^2 ≤ a := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha₁)]
      have hb : 0 ≤ v/2 := by positivity
      have hc : v/2 ≤ a^2 := by nlinarith only [hv₁,hv]
      exact (pow_le_pow_left₀ hb hc 2).trans (by
        nlinarith only [mul_le_mul_of_nonneg_left hA (sq_nonneg a)])
    have hexp : Real.exp (v/2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
      have hA := pow_le_pow_left₀ ha ha₁ 2
      nlinarith only [hv₁,hA])
    have h' := mul_le_mul hsmall hexp (Real.exp_pos _).le (by positivity)
    convert h.trans h' using 3 <;> ring
  let x := expectComplex p (fun y => cf (g y))
  let y := 1-(v:ℂ)/2
  let z := Complex.exp (-(v:ℂ)/2)
  change ‖x-z‖ ≤ _
  rw [show x-z=(x-y)+(y-z) by ring]
  have hc := (norm_add_le _ _).trans (add_le_add hp' hg')
  linarith only [hc]

/-- Finite uniform bound underlying the channel-noise CLT in Lemma 10. -/
theorem product_noise_char {A : Type*} [Fintype A] {n : ℕ} (p : Fin n → A → ℝ)
    (hp : ∀ t, IsPMF (p t)) (g : Fin n → A → ℝ) (hg : ∀ t, expect (p t) (g t) = 0)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hbound : ∀ t y, |g t y| ≤ a) :
    ‖expectComplex (prodPMF p) (fun y => cf (∑ t, g t (y t))) -
       Complex.exp (-((∑ t, expect (p t) (fun y => (g t y)^2):ℝ):ℂ)/2)‖ ≤
       (n:ℝ)*(2*Real.exp 1*a^3) := by
  let f (t : Fin n) := expectComplex (p t) (fun y => cf (g t y))
  let v (t : Fin n) := expect (p t) (fun y => (g t y)^2)
  let b (t : Fin n) := Complex.exp (-(v t:ℂ)/2)
  have hf (t : Fin n) : ‖f t‖ ≤ 1 := by
    exact (norm_expectComplex_le (hp t) _).trans_eq (by simp [norm_cf,expect_const (hp t)])
  have hb (t : Fin n) : ‖b t‖ ≤ 1 := by
    have hv : 0 ≤ v t := expect_nonneg (hp t).nonneg (fun _ => sq_nonneg _)
    unfold b
    rw [Complex.norm_exp, ← Real.exp_zero]
    exact Real.exp_le_exp.2 (by simp; linarith only [hv])
  have he : (∏ t, b t) = Complex.exp (-((∑ t, v t:ℝ):ℂ)/2) := by
    unfold b
    rw [← Complex.exp_sum]
    congr 1
    simp [Complex.ofReal_sum,← sum_div,sum_neg_distrib]
  rw [product_output_charFun,← he]
  refine (product_diff_le f b hf hb).trans ?_
  calc
    _ ≤ ∑ _t : Fin n, 2*Real.exp 1*a^3 := sum_le_sum fun t _ =>
      single_noise_char (hp t) (g t) (hg t) ha ha₁ (hbound t)
    _ = _ := by simp [mul_comm]

/-- The fixed-message noise comparison at the normalization of Lemma 10. -/
theorem normalized_noise_char {A : Type*} [Fintype A] {n : ℕ} (hn : 0 < n)
    (p : Fin n → A → ℝ) (hp : ∀ t, IsPMF (p t)) (f : Fin n → A → ℝ)
    (hf : ∀ t, expect (p t) (f t) = 0)
    {B : ℝ} (hB : 0 ≤ B) (hscale : B ≤ Real.sqrt (n:ℝ))
    (hbound : ∀ t y, |f t y| ≤ B) :
    ‖expectComplex (prodPMF p) (fun y => cf ((∑ t, f t (y t))/Real.sqrt (n:ℝ))) -
       Complex.exp (-(((∑ t, expect (p t) (fun y => (f t y)^2))/(n:ℝ):ℝ):ℂ)/2)‖ ≤
       (2*Real.exp 1*B^3)/Real.sqrt (n:ℝ) := by
  let s := Real.sqrt (n:ℝ)
  let g (t : Fin n) (y : A) := f t y / s
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < s := Real.sqrt_pos.2 hn'
  have hs2 : s^2 = n := Real.sq_sqrt hn'.le
  have hm (t : Fin n) : expect (p t) (g t) = 0 := by
    change expect (p t) (fun y => f t y / s) = _
    simp_rw [div_eq_inv_mul,expect_const_mul,hf, mul_zero]
  have hgb (t : Fin n) (y : A) : |g t y| ≤ B/s := by
    change |f t y / s| ≤ _
    rw [abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right (hbound t y) hs.le
  have h1 := product_noise_char p hp g hm (div_nonneg hB hs.le) ((div_le_one hs).2 hscale) hgb
  have hsum (y : Fin n → A) : ∑ t, g t (y t) = (∑ t, f t (y t))/s := by
    simpa only [g] using (sum_div univ (fun t => f t (y t)) s).symm
  have hv (t : Fin n) :
      expect (p t) (fun y => (g t y)^2) = expect (p t) (fun y => (f t y)^2)/(n:ℝ) := by
    simp_rw [g,div_pow,hs2,div_eq_inv_mul,expect_const_mul]
  simp_rw [hsum,hv,← sum_div] at h1
  refine h1.trans_eq ?_
  change (n:ℝ)*(2*Real.exp 1*(B/s)^3) = (2*Real.exp 1*B^3)/s
  rw [← hs2]
  field_simp

end
end DMMAC
