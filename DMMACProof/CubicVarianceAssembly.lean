import DMMACProof.CubicOutputPartition
import DMMACProof.CubicRowProjection
import DMMACProof.OutputNoiseVariance

/-! Combining the noise, codeword, and offset contributions in Appendix D. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {A B C I M : Type*}
  [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Fintype M]

theorem cubicReadout_mean {p : A → ℝ} {q : B → ℝ} {r : C → ℝ}
    (R : I → A → ℝ) (U : I → B → ℝ) (V : I → C → ℝ) :
    expect (prodDist p (prodDist q r)) (cubicReadout R U V) =
      ∑ i, expect p (R i)*expect q (U i)*expect r (V i) := by
  unfold cubicReadout
  rw [expect_sum]
  apply sum_congr rfl
  intro i _
  rw [expect_prod_fst]
  simp_rw [expect_prod_fst,expect_const_mul]
  have he (a : A) :
      expect q (fun b => R i a * U i b * expect r (V i)) =
        (R i a*expect r (V i))*expect q (U i) := by
    rw [← expect_const_mul]
    congr 1
    funext b
    ring
  simp_rw [he, mul_assoc]
  have he' (a : A) : R i a * (expect r (V i) * expect q (U i)) =
      (expect r (V i) * expect q (U i)) * R i a := mul_comm _ _
  simp_rw [he',expect_const_mul]
  ring

theorem cubicReadout_side_secondMoment {p : A → ℝ} {q : B → ℝ} {r : C → ℝ}
    (hp : IsPMF p) (U : I → B → ℝ) (V : I → C → ℝ) (i : I) :
    expect (prodDist p (prodDist q r)) (fun y => (U i y.2.1)^2*(V i y.2.2)^2) =
      expect q (fun y => (U i y)^2) * expect r (fun y => (V i y)^2) := by
  rw [expect_prod_fst]
  change expect p (fun _ => expect (prodDist q r) (fun yz => (U i yz.1)^2*(V i yz.2)^2)) = _
  rw [expect_const hp,expect_prod_fst]
  simp_rw [expect_const_mul]
  have he (y : B) : (U i y)^2 * expect r (fun z => (V i z)^2) =
      expect r (fun z => (V i z)^2) * (U i y)^2 := mul_comm _ _
  simp_rw [he,expect_const_mul,mul_comm]

theorem cubicReadout_noise_average
    {ν : M → ℝ} (hν : IsPMF ν)
    (p : M → A → ℝ) (q : M → B → ℝ) (r : M → C → ℝ)
    (hp : ∀ m, IsPMF (p m)) (hq : ∀ m, IsPMF (q m)) (hr : ∀ m, IsPMF (r m))
    (R : I → A → ℝ) (U : I → B → ℝ) (V : I → C → ℝ)
    {a b c d S₀ S₁ S₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hR : ∀ (m : M) (w : I → ℝ),
      variance (p m) (fun y => ∑ i, w i * R i y) ≤ a * ∑ i, (w i)^2)
    (hU : ∀ (m : M) (w : I → ℝ),
      variance (q m) (fun y => ∑ i, w i * U i y) ≤ b * ∑ i, (w i)^2)
    (hV : ∀ (m : M) (w : I → ℝ),
      variance (r m) (fun y => ∑ i, w i * V i y) ≤ c * ∑ i, (w i)^2)
    (hB : ∀ i y, |R i y| ≤ d)
    (h₀ : (∑ i, expect ν (fun m => expect (q m) (fun y => (U i y)^2) *
      expect (r m) (fun y => (V i y)^2))) ≤ S₀)
    (h₁ : (∑ i, expect ν (fun m => expect (q m) (fun y => (U i y)^2))) ≤ S₁)
    (h₂ : (∑ i, expect ν (fun m => expect (r m) (fun y => (V i y)^2))) ≤ S₂) :
    expect ν (fun m => variance (prodDist (p m) (prodDist (q m) (r m))) (cubicReadout R U V)) ≤
      a*S₀+b*d^2*S₂+c*d^2*S₁ := by
  have h := expect_mono hν.nonneg (fun m => cubicReadout_noise_variance
    (hp m) (hq m) (hr m) R U V hd hb hc (hR m) (hU m) (hV m) hB)
  simp_rw [expect_add,expect_const_mul,expect_sum] at h
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ ha)
    (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hb (sq_nonneg _))))
    (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hc (sq_nonneg _))))

/-- Jensen transfers the second moment of a product of side outputs to
the product of their conditional means. -/
theorem conditional_product_secondMoment_le
    {p : A → ℝ} {K : A → B → ℝ} (hp : IsPMF p) (hK : IsChannel K)
    (U V : B → ℝ) {S : ℝ}
    (h : expect (jointOf p K) (fun xy => (U xy.2*V xy.2)^2) ≤ S) :
    expect p (fun x => (expect (K x) (fun y => U y*V y))^2) ≤ S := by
  apply (expect_mono hp.nonneg (fun x => ?_)).trans (by
    rw [← finite_joint_expect p K (fun xy => (U xy.2*V xy.2)^2)]
    exact h)
  exact sub_nonneg.mp ((variance_eq (hK x) (fun y => U y*V y)) ▸
    variance_nonneg (hK x).nonneg (fun y => U y*V y))

/-- The conditional variance decomposition with an arbitrary fixed center. -/
theorem secondMoment_sub_center_eq {p : M → ℝ} (hp : IsPMF p) (g : M → ℝ) (L : ℝ) :
    expect p (fun m => (g m-L)^2) = variance p g + (expect p g-L)^2 := by
  have h := variance_eq hp (fun m => g m-L)
  have hv : variance p (fun m => g m-L) = variance p g := by
    simpa only [one_mul,one_pow] using variance_affine_readout hp g 1 L
  rw [hv,expect_sub,expect_const hp] at h
  linarith only [h]

theorem joint_secondMoment_sub_center_eq
    {p : M → ℝ} {K : M → A → ℝ} (hK : IsChannel K) (g : A → ℝ) (L : ℝ) :
    expect (jointOf p K) (fun my => (g my.2-L)^2) =
      expect p (fun m => variance (K m) g) +
      expect p (fun m => (expect (K m) g-L)^2) := by
  rw [finite_joint_expect,← expect_add]
  congr 1
  funext m
  exact secondMoment_sub_center_eq (hK m) g L

/-- For the center used in v6.8, the four centered codeword pieces and the
uncentered offset add their squared bounds with the same Cauchy–Schwarz factor. -/
theorem secondMoment_sub_sum_expect_le {p : M → ℝ} (hp : IsPMF p)
    (f : I → M → ℝ) (r : M → ℝ) :
    expect p (fun m => ((∑ i, f i m)+r m-(∑ i, expect p (f i)))^2) ≤
      ((Fintype.card I:ℝ)+1)*(∑ i, variance p (f i) + expect p (fun m => (r m)^2)) := by
  let g (i : Option I) (m : M) := i.elim (r m) (fun j => f j m-expect p (f j))
  have he (m : M) : (∑ i, f i m)+r m-(∑ i, expect p (f i)) = ∑ i, g i m := by
    rw [Fintype.sum_option]
    simp only [g,Option.elim_none,Option.elim_some,sum_sub_distrib]
    ring
  simp_rw [he]
  calc
    _ ≤ expect p (fun m => (Fintype.card (Option I):ℝ) * ∑ i, (g i m)^2) := by
      apply expect_mono hp.nonneg
      intro m
      simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] using
        sum_mul_sq_le_sq_mul_sq (univ : Finset (Option I)) (fun _ => (1:ℝ)) (fun i => g i m)
    _ = _ := by
      rw [expect_const_mul,expect_sum,Fintype.sum_option,Fintype.card_option,Nat.cast_add,Nat.cast_one]
      change ((Fintype.card I:ℝ)+1)*(expect p (fun m => (r m)^2)+∑ i, variance p (f i)) = _
      rw [add_comm (expect p (fun m => (r m)^2))]

variable {p : A → ℝ} {q : B → ℝ}

/-- The exact expansion of the conditional mean into four codeword
terms and the offset term. Bounds for the former are provided by
`cubic_same_user_variance_le` and `independent_dot_variance_le`. -/
theorem cubic_codeword_mean_variance_le (hp : IsPMF p) (hq : IsPMF q)
    (X : I → A → ℝ) (Y : I → B → ℝ)
    (U₁ U₂ : I → A → ℝ) (V₁ V₂ : I → B → ℝ) (d θ : I → ℝ)
    {B₁₁ B₁₂ B₂₁ B₂₂ B₀ : ℝ}
    (h₁₁ : variance (prodDist p q) (fun xy => ∑ i, X i xy.1*Y i xy.2*U₁ i xy.1*U₂ i xy.1) ≤ B₁₁)
    (h₁₂ : variance (prodDist p q) (fun xy => ∑ i, X i xy.1*U₁ i xy.1*(Y i xy.2*V₂ i xy.2)) ≤ B₁₂)
    (h₂₁ : variance (prodDist p q) (fun xy => ∑ i, X i xy.1*U₂ i xy.1*(Y i xy.2*V₁ i xy.2)) ≤ B₂₁)
    (h₂₂ : variance (prodDist p q) (fun xy => ∑ i, X i xy.1*Y i xy.2*V₁ i xy.2*V₂ i xy.2) ≤ B₂₂)
    (h₀ : expect (prodDist p q) (fun xy =>
      (∑ i, (d i*X i xy.1+θ i)*(U₁ i xy.1+V₁ i xy.2)*(U₂ i xy.1+V₂ i xy.2))^2) ≤ B₀) :
    variance (prodDist p q) (fun xy =>
      ∑ i, (X i xy.1*Y i xy.2+d i*X i xy.1+θ i)*(U₁ i xy.1+V₁ i xy.2)*(U₂ i xy.1+V₂ i xy.2)) ≤
        5*(B₁₁+B₁₂+B₂₁+B₂₂+B₀) := by
  let μ := prodDist p q
  have hμ : IsPMF μ := hp.prodDist hq
  let f₁₁ (xy : A × B) := ∑ i, X i xy.1*Y i xy.2*U₁ i xy.1*U₂ i xy.1
  let f₁₂ (xy : A × B) := ∑ i, X i xy.1*U₁ i xy.1*(Y i xy.2*V₂ i xy.2)
  let f₂₁ (xy : A × B) := ∑ i, X i xy.1*U₂ i xy.1*(Y i xy.2*V₁ i xy.2)
  let f₂₂ (xy : A × B) := ∑ i, X i xy.1*Y i xy.2*V₁ i xy.2*V₂ i xy.2
  let f₀ (xy : A × B) := ∑ i, (d i*X i xy.1+θ i)*(U₁ i xy.1+V₁ i xy.2)*(U₂ i xy.1+V₂ i xy.2)
  let f : Fin 5 → A × B → ℝ := ![f₁₁,f₁₂,f₂₁,f₂₂,f₀]
  have he (xy : A × B) :
      (∑ i, (X i xy.1*Y i xy.2+d i*X i xy.1+θ i)*(U₁ i xy.1+V₁ i xy.2)*(U₂ i xy.1+V₂ i xy.2)) =
        ∑ j, f j xy := by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
      f,f₁₁,f₁₂,f₂₁,f₂₂,f₀,add_zero,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  have hv₀ : variance μ f₀ ≤ B₀ := by
    rw [variance_eq hμ]
    exact (sub_le_self _ (sq_nonneg _)).trans h₀
  simp_rw [he]
  refine (variance_sum_finite_le hμ f).trans ?_
  simp only [Fintype.card_fin,Nat.cast_ofNat,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Matrix.cons_val_zero,Matrix.cons_val_succ,f,add_zero]
  change variance μ f₁₁ ≤ B₁₁ at h₁₁
  change variance μ f₁₂ ≤ B₁₂ at h₁₂
  change variance μ f₂₁ ≤ B₂₁ at h₂₁
  change variance μ f₂₂ ≤ B₂₂ at h₂₂
  linarith only [h₁₁,h₁₂,h₂₁,h₂₂,hv₀]

end
end DMMAC
