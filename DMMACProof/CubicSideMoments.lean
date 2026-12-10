import DMMACProof.CubicFourthMoment
import DMMACProof.CubicNoiseVariance
import DMMACProof.ProductVariance
import DMMACProof.MemorylessMoments

/-! The MGF and moments of a side row after averaging over the codewords. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory
open Finset hiding expect
open scoped ENNReal NNReal
open Classical
noncomputable section

variable {A B Y T : Type*} [Fintype A] [Fintype B] [Fintype Y] [Fintype T]

theorem finite_centered_hoeffding {p : A → ℝ} (hp : IsPMF p) (f : A → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ a, |f a| ≤ c) (t : ℝ) :
    expect p (fun a => Real.exp (t*(f a-expect p f))) ≤ Real.exp (c^2*t^2/2) := by
  letI : MeasurableSpace A := ⊤
  letI : DiscreteMeasurableSpace A := ⟨fun _ => trivial⟩
  let weights : PMF A := PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp.nonneg a),hp.sum_eq_one,ENNReal.ofReal_one])
  let μ : Measure A := weights.toMeasure
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hIntegral (g : A → ℝ) : (∫ a, g a ∂μ) = expect p g := by
    rw [integral_fintype .of_finite]
    unfold expect
    apply sum_congr rfl
    intro a _
    rw [smul_eq_mul,measureReal_def,mul_comm (g a)]
    congr 1
    rw [show μ = weights.toMeasure from rfl,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact ENNReal.toReal_ofReal (hp.nonneg a)
  have hm : AEMeasurable f μ := Measurable.of_discrete.aemeasurable
  have h := hasSubgaussianMGF_of_mem_Icc (a := -c) (b := c) hm
    (Filter.Eventually.of_forall (fun a => abs_le.1 (hf a)))
  have h' := h.mgf_le t
  rw [mgf,hIntegral,hIntegral] at h'
  refine h'.trans_eq ?_
  congr 1
  change ((↑‖c - -c‖₊:ℝ)/2)^2*t^2/2 = _
  rw [coe_nnNorm,Real.norm_eq_abs,abs_of_nonneg (by linarith only [hc])]
  ring

/-- Independent centered one-letter noises share the weighted Hoeffding
bound, even when their row probabilities depend on the messages. -/
theorem product_linear_mgf {p : T → Y → ℝ} (hp : ∀ i, IsPMF (p i))
    (f : T → Y → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i y, |f i y| ≤ c)
    (w : T → ℝ) (t : ℝ) :
    expect (prodPMF p) (fun y => Real.exp (t*∑ i, w i*(f i (y i)-expect (p i) (f i)))) ≤
      Real.exp ((c^2*∑ i, (w i)^2)*t^2/2) := by
  let g (i : T) (y : Y) := Real.exp ((t*w i)*(f i y-expect (p i) (f i)))
  have hprod (x : T → Y) : Real.exp (t*∑ i, w i*(f i (x i)-expect (p i) (f i))) =
      ∏ i, g i (x i) := by
    simp only [g,mul_sum,mul_assoc,Real.exp_sum]
  have hfactor : expect (prodPMF p) (fun x => ∏ i, g i (x i)) = ∏ i, expect (p i) (g i) := by
    unfold expect prodPMF
    simp only [← prod_mul_distrib]
    exact (Fintype.prod_sum (fun i y => g i y*p i y)).symm
  simp_rw [hprod]
  rw [hfactor]
  calc
    _ ≤ ∏ i, Real.exp (c^2*(t*w i)^2/2) := by
      apply prod_le_prod₀
      · intro i _
        exact InfoTheory.expect_nonneg (hp i).nonneg (fun y => (Real.exp_pos _).le)
      · intro i _
        exact finite_centered_hoeffding (hp i) (f i) hc (hf i) (t*w i)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      simp only [mul_pow,mul_sum,sum_mul,div_eq_mul_inv]
      exact sum_congr rfl fun i _ => by ring

/-- Adding the two independent conditional means to the channel noise
adds their three MGF proxies. This is the finite mixed law used in (102). -/
theorem side_row_mgf
    {p : A → ℝ} {q : B → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (K : A × B → Y → ℝ) (_hK : IsChannel K) (g : Y → ℝ)
    (X : A → ℝ) (Z : B → ℝ) {b₀ b₁ b₂ : ℝ}
    (hm : ∀ m, expect (K m) g = X m.1 + Z m.2)
    (h₀ : ∀ m t, expect (K m) (fun y => Real.exp (t*(g y-expect (K m) g))) ≤ Real.exp (b₀*t^2))
    (h₁ : ∀ t, expect p (fun x => Real.exp (t*X x)) ≤ Real.exp (b₁*t^2))
    (h₂ : ∀ t, expect q (fun z => Real.exp (t*Z z)) ≤ Real.exp (b₂*t^2))
    (t : ℝ) :
    expect (jointOf (prodDist p q) K) (fun z => Real.exp (t*g z.2)) ≤ Real.exp ((b₀+b₁+b₂)*t^2) := by
  rw [finite_joint_expect]
  have hn (m : A × B) : expect (K m) (fun y => Real.exp (t*g y)) ≤
      Real.exp (b₀*t^2)*Real.exp (t*X m.1)*Real.exp (t*Z m.2) := by
    have he (y : Y) : t*g y = t*X m.1+t*Z m.2+t*(g y-expect (K m) g) := by
      rw [hm m]
      ring
    simp_rw [he,Real.exp_add,expect_const_mul]
    exact (mul_le_mul_of_nonneg_left (h₀ m t)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq (by ring)
  refine (expect_mono (hp.prodDist hq).nonneg hn).trans ?_
  rw [expect_prod_fst]
  simp_rw [expect_const_mul]
  have he (x : A) : Real.exp (b₀*t^2)*Real.exp (t*X x)*expect q (fun z => Real.exp (t*Z z)) =
      (Real.exp (b₀*t^2)*expect q (fun z => Real.exp (t*Z z)))*Real.exp (t*X x) := by ring
  simp_rw [he,expect_const_mul]
  calc
    _ ≤ (Real.exp (b₀*t^2)*Real.exp (b₂*t^2))*Real.exp (b₁*t^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (h₂ t) (Real.exp_pos _).le) (h₁ t)
        (InfoTheory.expect_nonneg hp.nonneg (fun _ => (Real.exp_pos _).le))
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- With the side outputs fixed, the compensated cubic exponential is
a centered Hoeffding bound on the independent anchor outputs. -/
theorem cubic_compensated_product_mgf {p : T → Y → ℝ}
    (hp : ∀ i, IsPMF (p i)) {q : A → ℝ} {r : B → ℝ}
    (hq : IsPMF q) (hr : IsPMF r)
    (f : T → Y → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i y, |f i y| ≤ c)
    (U : T → A → ℝ) (V : T → B → ℝ) (t : ℝ) :
    let R := fun (i : T) (y : T → Y) => f i (y i)-expect (p i) (f i)
    expect (prodDist (prodPMF p) (prodDist q r)) (fun y => Real.exp
      (t*cubicReadout R U V y-(t^2*c^2/2)*∑ i, (U i y.2.1)^2*(V i y.2.2)^2)) ≤ 1 := by
  intro R
  rw [expect_prod_snd,← expect_const (hq.prodDist hr) 1]
  apply expect_mono (hq.prodDist hr).nonneg
  intro y
  let w (i : T) := U i y.1 * V i y.2
  let a := (t^2*c^2/2) * ∑ i, (U i y.1)^2*(V i y.2)^2
  have he (x : T → Y) : cubicReadout R U V (x,y) =
      ∑ i, w i*(f i (x i)-expect (p i) (f i)) := by
    unfold cubicReadout
    apply sum_congr rfl
    intro i _
    dsimp [w,R]
    ring
  have ha : (c^2*∑ i, (w i)^2)*t^2/2 = a := by
    simp only [a,w,mul_pow]
    ring
  have hm := product_linear_mgf hp f hc hf w t
  rw [ha] at hm
  change expect (prodPMF p) (fun x => Real.exp (t*cubicReadout R U V (x,y)-a)) ≤ 1
  have hfactor (x : T → Y) :
      Real.exp (t*cubicReadout R U V (x,y)-a) =
        Real.exp (-a) * Real.exp (t*∑ i, w i*(f i (x i)-expect (p i) (f i))) := by
    rw [he,sub_eq_add_neg,Real.exp_add,mul_comm]
  simp_rw [hfactor,expect_const_mul]
  exact (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans_eq (by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])

end
end DMMAC
