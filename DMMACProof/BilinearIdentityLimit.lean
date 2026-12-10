import DMMACProof.BilinearLimitFromCoupling
import DMMACProof.BilinearCompensatedVariance
import DMMACProof.BilinearMomentRates
import DMMACProof.CumulantWeightedRates

/-! The sequence limit for the identity-matrix form of the bilinear theorem. -/
namespace DMMAC
open InfoTheory Filter Topology
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section

universe d
variable {M N : ℕ → Type*} {D : ℕ → Type d} [∀ n, Fintype (M n)] [∀ n, Fintype (N n)] [∀ n, Fintype (D n)]

private theorem sqrt_scaled_word_norm {I : Type*} [Fintype I] {n : ℕ} {L : ℝ}
    (hn : 0 < n) (z : EuclideanSpace ℝ I) (h : ‖z‖^2 ≤ L*n) :
    ‖(Real.sqrt (n:ℝ))⁻¹ • z‖^2 ≤ L := by
  have h1 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 ≤ (Real.sqrt (n:ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,mul_pow,inv_pow,Real.sq_sqrt h1.le,← div_eq_inv_mul]
  exact (div_le_iff₀ h1).2 h

private theorem sqrt_scaled_word_center {A I : Type*} [Fintype A] [Fintype I]
    (p : A → ℝ) (Z : A → EuclideanSpace ℝ I) (h : ∀ i, expect p (fun m => Z m i) = 0)
    (c : ℝ) (i : I) :
    expect p (fun m => (c • Z m) i) = 0 := by
  change expect p (fun m => c*Z m i) = _
  rw [expect_const_mul,h,mul_zero]

set_option maxHeartbeats 1300000 in
/-- Coupled finite rows give Lemma 9's qualitative limit for the identity form.
All rate constants are uniform over the input arrays. -/
theorem identity_bilinear_limit_of_rows
    (tr : CaffarelliGaussianTransport.{d}) (conc : GaussianLipschitzConcentration.{d})
    (chen : ChenGaussianCumulantBound.{d})
    (p : ∀ n, M n → ℝ) (q : ∀ n, N n → ℝ) (hp : ∀ n, IsPMF (p n)) (hq : ∀ n, IsPMF (q n))
    (hpos : ∀ n m, 0 < p n m) (X : ∀ n, M n → GaussianVector (D n))
    (R : ∀ n, GaussianCouplingRows (p n) (X n)) (r : ℕ → ℝ)
    (Z : ∀ n, N n → GaussianVector (D n))
    (cD L B₁ B₂ T₀ R₀ v₀ : ℝ) (hcD : 0 ≤ cD) (hL : 0 < L) (hB₁ : 0 < B₁)
    (hB₂ : 0 < B₂) (hT₀ : 0 ≤ T₀) (hR₀ : 0 ≤ R₀) (hr : ∀ n, 0 ≤ r n)
    (hD : ∀ n, (Fintype.card (D n):ℝ) ≤ cD*n)
    (hrate : ∀ n, (r n)^2 = R₀*(logScale n)^5)
    (hX : ∀ n, BilinearVectorBounds (p n) (fun m => r n • X n m) (L*n)
      (B₁*(logScale n)^5) (T₀*(n:ℝ)^(3/4:ℝ)))
    (hZ : ∀ n, BilinearVectorBounds (q n) (Z n) (L*n)
      (B₂*(logScale n)^5) (T₀*(n:ℝ)^(3/4:ℝ)))
    (hcov : ∀ n w, variance (q n) (fun z => ⟪w,Z n z⟫_ℝ) ≤ 2*(B₂*(logScale n)^5)*‖w‖^2)
    (htr : ∀ n (Q : Matrix (D n) (D n) ℝ), Q.IsSymm →
      variance (p n) (fun m => quadPair Q ((R n).compensatedMatrix (r n) m)) ≤
        (2*(T₀*(n:ℝ)^(3/4:ℝ))+4*((r n)^2)^2)*quadFrobSq Q) :
    let μ := fun n => prodDist (p n) (q n)
    let w := fun (n : ℕ) m => (Real.sqrt (n:ℝ))⁻¹ • Z n m
    let J := fun n (z : M n × N n) => ⟪w n z.2,r n • X n z.1⟫_ℝ
    let v := fun n => expect (μ n) (fun z => (J n z)^2)
    (∀ n, v n ≤ v₀) →
    Tendsto (fun n => ‖expectComplex (μ n) (fun z => cf (J n z)) -
      Complex.exp (-(v n:ℂ)/2)‖) atTop (𝓝 0) := by
  intro μ w J v hV₀
  let S := logScale
  let A := fun n (z : M n × N n) => quadEval ((R n).compensatedMatrix (r n) z.1) (w n z.2)
  have hμ (n : ℕ) : IsPMF (μ n) := (hp n).prodDist (hq n)
  have hv0 (n : ℕ) : 0 ≤ v n := expect_nonneg (hμ n).nonneg (fun _ => sq_nonneg _)
  have hv₀ : 0 ≤ v₀ := (hv0 0).trans (hV₀ 0)
  have hM (n : ℕ) : expect (μ n) (A n) = v n :=
    gaussian_compensated_test_mean (R n) (hp n) (hpos n) (r n) (w n)
      (sqrt_scaled_word_center (q n) (Z n) (hZ n).centered _) (hX n).centered
  refine bilinear_limit_of_coupled_rows p q hp hq hpos X R r w v S v₀
    (fun n => ⟨hv0 n,hV₀ n⟩) logScale_ge_one ?_ ?_ ?_
  · let C := Real.sqrt (B₁*L)
    have hC : 0 < C := Real.sqrt_pos.2 (mul_pos hB₁ hL)
    have hCsq : C^2 = B₁*L := Real.sq_sqrt (mul_nonneg hB₁.le hL.le)
    apply momentGrowth_of_mgf μ hμ J S logScale_ge_one C hC 5
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    intro t
    change expect (prodDist (p n) (q n)) _ ≤ _
    rw [expect_prod_snd]
    have hpoint (z : N n) : expect (p n) (fun m => Real.exp (t*J n (m,z))) ≤
        Real.exp ((C*(S n)^5)^2*t^2) := by
      have hw := sqrt_scaled_word_norm hn (Z n z) ((hZ n).norm_sq z)
      have h := (hX n).mgf (t • w n z)
      simp only [real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
      refine h.trans (Real.exp_le_exp.mpr ?_)
      let u := S n
      have hu := logScale_ge_one n
      have hb : 0 ≤ B₁*u^5 := by have : 0 ≤ u := zero_le_one.trans hu; positivity
      have ha := mul_le_mul_of_nonneg_left hw (mul_nonneg hb (sq_nonneg t))
      have hlog := pow_le_pow_right₀ hu (by norm_num : (5:ℕ) ≤ 5*2)
      have hx := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ B₁*L*t^2)
      change B₁*u^5*(t^2*‖w n z‖^2) ≤ (C*u^5)^2*t^2
      rw [mul_pow,hCsq,← pow_mul]
      nlinarith only [ha,hx]
    exact (expect_mono (hq n).nonneg hpoint).trans_eq (expect_const (hq n) _)
  · let C := T₀*cD*R₀^2+4*T₀*B₂*L+8*R₀^2*B₂*L
    apply vanishing_weighted_of_second_moment hμ (fun n z => A n z-v n)
      (R₀*L+v₀) C (by positivity) (by dsimp [C]; positivity) 5 15 (by norm_num : (0:ℝ)<1/4)
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      intro z
      have hw := sqrt_scaled_word_norm hn (Z n z.2) ((hZ n).norm_sq z.2)
      have h := (R n).compensatedMatrix_quadBounds tr conc z.1 (hpos n _) (r n) (w n z.2)
      have hUp := h.2.trans (mul_le_mul_of_nonneg_left hw (sq_nonneg (r n)))
      rw [hrate n] at hUp
      have hu := pow_le_pow_right₀ (logScale_ge_one n) (show 0 ≤ (5:ℕ) by omega)
      have hu' : (1:ℝ) ≤ (logScale n)^5 := by simpa only [pow_zero] using hu
      have h' := mul_le_mul_of_nonneg_left hu' hv₀
      have hv := abs_sub_le (A n z) 0 (v n)
      have hA0 : 0 ≤ A n z := h.1
      have hAup : A n z ≤ R₀*(logScale n)^5*L := hUp
      simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (hv0 n),abs_of_nonneg hA0] at hv
      change |A n z-v n| ≤ _
      nlinarith only [hv,hAup,hV₀ n,h']
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      change expect (μ n) (fun z => (A n z-v n)^2) ≤ _
      rw [← hM n,← variance]
      have h := gaussian_compensated_test_variance (R n) (hp n) (hq n) (hpos n) tr conc n hn (r n) (Z n)
        (show 0 ≤ B₂*(S n)^5 by have := zero_le_one.trans (logScale_ge_one n); positivity)
        (show 0 ≤ T₀*(n:ℝ)^(3/4:ℝ) by positivity)
        (show 0 ≤ 2*(T₀*(n:ℝ)^(3/4:ℝ))+4*((r n)^2)^2 by positivity)
        (hZ n) (hcov n) (htr n)
      rw [hrate] at h
      exact h.trans (compensated_variance_rate_numeric n (by omega) (S n) (Fintype.card (D n))
        L T₀ B₂ R₀ cD (logScale_ge_one n) hcD (by positivity) (hD n)
        hL.le hT₀ hB₂.le hR₀)
  · intro k hk
    choose tensor hLproj hLbound using fun n m =>
      (R n).residual_projection_cumulants tr chen m (r n) (hr n) k hk
    have hTensor (n : ℕ) (m : M n) : ∑ i, (tensor n m i)^2 ≤
        (4*((k-1).factorial:ℝ)^2*R₀^k*cD)*(S n)^(5*k)*(n:ℝ) := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hLbound n m) 2
      change (Real.sqrt (∑ i, (tensor n m i)^2))^2 ≤ _ at h
      rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),mul_pow,mul_pow,mul_pow,
        Real.sq_sqrt (by positivity),← pow_mul, Nat.mul_comm k 2, pow_mul,hrate] at h
      refine h.trans ?_
      calc
        _ ≤ (2:ℝ)^2*((k-1).factorial:ℝ)^2*(R₀*S n^5)^k*(cD*n) :=
          mul_le_mul_of_nonneg_left (hD n) (by
            have := zero_le_one.trans (logScale_ge_one n)
            positivity)
        _ = _ := by rw [mul_pow,← pow_mul]; ring
    have hZnorm (n : ℕ) (m : N n) : ∑ d, (Z n m d)^2 ≤ L*n := by
      rw [← EuclideanSpace.real_norm_sq_eq]
      exact (hZ n).norm_sq m
    have hZmgf (n : ℕ) (u : D n → ℝ) (t : ℝ) :
        expect (q n) (fun m => Real.exp (t*(∑ d, u d*Z n m d))) ≤
          Real.exp ((B₂*(S n)^5)*(∑ d, (u d)^2)*t^2) := by
      let u' : GaussianVector (D n) := WithLp.toLp 2 u
      have h := (hZ n).mgf (t • u')
      have hinner (m : N n) : ⟪t • u', Z n m⟫_ℝ = t*(∑ d, u d*Z n m d) := by
        rw [real_inner_smul_left]
        simp only [u',PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
        congr 1
        apply sum_congr rfl
        intro _ _
        rw [mul_comm]
      have hnorm : ‖t • u'‖^2 = t^2*(∑ d, (u d)^2) := by
        rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,EuclideanSpace.real_norm_sq_eq]
      simp_rw [hinner,hnorm] at h
      simpa only [S,mul_comm,mul_left_comm,mul_assoc] using h
    have h := normalized_cumulant_weighted_moments p q hp hq k hk tensor
      (fun n m d => Z n m d) (4*((k-1).factorial:ℝ)^2*R₀^k*cD) B₂ L
      (by positivity) hB₂ hL (5*k) 5
      (Eventually.of_forall hTensor) (Eventually.of_forall hZnorm) (Eventually.of_forall hZmgf)
    have hExpr (n : ℕ) (z : M n × N n) :
        iteratedDeriv k (scalarCumulantGenerating ((R n).residualLaw (r n) z.1) (w n z.2)) 0 =
          (∑ i : Fin k → D n, tensor n z.1 i*(∏ j, Z n z.2 (i j)))/(Real.sqrt (n:ℝ))^k := by
      rw [hLproj n z.1 (w n z.2)]
      simp_rw [show ∀ d, w n z.2 d = (Real.sqrt (n:ℝ))⁻¹ * Z n z.2 d from fun _ => rfl,
        prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,inv_pow]
      rw [div_eq_inv_mul,mul_sum]
      apply sum_congr rfl
      intro _ _
      ring
    simpa only [hExpr] using h

end
end DMMAC
