import DMMACProof.BilinearIdentityLimit
import DMMACProof.BilinearGaussianCouplingTrace

/-! Instantiate the identity sequence proof with the published Gaussian coupling inputs. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory Filter Topology
open Finset hiding expect
open scoped InnerProductSpace Matrix.Norms.L2Operator
open Classical
noncomputable section
universe u a b
variable {M : ℕ → Type a} {N : ℕ → Type b} {D : ℕ → Type u}
  [∀ n, Fintype (M n)] [∀ n, Fintype (N n)] [∀ n, Fintype (D n)]

set_option maxHeartbeats 1300000 in
/-- Qualitative convergence for the inner-product form, with the literature
coupling and comparison inputs as separate theorem parameters. -/
theorem identity_bilinear_sequence_limit
    (comp : VanHandelGaussianComparison.{u,a}) (hua : HuaGaussianDensityCoupling.{u,a})
    (tr : CaffarelliGaussianTransport.{u}) (conc : GaussianLipschitzConcentration.{u})
    (chen : ChenGaussianCumulantBound.{u})
    (hGauss : ∀ n (Q : Matrix (D n) (D n) ℝ), Q.IsSymm →
      Var[quadEval Q; stdGaussian (GaussianVector (D n))] = 2*quadFrobSq Q)
    (p : ∀ n, M n → ℝ) (q : ∀ n, N n → ℝ) (hp : ∀ n, IsPMF (p n)) (hq : ∀ n, IsPMF (q n))
    (hpos : ∀ n m, 0 < p n m)
    (U : ∀ n, M n → GaussianVector (D n)) (Z : ∀ n, N n → GaussianVector (D n))
    (cD L B₁ B₂ T₀ v₀ : ℝ) (hcD : 0 ≤ cD) (hL : 0 < L) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hT : 0 ≤ T₀)
    (hD : ∀ n, (Fintype.card (D n):ℝ) ≤ cD*n)
    (hU : ∀ n, BilinearVectorBounds (p n) (U n) (L*n) (B₁*(logScale n)^5) (T₀*(n:ℝ)^(3/4:ℝ)))
    (hZ : ∀ n, BilinearVectorBounds (q n) (Z n) (L*n) (B₂*(logScale n)^5) (T₀*(n:ℝ)^(3/4:ℝ)))
    (hCov : ∀ n w, InfoTheory.variance (q n) (fun z => ⟪w,Z n z⟫_ℝ) ≤ 2*(B₂*(logScale n)^5)*‖w‖^2) :
    let μ := fun n => prodDist (p n) (q n)
    let J := fun n (z : M n × N n) => ⟪Z n z.2,U n z.1⟫_ℝ/Real.sqrt (n:ℝ)
    let v := fun n => expect (μ n) (fun z => (J n z)^2)
    (∀ n, v n ≤ v₀) →
    Tendsto (fun n => ‖expectComplex (μ n) (fun z => cf (J n z)) -
      Complex.exp (-(v n:ℂ)/2)‖) atTop (𝓝 0) := by
  intro μ J v hv
  obtain ⟨c,hc,H⟩ := finite_gaussian_coupling comp hua
  let B (n : ℕ) := B₁*(logScale n)^5
  let ρ (n : ℕ) := 2*c*Real.sqrt (2*B n)
  have hB (n : ℕ) : 0 < B n := by
    exact mul_pos hB₁ (pow_pos (zero_lt_one.trans_le (logScale_ge_one n)) _)
  have hρ (n : ℕ) : 0 < ρ n := by
    dsimp [ρ]
    have hc' : 0 < c := zero_lt_one.trans_le hc
    have hb' := hB n
    positivity
  let X (n : ℕ) (m : M n) := (ρ n)⁻¹ • U n m
  have hX (n : ℕ) (m : M n) : ρ n • X n m = U n m := by
    rw [show X n m = (ρ n)⁻¹ • U n m from rfl,smul_smul, mul_inv_cancel₀ (hρ n).ne',one_smul]
  have hR (n : ℕ) : Nonempty (GaussianCouplingRows (p n) (X n)) := by
    refine H (D n) (M n) (p n) (U n) (B n) (hp n) (hpos n) ?_ (hB n) ?_
    · ext i
      simp only [WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,WithLp.ofLp_zero,Pi.zero_apply]
      simpa only [expect,mul_comm] using (hU n).centered i
    · intro w t
      have h := (hU n).mgf (t • w)
      simpa only [B,real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
        mul_assoc,mul_left_comm,mul_comm] using h
  let R (n : ℕ) : GaussianCouplingRows (p n) (X n) := Classical.choice (hR n)
  let R₀ := 8*c^2*B₁
  have hρ2 (n : ℕ) : (ρ n)^2 = R₀*(logScale n)^5 := by
    dsimp [ρ,R₀]
    rw [mul_pow,mul_pow,Real.sq_sqrt (by have := (hB n).le; positivity)]
    dsimp [B]
    ring
  have hTrace (n : ℕ) (Q : Matrix (D n) (D n) ℝ) (hQ : Q.IsSymm) :
      InfoTheory.variance (p n) (fun m => quadPair Q ((R n).compensatedMatrix (ρ n) m)) ≤
        (2*(T₀*(n:ℝ)^(3/4:ℝ))+4*((ρ n)^2)^2)*quadFrobSq Q := by
    have ht := (R n).compensatedMatrix_trace_variance (hp n) (hpos n) Q (ρ n) (T₀*(n:ℝ)^(3/4:ℝ))
      (hGauss n Q hQ) (by simpa only [hX] using (hU n).quadratic_variance Q hQ)
    exact ht.trans_eq (by ring)
  have hu (n : ℕ) : BilinearVectorBounds (p n) (fun m => ρ n • X n m) (L*n)
      (B₁*(logScale n)^5) (T₀*(n:ℝ)^(3/4:ℝ)) := by simpa only [hX] using hU n
  have hJ (n : ℕ) (z : M n × N n) :
      ⟪(Real.sqrt (n:ℝ))⁻¹ • Z n z.2,ρ n • X n z.1⟫_ℝ = J n z := by
    rw [hX,real_inner_smul_left]
    exact (div_eq_inv_mul _ _).symm
  have h := identity_bilinear_limit_of_rows tr conc chen p q hp hq hpos X R ρ Z
    cD L B₁ B₂ T₀ R₀ v₀ hcD hL hB₁ hB₂ hT (by dsimp [R₀]; positivity)
    (fun n => (hρ n).le) hD hρ2 hu hZ hCov hTrace
  simp_rw [hJ] at h
  exact h hv

/-- The rectangular bilinear form reduces to the inner-product limit by
applying its matrix to the second vector. -/
theorem rectangular_bilinear_sequence_limit
    {D₂ : ℕ → Type u} [∀ n, Fintype (D₂ n)]
    (comp : VanHandelGaussianComparison.{u,a}) (hua : HuaGaussianDensityCoupling.{u,a})
    (tr : CaffarelliGaussianTransport.{u}) (conc : GaussianLipschitzConcentration.{u})
    (chen : ChenGaussianCumulantBound.{u})
    (hGauss : ∀ n (Q : Matrix (D n) (D n) ℝ), Q.IsSymm →
      Var[quadEval Q; stdGaussian (GaussianVector (D n))] = 2*quadFrobSq Q)
    (p : ∀ n, M n → ℝ) (q : ∀ n, N n → ℝ) (hp : ∀ n, IsPMF (p n)) (hq : ∀ n, IsPMF (q n))
    (hpos : ∀ n m, 0 < p n m)
    (U : ∀ n, M n → GaussianVector (D n)) (Z : ∀ n, N n → GaussianVector (D₂ n))
    (H : ∀ n, Matrix (D n) (D₂ n) ℝ) (cH cD L B₁ B₂ T₀ v₀ : ℝ)
    (hcH : 1 ≤ cH) (hcD : 0 ≤ cD) (hL : 0 < L) (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hT : 0 ≤ T₀)
    (hH : ∀ n, ‖H n‖ ≤ cH) (hD : ∀ n, (Fintype.card (D n):ℝ) ≤ cD*n)
    (hU : ∀ n, BilinearVectorBounds (p n) (U n) (L*n) (B₁*(logScale n)^5) (T₀*(n:ℝ)^(3/4:ℝ)))
    (hZ : ∀ n, BilinearVectorBounds (q n) (Z n) (L*n) (B₂*(logScale n)^5) (T₀*(n:ℝ)^(3/4:ℝ)))
    (hCov : ∀ n w, InfoTheory.variance (q n) (fun z => ⟪w,Z n z⟫_ℝ) ≤ 2*(B₂*(logScale n)^5)*‖w‖^2) :
    let μ := fun n => prodDist (p n) (q n)
    let J := fun n (z : M n × N n) => ⟪matrixImage (H n) (Z n z.2),U n z.1⟫_ℝ/Real.sqrt (n:ℝ)
    let v := fun n => expect (μ n) (fun z => (J n z)^2)
    (∀ n, v n ≤ v₀) →
    Tendsto (fun n => ‖expectComplex (μ n) (fun z => cf (J n z)) -
      Complex.exp (-(v n:ℂ)/2)‖) atTop (𝓝 0) := by
  intro μ J v hv
  let W (n : ℕ) (z : N n) := matrixImage (H n) (Z n z)
  have hc : 0 < cH := zero_lt_one.trans_le hcH
  have hc2 : 1 ≤ cH^2 := one_le_pow₀ hcH
  have hc4 : 1 ≤ cH^4 := one_le_pow₀ hcH
  have hb₂ (n : ℕ) : 0 ≤ B₂*(logScale n)^5 := by
    have := zero_le_one.trans (logScale_ge_one n)
    positivity
  have ht (n : ℕ) : 0 ≤ T₀*(n:ℝ)^(3/4:ℝ) := by positivity
  have hU' (n : ℕ) : BilinearVectorBounds (p n) (U n) ((L*cH^2)*n)
      (B₁*(logScale n)^5) ((T₀*cH^4)*(n:ℝ)^(3/4:ℝ)) := by
    apply (hU n).mono _ le_rfl _
    · calc _ ≤ (L*n)*cH^2 := le_mul_of_one_le_right (by positivity) hc2
           _ = _ := by ring
    · calc _ ≤ (T₀*(n:ℝ)^(3/4:ℝ))*cH^4 := le_mul_of_one_le_right (ht n) hc4
           _ = _ := by ring
  have hZ' (n : ℕ) : BilinearVectorBounds (q n) (W n) ((L*cH^2)*n)
      ((B₂*cH^2)*(logScale n)^5) ((T₀*cH^4)*(n:ℝ)^(3/4:ℝ)) := by
    apply (bilinearVectorBounds_image (hb₂ n) (ht n) (hZ n) (H n)).mono
    · calc _ ≤ (L*n)*cH^2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hH n) 2) (by positivity)
           _ = _ := by ring
    · calc _ ≤ (B₂*(logScale n)^5)*cH^2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hH n) 2) (hb₂ n)
           _ = _ := by ring
    · calc _ ≤ (T₀*(n:ℝ)^(3/4:ℝ))*cH^4 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hH n) 4) (ht n)
           _ = _ := by ring
  have hCov' (n : ℕ) (w : GaussianVector (D n)) :
      InfoTheory.variance (q n) (fun z => ⟪w,W n z⟫_ℝ) ≤
        2*((B₂*cH^2)*(logScale n)^5)*‖w‖^2 := by
    have h := matrixImage_covariance_bound (H n) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hb₂ n)) (hCov n) w
    apply h.trans
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hH n) 2) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hb₂ n))) (sq_nonneg _)).trans_eq ?_
    ring
  exact identity_bilinear_sequence_limit comp hua tr conc chen hGauss
    p q hp hq hpos U W cD (L*cH^2) B₁ (B₂*cH^2) (T₀*cH^4) v₀ hcD
      (by positivity) hB₁ (by positivity) (by positivity) hD hU' hZ' hCov' hv

end
end DMMAC
