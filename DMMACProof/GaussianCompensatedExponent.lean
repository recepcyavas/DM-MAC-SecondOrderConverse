import DMMACProof.BilinearGaussianCouplingCovariance
import DMMACProof.CompensatedMGF

/-! The actual compensated exponent from the rows of the Gaussian coupling. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory
open Finset hiding expect
open scoped InnerProductSpace
open Classical
noncomputable section
variable {M N D : Type*} [Fintype M] [Fintype N] [Fintype D]
  {p : M → ℝ} {X : M → GaussianVector D}

def gaussianCompensatedExponent (R : GaussianCouplingRows p X) (r : ℝ)
    (w : N → GaussianVector D) (z : M × N) (t : ℝ) : ℝ :=
  t*⟪w z.2,r • X z.1⟫_ℝ - (r^2*‖w z.2‖^2)*t^2/2 +
    scalarCumulantGenerating (R.residualLaw r z.1) (w z.2) t

theorem gaussianCompensatedExponent_analytic (R : GaussianCouplingRows p X)
    (hpos : ∀ m, 0 < p m) (r : ℝ) (w : N → GaussianVector D) (z : M × N) :
    AnalyticAt ℝ (gaussianCompensatedExponent R r w z) 0 := by
  change AnalyticAt ℝ (fun t =>
    (t*⟪w z.2,r • X z.1⟫_ℝ - (r^2*‖w z.2‖^2)*t^2/2) +
      scalarCumulantGenerating (R.residualLaw r z.1) (w z.2) t) 0
  exact (by fun_prop : AnalyticAt ℝ (fun t : ℝ => t*⟪w z.2,r • X z.1⟫_ℝ -
    (r^2*‖w z.2‖^2)*t^2/2) 0).add (R.residual_cgf_analytic z.1 (hpos _) (w z.2) r 0)

theorem gaussianCompensatedExponent_zero (R : GaussianCouplingRows p X)
    (hpos : ∀ m, 0 < p m) (r : ℝ) (w : N → GaussianVector D) (z : M × N) :
    gaussianCompensatedExponent R r w z 0 = 0 := by
  simp [gaussianCompensatedExponent,(R.residual_cgf_derivatives z.1 (hpos _) (w z.2) r).1]

/-- Equation (deconv), before extracting analytic coefficients. -/
theorem gaussianCompensatedExponent_exp_mean (R : GaussianCouplingRows p X)
    (hp : IsPMF p) (hpos : ∀ m, 0 < p m) {q : N → ℝ} (hq : IsPMF q)
    (r : ℝ) (w : N → GaussianVector D) (t : ℝ) :
    expect (prodDist p q) (fun z => Real.exp (gaussianCompensatedExponent R r w z t)) = 1 := by
  let J (z : M × N) := ⟪w z.2,r • X z.1⟫_ℝ
  let s (n : N) := r^2*‖w n‖^2
  let G (z : M × N) (t : ℝ) := mgf (fun x => ⟪w z.2,r • x⟫_ℝ) (R.law z.1) t
  have hGauss (n : N) (t : ℝ) : expect p (fun m => G (m,n) t) = Real.exp (s n*t^2/2) :=
    R.scaled_row_projection_mgf_average hp hpos (w n) r t
  have he (z : M × N) : Real.exp (gaussianCompensatedExponent R r w z t) =
      Real.exp (t*J z - s z.2*t^2/2)*(Real.exp (-t*J z)*G z t) := by
    unfold gaussianCompensatedExponent
    rw [Real.exp_add, R.exp_residual_cgf _ (hpos _)]
  simp_rw [he]
  exact compensated_mgf_identity hq J G s hGauss t

theorem iteratedDeriv_compensation_polynomial (J s : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => t*J-s*t^2/2) 0 =
      (if k=1 then J else if k=2 then -s else 0) := by
  have he : (fun t : ℝ => t*J-s*t^2/2) = fun t => J*t - (s/2)*t^2 := by funext t; ring
  rw [he,iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field]
  have h1 : iteratedDeriv k (fun t : ℝ => t) 0 = if k=1 then (1:ℝ) else 0 := by
    simpa using (iteratedDeriv_fun_pow_zero (n := k) (m := 1) (𝕜 := ℝ))
  rw [h1,iteratedDeriv_fun_pow_zero]
  by_cases hk1 : k=1
  · subst k; simp
  · by_cases hk2 : k=2 <;> simp [hk1,hk2] <;> ring

theorem gaussianCompensatedExponent_derivatives (R : GaussianCouplingRows p X)
    (hpos : ∀ m, 0 < p m) (r : ℝ) (w : N → GaussianVector D) (z : M × N) (k : ℕ) :
    iteratedDeriv k (gaussianCompensatedExponent R r w z) 0 =
      if k=1 then ⟪w z.2,r • X z.1⟫_ℝ
      else if k=2 then -quadEval (R.compensatedMatrix r z.1) (w z.2)
      else iteratedDeriv k (scalarCumulantGenerating (R.residualLaw r z.1) (w z.2)) 0 := by
  let v := w z.2
  let c := scalarCumulantGenerating (R.residualLaw r z.1) v
  let J := ⟪v,r • X z.1⟫_ℝ
  let s := r^2*‖v‖^2
  have ha : ContDiffAt ℝ (k:ℕ) c 0 :=
    (R.residual_cgf_analytic z.1 (hpos _) v r 0).contDiffAt
  change iteratedDeriv k (fun t => (t*J-s*t^2/2)+c t) 0 = _
  rw [iteratedDeriv_fun_add (by fun_prop) ha,iteratedDeriv_compensation_polynomial]
  have hc := R.residual_cgf_derivatives z.1 (hpos _) v r
  by_cases hk : k=1
  · subst k
    simp only [↓reduceIte,iteratedDeriv_one,hc.2.1,add_zero,J,c,v]
  by_cases hk2 : k=2
  · subst k
    have hc' : iteratedDeriv 2 c 0 = quadEval (R.residualCovariance r z.1) v := hc.2.2
    have ht : ¬(2:ℕ)=1 := by decide
    simp only [ht,↓reduceIte,hc']
    have hI : quadEval (r^2 • (1 : Matrix D D ℝ)) v = s := by
      rw [quadEval_eq_dotProduct_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul]
      change _ = r^2*‖v‖^2
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [s,dotProduct,pow_two]
    rw [← hI]
    change _ = -quadEval (R.compensatedMatrix r z.1) v
    unfold GaussianCouplingRows.compensatedMatrix quadEval quadPair
    simp only [Matrix.sub_apply,sub_mul,sum_sub_distrib]
    ring
  · simp [hk,hk2,c,v]

end
end DMMAC
