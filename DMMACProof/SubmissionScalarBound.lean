import DMMACProof.SubmissionGaussianComparison
import DMMACProof.GaussianSumCoefficient
import DMMACProof.SubmissionIID
import Mathlib.Analysis.Matrix.PosDef

/-! The scalar upper bound for the weighted Gaussian coefficient in Section II-D. -/
namespace DMMAC.Submission
open Set Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal ProbabilityTheory Matrix
noncomputable section

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev E := EuclideanSpace ℝ (Fin 2)
def weightVector (a : ℝ) : Fin 2 → ℝ := ![1-a,a]
def projectedVariance (V : Mat) (a : ℝ) : ℝ := dotProduct (weightVector a) (V.mulVec (weightVector a))

private theorem proj_nonneg {V : Mat} (hV : V.PosSemidef) (a : ℝ) : 0 ≤ projectedVariance V a := by
  simpa [projectedVariance] using hV.dotProduct_mulVec_nonneg (weightVector a)

private theorem quantile_upper {v : ℝ} (hv : 0 ≤ v) (ε : Ioo (0:ℝ) 1) (b : ℝ)
    (h : 1-ε.1 ≤ (gaussianReal 0 v.toNNReal).real (Ici b)) :
    b ≤ -Real.sqrt v * normalTailInv ε := by
  let T : Mat := diagonal (fun _ => v)
  have hT : T.PosSemidef := PosSemidef.diagonal (fun _ => hv)
  let a : Ioc (0:ℝ) 1 := ⟨1,by norm_num,le_rfl⟩
  by_contra! hg
  have hgt : gaussianCoefficient T ε a < b := by
    simpa [gaussianCoefficient_eq_sum T hT ε a rfl,T] using hg
  have ht := gaussian_sum_tail_lt_of_coefficient_lt T ε a rfl hgt
  have hm := (measurePreserving_eval_multivariateGaussian (μ := (0:E)) (i := 1) hT).map_eq
  have he : (multivariateGaussian (0:E) T).real (sumThreshold b) =
      (gaussianReal 0 v.toNNReal).real (Ici b) := by
    change (multivariateGaussian (0:E) T).real ((fun x => x 1) ⁻¹' Ici b) = _
    rw [Measure.real,← Measure.map_apply (μ := multivariateGaussian (0:E) T)
      (by fun_prop : Measurable (fun x : E => x 1)) measurableSet_Ici,hm]
    simp [T,Measure.real]
  exact (he ▸ ht).not_ge h

theorem gaussianCoefficient_scalar_le (V : Mat) (hV : V.PosSemidef)
    (ε : Ioo (0:ℝ) 1) (a : Ioc (0:ℝ) 1) :
    gaussianCoefficient V ε a ≤ -Real.sqrt (projectedVariance V a.1) * normalTailInv ε := by
  let w : E := WithLp.toLp 2 (weightVector a.1)
  let L := innerSL ℝ w
  let μ := multivariateGaussian (0:E) V
  have hval (x : E) : L x = thresholdObjective a.1 x := by
    simp [L,w,weightVector,innerSL_apply_apply,PiLp.inner_apply,Fin.sum_univ_two,
      RCLike.inner_apply,thresholdObjective,mul_comm]
  have hvar : Var[L;μ] = projectedVariance V a.1 := by
    exact (covarianceBilin_self (μ := μ) IsGaussian.memLp_two_id w).symm.trans
      (covarianceBilin_multivariateGaussian hV w w)
  have hlaw : μ.map L = gaussianReal 0 (projectedVariance V a.1).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, hvar,L.integral_comp_id_comm IsGaussian.integrable_id]
    simp [μ]
  apply (gaussianCoefficient_isLUB V ε a).2
  rintro _ ⟨b,hb,rfl⟩
  apply quantile_upper (proj_nonneg hV _) ε
  rw [← hlaw,Measure.real,Measure.map_apply L.measurable measurableSet_Ici]
  apply hb.trans (measureReal_mono ?_)
  intro x hx
  change thresholdObjective a.1 b ≤ L x
  rw [hval]
  exact add_le_add (mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr a.2.2))
    (mul_le_mul_of_nonneg_left hx.2 a.2.1.le)

private theorem projected_add (M N : Mat) (a : ℝ) :
    projectedVariance (M+N) a = projectedVariance M a + projectedVariance N a := by
  unfold projectedVariance
  rw [add_mulVec,dotProduct_add]

private theorem projected_transverse (a c : ℝ) : projectedVariance (transverseCovariance a c) a = 0 := by
  simp [projectedVariance,transverseCovariance,transverse,weightVector,mulVec,dotProduct,Fin.sum_univ_two]
  ring

/-- For a positive-definite two-by-two covariance, remove a positive amount of
variance in the transverse direction. The weighted marginal stays the same. -/
theorem gaussianCoefficient_scalar_lt (V : Mat) (hV : V.PosDef)
    (ε : Ioo (0:ℝ) 1) (a : Ioc (0:ℝ) 1) (ha : a.1 < 1) :
    gaussianCoefficient V ε a < -Real.sqrt (projectedVariance V a.1) * normalTailInv ε := by
  let s := projectedVariance V a.1
  let w := weightVector a.1
  let u := V.mulVec w
  have hw : w ≠ 0 := by
    intro h
    have hz := congrFun h (1 : Fin 2)
    exact a.2.1.ne' (by simpa [w,weightVector] using hz)
  have hs : 0 < s := by simpa [s,projectedVariance,w] using hV.dotProduct_mulVec_pos hw
  let c : ℝ≥0 := ⟨V.det / s, (div_pos hV.det_pos hs).le⟩
  let M := (1/s) • vecMulVec u u
  have hM : M.PosSemidef := by
    have h : (vecMulVec u u).PosSemidef := by simpa using posSemidef_vecMulVec_self_star u
    exact h.smul (by positivity : 0 ≤ 1/s)
  have hsym : V 1 0 = V 0 1 := by simpa using hV.isHermitian.apply 0 1
  have he : V = M + transverseCovariance a.1 c := by
    ext i j
    change V i j = (1/s)*(u i*u j)+(V.det/s)*transverse a.1 i*transverse a.1 j
    field_simp [hs.ne']
    fin_cases i <;> fin_cases j <;> simp [s,u,w,weightVector,projectedVariance,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.det_fin_two,transverse,hsym] <;> ring
  have hvariance : projectedVariance M a.1 = projectedVariance V a.1 := by
    conv_rhs => rw [he,projected_add,projected_transverse,add_zero]
  have h := transverse_strict M V hM hV.posSemidef a ha ε c (show 0<c from div_pos hV.det_pos hs) he
  exact h.trans_le (hvariance ▸ gaussianCoefficient_scalar_le M hM ε a)

private theorem projected_finite_cov {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (hp : InfoTheory.IsPMF p) (f : Ω → Fin 2 → ℝ) (a : ℝ) :
    projectedVariance (finiteCovariance p f) a =
      InfoTheory.variance p (fun x => thresholdObjective a (f x)) := by
  have hs (x : Ω) : (thresholdObjective a (f x))^2 =
      (1-a)^2 * (f x 0 * f x 0) + (2*(1-a)*a)*(f x 0*f x 1) + a^2*(f x 1*f x 1) := by
    unfold thresholdObjective
    ring
  have hcomm : InfoTheory.expect p (fun x => f x 1 * f x 0) =
      InfoTheory.expect p (fun x => f x 0 * f x 1) := by
    simp_rw [mul_comm (f _ 1) (f _ 0)]
  rw [InfoTheory.variance_eq hp]
  simp_rw [hs]
  simp [projectedVariance,finiteCovariance,Matrix.mulVec,dotProduct,weightVector,
    Fin.sum_univ_two,thresholdObjective,InfoTheory.expect_add,InfoTheory.expect_const_mul,hcomm]
  ring

theorem projectedVariance_at_optimizer {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
    [Nonempty A] [Nonempty B] [Nonempty Y] (W : Channel A B Y) (a : Ioc (0:ℝ) 1)
    {p : A → ℝ} {q : B → ℝ} (h : IsUniqueProductMaximizer W a p q) :
    projectedVariance (dispersion W p q) a.1 =
      InfoTheory.variance (InfoTheory.macJoint p q W.transition) (weightedInformationDensity W a.1 p q) := by
  obtain ⟨c,hc⟩ := optimizer_covariance_correction W a h
  have hv := projected_finite_cov _ (InfoTheory.macJoint_isPMF h.first_pmf h.second_pmf W.stochastic)
    (infoDensity W p q) a.1
  change projectedVariance (dispersion W p q) a.1 =
    InfoTheory.variance _ (fun x => thresholdObjective a.1 (infoDensity W p q x))
  simpa only [hc,projected_add,projected_transverse,add_zero] using hv

/-- Section II-D, the scalar upper bound in terms of the actual one-use information density,
together with strictness when both weights are positive and the dispersion is nonsingular. -/
theorem scalar_bound_at_optimizer {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
    [Nonempty A] [Nonempty B] [Nonempty Y] (W : Channel A B Y) (a : Ioc (0:ℝ) 1)
    {p : A → ℝ} {q : B → ℝ} (h : IsUniqueProductMaximizer W a p q) (ε : Ioo (0:ℝ) 1) :
    let V := dispersion W p q
    let upper := -Real.sqrt (InfoTheory.variance (InfoTheory.macJoint p q W.transition)
      (weightedInformationDensity W a.1 p q)) * normalTailInv ε
    gaussianCoefficient V ε a ≤ upper ∧
      (a.1 < 1 → V.PosDef → gaussianCoefficient V ε a < upper) := by
  dsimp only
  rw [← projectedVariance_at_optimizer W a h]
  exact ⟨gaussianCoefficient_scalar_le _ (dispersion_posSemidef W h.first_pmf h.second_pmf) ε a,
    fun ha hV => gaussianCoefficient_scalar_lt _ hV ε a ha⟩

end
end DMMAC.Submission

