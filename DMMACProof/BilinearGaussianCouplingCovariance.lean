import DMMACProof.BilinearGaussianCouplingCumulants
import DMMACProof.OffBlockOperator
import DMMACProof.FiniteCovarianceBounds

/-! The matrix A in Appendix C is formed from the actual conditional row covariance. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory
open Finset hiding expect
open scoped BigOperators InnerProductSpace NNReal
noncomputable section
universe u v

variable {M : Type v} {D : Type u} [Fintype M] [Fintype D] {p : M → ℝ}
  {X : M → GaussianVector D}

private theorem coordinate_memLp {μ : Measure (GaussianVector D)} (h : MemLp id 2 μ) (i : D) :
    MemLp (fun x : GaussianVector D => x i) 2 μ := (h.eval_piLp i)

private theorem coordinate_row_average (R : GaussianCouplingRows p X) (m : M) (hm : 0 < p m) (i : D) :
    (∫ x, x i ∂(R.law m)) = (X m) i := by
  letI := R.probability m
  have hr := R.row_memLp_two m hm
  change (∫ x, (EuclideanSpace.proj i) (id x) ∂(R.law m)) = _
  rw [(EuclideanSpace.proj i).integral_comp_comm (hr.integrable (by norm_num))]
  change (EuclideanSpace.proj i) (∫ x, x ∂(R.law m)) = _
  rw [R.mean]
  rfl

/-- The covariance of r times the residual in row m. The centering by the
conditional mean leaves covariance unchanged. -/
def GaussianCouplingRows.residualCovariance (R : GaussianCouplingRows p X) (r : ℝ) (m : M) :
    Matrix D D ℝ :=
  Matrix.of fun i j => r^2 * cov[fun x : GaussianVector D => x i, fun x => x j; R.law m]

/-- The uncentered second moment of the scaled Gaussian row. -/
def GaussianCouplingRows.scaledSecondMoment (R : GaussianCouplingRows p X) (r : ℝ) (m : M) :
    Matrix D D ℝ :=
  Matrix.of fun i j => r^2 * ∫ x, x i*x j ∂(R.law m)

/-- Covariance in the explicit raw-moment form used for the finite mixture calculation. -/
theorem GaussianCouplingRows.residualCovariance_eq_second (R : GaussianCouplingRows p X)
    (m : M) (hm : 0 < p m) (r : ℝ) (i j : D) :
    R.residualCovariance r m i j =
      R.scaledSecondMoment r m i j - (r • X m) i*(r • X m) j := by
  letI := R.probability m
  have hr := R.row_memLp_two m hm
  simp only [GaussianCouplingRows.residualCovariance,GaussianCouplingRows.scaledSecondMoment,
    Matrix.of_apply,covariance_eq_sub (coordinate_memLp hr i) (coordinate_memLp hr j),
    coordinate_row_average R m hm,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  ring

/-- The matrix entries are the covariances under the actual translated and scaled row law. -/
theorem GaussianCouplingRows.residualCovariance_eq_covariance (R : GaussianCouplingRows p X)
    (m : M) (hm : 0 < p m) (r : ℝ) (i j : D) :
    R.residualCovariance r m i j =
      cov[fun x : GaussianVector D => x i, fun x => x j; R.residualLaw r m] := by
  letI := R.probability m
  have hh := R.row_memLp_two m hm
  have hi := (coordinate_memLp hh i).integrable (by norm_num)
  have hj := (coordinate_memLp hh j).integrable (by norm_num)
  rw [GaussianCouplingRows.residualLaw, covariance_map_fun (by fun_prop) (by fun_prop) (by fun_prop)]
  simp only [GaussianCouplingRows.residualCovariance,Matrix.of_apply,WithLp.ofLp_smul,Pi.smul_apply,
    smul_eq_mul,WithLp.ofLp_sub,Pi.sub_apply]
  rw [covariance_const_mul_left,covariance_const_mul_right,
    covariance_sub_const_left hi,covariance_sub_const_right hj]
  ring


private theorem variance_row_quad (R : GaussianCouplingRows p X) (r : ℝ)
    (m : M) (hm : 0 < p m) (v : GaussianVector D) :
    quadEval (R.residualCovariance r m) v = r^2*Var[fun x => ⟪v,x⟫_ℝ; R.law m] := by
  letI := R.probability m
  have hr := R.row_memLp_two m hm
  have hi : (fun x : GaussianVector D => WithLp.toLp 2 (fun i : D => x i)) = id := by
    funext x
    ext i
    rfl
  have h := covarianceBilin_apply_pi (μ := R.law m) (fun i => coordinate_memLp hr i) v v
  rw [hi,Measure.map_id,covarianceBilin_self hr] at h
  rw [h]
  unfold quadEval quadPair quadOuter GaussianCouplingRows.residualCovariance
  simp only [Matrix.of_apply,Fintype.sum_prod_type]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- The input of the compensated quadratic calculation, defined exactly as in (Amat). -/
def GaussianCouplingRows.compensatedMatrix [DecidableEq D] (R : GaussianCouplingRows p X)
    (r : ℝ) (m : M) : Matrix D D ℝ :=
  r^2 • (1 : Matrix D D ℝ) - R.residualCovariance r m

theorem GaussianCouplingRows.compensatedMatrix_symm [DecidableEq D] (R : GaussianCouplingRows p X)
    (r : ℝ) (m : M) : (R.compensatedMatrix r m).IsSymm := by
  ext i j
  simp only [GaussianCouplingRows.compensatedMatrix, GaussianCouplingRows.residualCovariance,
    Matrix.transpose_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.of_apply]
  by_cases he : i = j
  · subst j; rfl
  · simp only [he,Ne.symm he,↓reduceIte]
    rw [covariance_comm]

theorem GaussianCouplingRows.compensatedMatrix_quadBounds [DecidableEq D] (R : GaussianCouplingRows p X)
    (hTransport : CaffarelliGaussianTransport.{u}) (hConcentration : GaussianLipschitzConcentration.{u})
    (m : M) (hm : 0 < p m) (r : ℝ) (v : GaussianVector D) :
    let A := R.compensatedMatrix r m
    0 ≤ quadEval A v ∧ quadEval A v ≤ r^2*‖v‖^2 := by
  intro A
  have hsub : quadEval A v = r^2*‖v‖^2-quadEval (R.residualCovariance r m) v := by
    have h : quadEval (r^2 • (1 : Matrix D D ℝ)) v = r^2*‖v‖^2 := by
      rw [quadEval_eq_dotProduct_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
        dotProduct_smul,EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct,pow_two]
    rw [← h]
    unfold A GaussianCouplingRows.compensatedMatrix quadEval quadPair
    simp only [Matrix.sub_apply,sub_mul,sum_sub_distrib]
  have hcap := R.row_projection_variance_le hTransport hConcentration m hm v
  have hv0 : 0 ≤ Var[fun x => ⟪v,x⟫_ℝ; R.law m] := ProbabilityTheory.variance_nonneg _ _
  rw [hsub,variance_row_quad R r m hm v]
  constructor
  · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hcap (sq_nonneg r))
  · exact sub_le_self _ (mul_nonneg (sq_nonneg r) hv0)

private theorem standardGaussian_coordinate_second [DecidableEq D] (i j : D) :
    (∫ x : GaussianVector D, x i*x j ∂(stdGaussian (GaussianVector D))) =
      (1 : Matrix D D ℝ) i j := by
  have hi (i : D) : (∫ x : GaussianVector D, x i ∂(stdGaussian (GaussianVector D))) = 0 := by
    let L : GaussianVector D →L[ℝ] ℝ := EuclideanSpace.proj i
    change (∫ x, L (id x) ∂(stdGaussian (GaussianVector D))) = 0
    rw [L.integral_comp_comm (IsGaussian.integrable_id (μ := stdGaussian (GaussianVector D)))]
    change L (∫ x, x ∂(stdGaussian (GaussianVector D))) = 0
    rw [integral_id_stdGaussian,map_zero]
  have h := covariance_eval_multivariateGaussian
    (μ := (0 : GaussianVector D)) (S := (1 : Matrix D D ℝ)) Matrix.PosSemidef.one i j
  rw [multivariateGaussian_zero_one] at h
  let μ := stdGaussian (GaussianVector D)
  have hLP : MemLp (id : GaussianVector D → GaussianVector D) 2 μ :=
    IsGaussian.memLp_two_id (μ := μ)
  have hci : MemLp (fun x : GaussianVector D => x i) 2 μ := coordinate_memLp hLP i
  have hcj : MemLp (fun x : GaussianVector D => x j) 2 μ := coordinate_memLp hLP j
  change cov[fun x : GaussianVector D => x i, fun x => x j; μ] = _ at h
  rw [covariance_eq_sub hci hcj] at h
  change (∫ x : GaussianVector D, x i*x j ∂μ) -
    (∫ x : GaussianVector D, x i ∂μ)*(∫ x : GaussianVector D, x j ∂μ) = _ at h
  simpa only [μ,hi,zero_mul,sub_zero] using h


theorem GaussianCouplingRows.scaledSecondMoment_average [DecidableEq D]
    (R : GaussianCouplingRows p X) (hp : IsPMF p) (hpos : ∀ m, 0 < p m)
    (r : ℝ) (i j : D) :
    expect p (fun m => R.scaledSecondMoment r m i j) = (r^2 • (1:Matrix D D ℝ)) i j := by
  have hI (m : M) : Integrable (fun x : GaussianVector D => x i*x j) (R.law m) := by
    have h := R.row_memLp_two m (hpos m)
    exact (coordinate_memLp h i).integrable_mul (coordinate_memLp h j)
  simp only [GaussianCouplingRows.scaledSecondMoment,Matrix.of_apply,expect_const_mul,Matrix.smul_apply,
    smul_eq_mul]
  rw [← integral_finiteGaussianMixture R hp _ hI,standardGaussian_coordinate_second]

/-- Equation (Amean), with the same finite covariance used for the codebook vectors. -/
theorem GaussianCouplingRows.compensatedMatrix_average [DecidableEq D]
    (R : GaussianCouplingRows p X) (hp : IsPMF p) (hpos : ∀ m, 0 < p m)
    (r : ℝ) (hX : ∀ i, expect p (fun m => (r • X m) i) = 0) (i j : D) :
    expect p (fun m => R.compensatedMatrix r m i j) =
      finiteCovariance p (fun m i => (r • X m) i) i j := by
  simp only [GaussianCouplingRows.compensatedMatrix,Matrix.sub_apply,
    GaussianCouplingRows.residualCovariance_eq_second R _ (hpos _),expect_sub,expect_const hp,
    R.scaledSecondMoment_average hp hpos,finiteCovariance,Matrix.of_apply,hX]
  ring

/-- Centering the martingale row removes its vector mean. -/
theorem GaussianCouplingRows.residual_integral_id (R : GaussianCouplingRows p X)
    (m : M) (hm : 0 < p m) (r : ℝ) :
    (∫ x, x ∂(R.residualLaw r m)) = 0 := by
  letI := R.probability m
  have hr : Integrable id (R.law m) := (R.row_memLp_two m hm).integrable (by norm_num)
  rw [GaussianCouplingRows.residualLaw,integral_map (by fun_prop) (by fun_prop),
    integral_smul,integral_sub (show Integrable (fun x => x) (R.law m) from hr) (integrable_const _),
    R.mean,integral_const]
  simp

/-- The first two derivatives of the scalar log MGF are its zero mean and
its actual directional covariance, respectively. -/
theorem GaussianCouplingRows.residual_cgf_derivatives (R : GaussianCouplingRows p X)
    (m : M) (hm : 0 < p m) (w : GaussianVector D) (r : ℝ) :
    let F := scalarCumulantGenerating (R.residualLaw r m) w
    F 0 = 0 ∧ deriv F 0 = 0 ∧ iteratedDeriv 2 F 0 = quadEval (R.residualCovariance r m) w := by
  intro F
  let μ := R.residualLaw r m
  let f (x : GaussianVector D) := ⟪w,x⟫_ℝ
  let H : GaussianVector D →L[ℝ] ℝ := innerSL ℝ w
  letI : IsProbabilityMeasure (R.law m) := R.probability m
  letI : IsProbabilityMeasure μ := by unfold μ GaussianCouplingRows.residualLaw; infer_instance
  have hmem : MemLp id 2 μ := by
    unfold μ GaussianCouplingRows.residualLaw
    rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
    exact (((R.row_memLp_two m hm).sub (memLp_const _)).const_smul r)
  have hmean : ∫ x, f x ∂μ = 0 := by
    change (∫ x, H (id x) ∂μ) = _
    rw [H.integral_comp_comm (hmem.integrable (by norm_num))]
    change H (∫ x, x ∂(R.residualLaw r m)) = _
    rw [R.residual_integral_id m hm r,map_zero]
  have hi := R.residual_projection_integrableExpSet m hm w r
  have hI : 0 ∈ interior (integrableExpSet f μ) := by
    change 0 ∈ interior (integrableExpSet (fun x => ⟪w,x⟫_ℝ) (R.residualLaw r m))
    rw [hi,interior_univ]
    exact Set.mem_univ _
  change cgf f μ 0 = 0 ∧ deriv (cgf f μ) 0 = 0 ∧ iteratedDeriv 2 (cgf f μ) 0 = _
  refine ⟨by simp [cgf,mgf], by rw [deriv_cgf_zero hI,hmean,zero_div], ?_⟩
  have htwo : iteratedDeriv 2 (cgf f μ) 0 = Var[f; μ] := by
    rw [iteratedDeriv_two_cgf_eq_integral hI,deriv_cgf_zero hI,hmean,
      variance_eq_integral (by fun_prop : AEMeasurable f μ)]
    simp [mgf,hmean]
  rw [htwo,variance_row_quad R r m hm w]
  unfold μ GaussianCouplingRows.residualLaw
  rw [variance_map (by fun_prop) (by fun_prop)]
  change Var[fun x => ⟪w,r • (x-X m)⟫_ℝ; R.law m] = _
  simp only [inner_sub_right,real_inner_smul_right]
  rw [variance_const_mul,variance_sub_const (by fun_prop)]


/-- The square of the Frobenius norm of A is at most the dimension times the
square of its operator bound. -/
theorem GaussianCouplingRows.compensatedMatrix_frob_bound [DecidableEq D]
    (R : GaussianCouplingRows p X) (hTransport : CaffarelliGaussianTransport.{u})
    (hConcentration : GaussianLipschitzConcentration.{u}) (m : M) (hm : 0 < p m) (r : ℝ) :
    quadFrobSq (R.compensatedMatrix r m) ≤ (Fintype.card D:ℝ)*(r^2)^2 := by
  let A := R.compensatedMatrix r m
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let B := EuclideanSpace.basisFun D ℝ
  have hnorm : ‖T‖ ≤ r^2 := opNorm_le_of_quadBounds
    (R.compensatedMatrix_symm r m) (sq_nonneg r) (fun v => by
      have h := R.compensatedMatrix_quadBounds hTransport hConcentration m hm r v
      rw [abs_of_nonneg h.1]
      exact h.2)
  have hB (j : D) : ‖B j‖ = 1 := B.norm_eq_one j
  have he (i j : D) : T (B j) i = A i j := by
    change A.mulVec (fun k => B j k) i = _
    simp [B,EuclideanSpace.basisFun_apply,Matrix.mulVec,dotProduct,PiLp.single_apply,mul_ite]
  have hj (j : D) : (∑ i, (A i j)^2) ≤ (r^2)^2 := by
    have ht := T.le_opNorm (B j)
    rw [hB,mul_one] at ht
    have h := pow_le_pow_left₀ (norm_nonneg _) (ht.trans hnorm) 2
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa only [he] using h
  change quadFrobSq A ≤ _
  unfold quadFrobSq
  rw [Fintype.sum_prod_type,sum_comm]
  exact (sum_le_sum (fun j _ => hj j)).trans_eq (by simp)


end
end DMMAC
