import DMMACProof.BilinearGaussianCouplingMoments

/-! Apply the Gaussian-image cumulant theorem to the centered conditional rows. -/
namespace DMMAC
open MeasureTheory ProbabilityTheory
open Finset
open scoped BigOperators InnerProductSpace NNReal Topology
noncomputable section
universe u v

/-- The analytic scalar cumulant generating function along a given direction. -/
def scalarCumulantGenerating {D : Type u} [Fintype D]
    (μ : Measure (GaussianVector D)) (w : GaussianVector D) : ℝ → ℝ :=
  cgf (fun x => ⟪w,x⟫_ℝ) μ

/-- The multivariate cumulant generating function, with no choice of coordinates. -/
def vectorCumulantGenerating {D : Type u} [Fintype D]
    (μ : Measure (GaussianVector D)) (w : GaussianVector D) : ℝ :=
  Real.log (∫ x, Real.exp ⟪w,x⟫_ℝ ∂μ)

/-- Evaluating the actual multivariate derivative on coordinate unit vectors gives
the entries of the cumulant tensor of Chen–Chewi–Lu–Zhang. -/
def gaussianCumulantTensor {D : Type u} [Fintype D] [DecidableEq D]
    (μ : Measure (GaussianVector D)) (k : ℕ) (i : Fin k → D) : ℝ :=
  iteratedFDeriv ℝ k (vectorCumulantGenerating μ) 0
    (fun j => EuclideanSpace.basisFun D ℝ (i j))

def tensorEuclideanNorm {I : Type*} [Fintype I] (A : I → ℝ) : ℝ :=
  Real.sqrt (∑ i, (A i)^2)

/-- Chen–Chewi–Lu–Zhang, Lemma C.4 with their differential tolerance set to one.
The first equality writes their cumulant tensor in a single direction using
the defining derivatives from Section C.2. -/
def ChenGaussianCumulantBound : Prop :=
  ∀ (D : Type u) [Fintype D] [DecidableEq D] (T : GaussianVector D → GaussianVector D),
    LipschitzWith 1 T → gaussianTransportDerivativeBounds T →
    ∀ k : ℕ, 3 ≤ k →
      let μ := (stdGaussian (GaussianVector D)).map T
      (∀ v : GaussianVector D, iteratedDeriv k (scalarCumulantGenerating μ v) 0 =
        ∑ i : Fin k → D, gaussianCumulantTensor μ k i * ∏ j, v (i j)) ∧
      tensorEuclideanNorm (gaussianCumulantTensor μ k) ≤
        2*((k-1).factorial:ℝ)*Real.sqrt (Fintype.card D : ℝ)

variable {M : Type v} {D : Type u} [Fintype M] [Fintype D] {p : M → ℝ}
  {X : M → GaussianVector D}

/-- Scaling the normalized martingale row by r gives G, so the residual is r times
the difference from the normalized conditional mean. -/
def GaussianCouplingRows.residualLaw (R : GaussianCouplingRows p X) (r : ℝ) (m : M) :
    Measure (GaussianVector D) :=
  (R.law m).map (fun x => r • (x-X m))

private theorem lipschitz_subtract_center {T : GaussianVector D → GaussianVector D}
    (hT : LipschitzWith 1 T) (z : GaussianVector D) :
    LipschitzWith 1 (fun x => T x-z) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_sub_right]
  exact hT.dist_le_mul a b

private theorem differential_subtract_center {T : GaussianVector D → GaussianVector D}
    (hT : gaussianTransportDerivativeBounds T) (z : GaussianVector D) :
    gaussianTransportDerivativeBounds (fun x => T x-z) := by
  unfold gaussianTransportDerivativeBounds at hT ⊢
  filter_upwards [hT] with x hx
  have he := hx.1.hasFDerivAt.sub_const z
  exact ⟨he.differentiableAt,by rw [he.fderiv]; exact hx.2.1,
    by rw [he.fderiv]; exact hx.2.2⟩

private theorem scalarCumulantGenerating_map {f : GaussianVector D → GaussianVector D}
    (μ : Measure (GaussianVector D)) (hf : Measurable f) (w : GaussianVector D) :
    scalarCumulantGenerating (μ.map f) w = cgf (fun x => ⟪w,f x⟫_ℝ) μ := by
  funext t
  unfold scalarCumulantGenerating cgf
  rw [mgf_map hf.aemeasurable (by fun_prop)]
  rfl

/-- The cumulant projection of the actual scaled residual is the corresponding
projection of the normalized residual in direction r times w. -/
theorem GaussianCouplingRows.residual_projection_cumulants (R : GaussianCouplingRows p X)
    [DecidableEq D] (hTransport : CaffarelliGaussianTransport.{u}) (hChen : ChenGaussianCumulantBound.{u})
    (m : M) (r : ℝ) (hr : 0 ≤ r) (k : ℕ) (hk : 3 ≤ k) :
    ∃ L : (Fin k → D) → ℝ,
      (∀ w : GaussianVector D,
        iteratedDeriv k (scalarCumulantGenerating (R.residualLaw r m) w) 0 =
          ∑ i, L i * ∏ j, w (i j)) ∧
      tensorEuclideanNorm L ≤
        2*((k-1).factorial:ℝ)*r^k*Real.sqrt (Fintype.card D : ℝ) := by
  obtain ⟨T,hT,hmap,hderiv⟩ := hTransport D (R.law m) (R.potential m)
    (R.probability m) (R.convex m) (R.density m)
  let S (x : GaussianVector D) := T x-X m
  let γ := stdGaussian (GaussianVector D)
  have hs : LipschitzWith 1 S := lipschitz_subtract_center hT (X m)
  have hd : gaussianTransportDerivativeBounds S := differential_subtract_center hderiv (X m)
  have hG : (γ.map S).map (fun x => r • x) = R.residualLaw r m := by
    rw [GaussianCouplingRows.residualLaw,← hmap,Measure.map_map (by fun_prop)
      (hs.continuous.measurable),Measure.map_map (by fun_prop) hT.continuous.measurable]
    rfl
  have hfactor (w : GaussianVector D) :
      scalarCumulantGenerating (R.residualLaw r m) w =
      scalarCumulantGenerating (γ.map S) (r • w) := by
    rw [← hG,scalarCumulantGenerating_map _ (by fun_prop)]
    simp [scalarCumulantGenerating,real_inner_smul_left,real_inner_smul_right]
  let K := gaussianCumulantTensor (γ.map S) k
  obtain ⟨he,hn⟩ := hChen D S hs hd k hk
  change (∀ w : GaussianVector D, iteratedDeriv k (scalarCumulantGenerating (γ.map S) w) 0 =
    ∑ i : Fin k → D, K i * ∏ j, w (i j)) at he
  change tensorEuclideanNorm K ≤ _ at hn
  refine ⟨fun i => r^k*K i,?_,?_⟩
  · intro w
    rw [hfactor,he]
    apply sum_congr rfl
    intro i _
    simp_rw [WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    ring
  · have heq : tensorEuclideanNorm (fun i => r^k*K i) = r^k*tensorEuclideanNorm K := by
      unfold tensorEuclideanNorm
      simp_rw [mul_pow,← mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg hr _)]
    rw [heq]
    exact (mul_le_mul_of_nonneg_left hn (pow_nonneg hr _)).trans_eq (by ring)

/-- The scalar projections of the residual have exponential moments of every order. -/
theorem GaussianCouplingRows.residual_projection_integrableExpSet (R : GaussianCouplingRows p X)
    (m : M) (hm : 0 < p m) (w : GaussianVector D) (r : ℝ) :
    integrableExpSet (fun x => ⟪w,x⟫_ℝ) (R.residualLaw r m) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  change Integrable (fun x => Real.exp (t*⟪w,x⟫_ℝ)) (R.residualLaw r m)
  rw [GaussianCouplingRows.residualLaw,integrable_map_measure (by fun_prop) (by fun_prop)]
  have h := R.row_projection_exp_integrable m hm (r • w) t
  have he (x : GaussianVector D) : Real.exp (t*⟪w,r • (x-X m)⟫_ℝ) =
      Real.exp (-t*⟪r • w,X m⟫_ℝ)*Real.exp (t*⟪r • w,x⟫_ℝ) := by
    rw [← Real.exp_add]
    congr 1
    simp only [real_inner_smul_left,real_inner_smul_right,inner_sub_right]
    ring
  change Integrable (fun x => Real.exp (t*⟪w,r • (x-X m)⟫_ℝ)) (R.law m)
  simpa only [he] using h.const_mul (Real.exp (-t*⟪r • w,X m⟫_ℝ))

/-- The scalar log MGF on the actual residual row is analytic. -/
theorem GaussianCouplingRows.residual_cgf_analytic (R : GaussianCouplingRows p X)
    (m : M) (hm : 0 < p m) (w : GaussianVector D) (r t : ℝ) :
    AnalyticAt ℝ (scalarCumulantGenerating (R.residualLaw r m) w) t :=
  analyticAt_cgf (by
    rw [R.residual_projection_integrableExpSet m hm w r,interior_univ]
    exact Set.mem_univ _)

/-- The residual MGF is the Gaussian-row MGF multiplied by the conditional
centering factor. This is the centering used in the compensated identity. -/
theorem GaussianCouplingRows.residual_mgf_eq_row (R : GaussianCouplingRows p X)
    (m : M) (w : GaussianVector D) (r t : ℝ) :
    mgf (fun x => ⟪w,x⟫_ℝ) (R.residualLaw r m) t =
      Real.exp (-t*⟪w,r • X m⟫_ℝ)*mgf (fun x => ⟪w,r • x⟫_ℝ) (R.law m) t := by
  rw [GaussianCouplingRows.residualLaw,mgf_map (by fun_prop) (by fun_prop)]
  unfold mgf
  have he (x : GaussianVector D) : Real.exp (t*⟪w,r • (x-X m)⟫_ℝ) =
      Real.exp (-t*⟪w,r • X m⟫_ℝ)*Real.exp (t*⟪w,r • x⟫_ℝ) := by
    rw [← Real.exp_add]
    congr 1
    simp only [real_inner_smul_right,inner_sub_right]
    ring
  simp_rw [Function.comp_apply,he,integral_const_mul]

theorem GaussianCouplingRows.exp_residual_cgf (R : GaussianCouplingRows p X)
    (m : M) (hm : 0 < p m) (w : GaussianVector D) (r t : ℝ) :
    Real.exp (scalarCumulantGenerating (R.residualLaw r m) w t) =
      Real.exp (-t*⟪w,r • X m⟫_ℝ)*mgf (fun x => ⟪w,r • x⟫_ℝ) (R.law m) t := by
  letI : IsProbabilityMeasure (R.law m) := R.probability m
  letI : IsProbabilityMeasure (R.residualLaw r m) := by unfold GaussianCouplingRows.residualLaw; infer_instance
  have ht : t ∈ integrableExpSet (fun x => ⟪w,x⟫_ℝ) (R.residualLaw r m) := by
    rw [R.residual_projection_integrableExpSet m hm w r]
    exact Set.mem_univ _
  unfold scalarCumulantGenerating cgf
  rw [Real.exp_log (mgf_pos' (IsProbabilityMeasure.ne_zero _) ht),R.residual_mgf_eq_row]


end
end DMMAC
