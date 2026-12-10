import DMMACProof.SubmissionGenericRankStationary

/-! Mixed derivatives of the stationarity equations. -/
namespace DMMAC.Genericity
open InfoTheory Real Filter Topology
open Finset hiding expect
open Classical
noncomputable section

variable {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]

private theorem lineDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z v : E) :
    HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z

theorem directionDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) {z : E} (hf : ContDiffAt ℝ 2 f z) (u v : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (z+t • u) v)
      (fderiv ℝ (fderiv ℝ f) z u v) 0 := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h := hdf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (lineDeriv z u) (by simp)
  simpa only [Function.comp_apply,map_zero,add_zero] using h.clm_apply (hasDerivAt_const (0:ℝ) v)

/-- Symmetry of the second derivative exchanges the input tangent and
the chosen free channel-row coordinate. -/
private theorem mixedSymm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) {z : E} (hf : ContDiffAt ℝ 2 f z) (u v : E) :
    deriv (fun t : ℝ => fderiv ℝ f (z+t • u) v) 0 =
      deriv (fun t : ℝ => fderiv ℝ f (z+t • v) u) 0 := by
  rw [(directionDerivative f hf u v).deriv,(directionDerivative f hf v u).deriv]
  exact hf.isSymmSndFDerivAt (by simp) u v

def eRow (r : Option I × Option J) (o : O) : JointCoords I J O :=
  (Pi.single (r,o) 1,0)

theorem rawChannelSlope (α : ℝ) {z : JointCoords I J O} (hz : interiorPoint z)
    (r : Option I × Option J) (o : O) :
    fderiv ℝ (objectiveChart α) z (eRow r o) =
      prodDist (leftMarginal 1 z.2) (rightMarginal 1 z.2) r *
        (logOdds (entry z.1 r) o - columnIntercept z.1 α (leftMarginal 1 z.2) (rightMarginal 1 z.2) r.2 o) := by
  obtain ⟨hp,hq⟩ := interiorPoint_pmfs hz
  have hF := (smooth_objectiveChart α hz).differentiableAt (by norm_num)
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 (lineDeriv z (eRow r o)) (by simp)
  have he : (objectiveChart α ∘ fun t : ℝ => z+t • eRow r o) =
      fun t => extendedObjective (perturb z.1 r o t) α (leftMarginal 1 z.2) (rightMarginal 1 z.2) := by
    funext t
    have hg : z+t • eRow r o = (perturb z.1 r o t,z.2) := by
      apply Prod.ext
      · funext k
        by_cases hk : k=(r,o) <;> simp [eRow,perturb,hk,Prod.fst_add]
      · simp [eRow]
    simp [hg,objectiveChart]
  rw [he] at h
  exact h.unique (extendedObjective_derivative z.1 hz.1 α hp hq r o)

private theorem fillMarginal_affine {S : Type*} [Fintype S] (c : ℝ) (f g : S → ℝ) (t : ℝ) (s : Option S) :
    fillMarginal c (fun k => f k+t*g k) s = fillMarginal c f s+t*fillMarginal 0 g s := by
  cases s <;> simp [fillMarginal,sum_add_distrib,← mul_sum]
  ring

omit [Fintype J] in
private theorem left_affine (m v : MarginalCoords I J) (i : Option I) (t : ℝ) :
    leftMarginal 1 (m+t • v) i = leftMarginal 1 m i+t*leftMarginal 0 v i :=
  fillMarginal_affine _ _ _ _ _
omit [Fintype I] in
private theorem right_affine (m v : MarginalCoords I J) (j : Option J) (t : ℝ) :
    rightMarginal 1 (m+t • v) j = rightMarginal 1 m j+t*rightMarginal 0 v j :=
  fillMarginal_affine _ _ _ _ _

def jointTangent (m d : MarginalCoords I J) (r : Option I × Option J) :=
  leftMarginal 0 d r.1 * rightMarginal 1 m r.2 + leftMarginal 1 m r.1 * rightMarginal 0 d r.2

private theorem deriv_joint (m v : MarginalCoords I J) (r : Option I × Option J) :
    HasDerivAt (fun t : ℝ => prodDist (leftMarginal 1 (m+t • v)) (rightMarginal 1 (m+t • v)) r)
      (jointTangent m v r) 0 := by
  simp_rw [prodDist,left_affine,right_affine]
  have dl := ((hasDerivAt_id (0:ℝ)).mul_const (leftMarginal 0 v r.1)).const_add (leftMarginal 1 m r.1)
  have dr := ((hasDerivAt_id (0:ℝ)).mul_const (rightMarginal 0 v r.2)).const_add (rightMarginal 1 m r.2)
  simpa [jointTangent,Pi.mul_def] using dl.mul dr

omit [Fintype O] in
private theorem logOdds_deriv {W : ℝ → Option O → ℝ} (v : Option O → ℝ)
    (hW : ∀ y, HasDerivAt (fun t => W t y) (v y) 0) (hp : ∀ y, 0 < W 0 y) (o : O) :
    HasDerivAt (fun t => logOdds (W t) o) (v (some o)/W 0 (some o)-v none/W 0 none) 0 := by
  have e1 := (hW (some o)).div (hW none) (hp _).ne'
  have e2 := e1.log (div_ne_zero (hp _).ne' (hp _).ne')
  convert e2 using 1
  · rfl
  · simp only [Pi.div_apply]
    field_simp [(hp (some o)).ne',(hp none).ne']

def oddsVelocity (u v : Option O → ℝ) (o : O) := v (some o)/u (some o)-v none/u none

def interceptVelocity (z : JointCoords I J O) (α : ℝ) (v : MarginalCoords I J) (j : Option J) (o : O) :=
  (1-α)*oddsVelocity (rowMixture z.1 (columnWeight (leftMarginal 1 z.2) j))
    (rowMixture z.1 (columnWeight (leftMarginal 0 v) j)) o +
    α*oddsVelocity (rowMixture z.1 (prodDist (leftMarginal 1 z.2) (rightMarginal 1 z.2)))
      (rowMixture z.1 (jointTangent z.2 v)) o

theorem intercept_deriv (z : JointCoords I J O) (hz : interiorPoint z) (α : ℝ)
    (v : MarginalCoords I J) (j : Option J) (o : O) :
    HasDerivAt (fun t : ℝ => columnIntercept z.1 α (leftMarginal 1 (z.2+t • v))
      (rightMarginal 1 (z.2+t • v)) j o) (interceptVelocity z α v j o) 0 := by
  obtain ⟨hp,hq⟩ := interiorPoint_pmfs hz
  have hcol (y : Option O) : HasDerivAt (fun t : ℝ =>
      rowMixture z.1 (columnWeight (leftMarginal 1 (z.2+t • v)) j) y)
      (rowMixture z.1 (columnWeight (leftMarginal 0 v) j) y) 0 := by
    simp_rw [combined_column,left_affine]
    apply HasDerivAt.fun_sum
    intro a _
    simpa only [id_eq,one_mul] using
      ((((hasDerivAt_id (0:ℝ)).mul_const _).const_add _).mul_const (entry z.1 (a,j) y))
  have hout (y : Option O) : HasDerivAt (fun t : ℝ =>
      rowMixture z.1 (prodDist (leftMarginal 1 (z.2+t • v)) (rightMarginal 1 (z.2+t • v))) y)
      (rowMixture z.1 (jointTangent z.2 v) y) 0 :=
    HasDerivAt.fun_sum fun r _ => (deriv_joint z.2 v r).mul_const (entry z.1 r y)
  have hc := logOdds_deriv _ hcol (by simpa using rowMixture_positive z.1 hz.1 (column_pmf (b := j) hp)) o
  have hs := logOdds_deriv _ hout (by simpa using rowMixture_positive z.1 hz.1 (hp.prodDist hq)) o
  simpa only [zero_smul,add_zero,columnIntercept,interceptVelocity,oddsVelocity,Pi.add_def] using
    (hc.const_mul (1-α)).add (hs.const_mul α)

/-- The exact row derivative of the scalar stationarity condition paired
with an arbitrary input direction v. This is the mixed term in rank:annihilator. -/
theorem mixed_stationary_row (α : ℝ) {z : JointCoords I J O} (hz : interiorPoint z)
    (v : MarginalCoords I J) (r : Option I × Option J) (o : O) :
    deriv (fun t : ℝ => fderiv ℝ (objectiveChart α) (z+t • eRow r o) (0,v)) 0 =
      jointTangent z.2 v r * (logOdds (entry z.1 r) o -
        columnIntercept z.1 α (leftMarginal 1 z.2) (rightMarginal 1 z.2) r.2 o)
      -prodDist (leftMarginal 1 z.2) (rightMarginal 1 z.2) r*interceptVelocity z α v r.2 o := by
  rw [mixedSymm _ (smooth_objectiveChart α hz) (eRow r o) (0,v)]
  have hh : ∀ᶠ t : ℝ in 𝓝 0, interiorPoint (z+t • (0,v)) := by
    apply (lineDeriv z (0,v)).continuousAt.preimage_mem_nhds (t := {z | interiorPoint z})
    simpa only [zero_smul,add_zero] using open_interiorPoint.mem_nhds hz
  have he : (fun t : ℝ => fderiv ℝ (objectiveChart α) (z+t • (0,v)) (eRow r o)) =ᶠ[𝓝 0]
      (fun t => prodDist (leftMarginal 1 (z.2+t • v)) (rightMarginal 1 (z.2+t • v)) r *
        (logOdds (entry z.1 r) o-columnIntercept z.1 α (leftMarginal 1 (z.2+t • v))
          (rightMarginal 1 (z.2+t • v)) r.2 o)) := by
    filter_upwards [hh] with t ht
    simpa only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero]
      using rawChannelSlope α ht r o
  rw [he.deriv_eq]
  have h := (deriv_joint z.2 v r).mul ((intercept_deriv z hz α v r.2 o).const_sub (logOdds (entry z.1 r) o))
  simpa only [Pi.mul_def,zero_smul,add_zero,mul_neg,sub_eq_add_neg] using h.deriv

end
end DMMAC.Genericity

