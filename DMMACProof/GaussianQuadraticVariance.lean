import DMMACProof.GaussianFactorDerivatives
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import DMMACProof.QuadraticNotation

/-! The standard Gaussian fourth moment and the variance of a diagonal quadratic form. -/
namespace DMMAC
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal
open Classical
open Finset
noncomputable section

theorem gaussianReal_raw_moment (v : ℝ≥0) (k : ℕ) :
    (∫ x, x^k ∂gaussianReal 0 v) = gaussianMoment v k := by
  change (∫ x, ((fun y : ℝ => y)^k) x ∂gaussianReal 0 v) = _
  rw [← iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) k,
    mgf_fun_id_gaussianReal]
  simp only [zero_mul,zero_add]
  have he : (fun t : ℝ => Real.exp ((v:ℝ)*t^2/2)) =
      fun t : ℝ => Real.exp (((v:ℝ)/2)*t^2) := by
    funext t
    congr 1
    ring
  rw [he,iteratedDeriv_gaussian_factor]

private theorem gaussianReal_square_memLp (v : ℝ≥0) :
    MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 v) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := v) 4).norm_rpow_div 2
  have he : (fun x : ℝ => ‖id x‖ ^ ((2:ℝ≥0∞).toReal)) = fun x => x^2 := by
    funext x
    simp [ENNReal.toReal_ofNat,Real.norm_eq_abs,sq_abs]
  have hd : (4:ℝ≥0∞)/2 = 2 := by
    rw [show (4:ℝ≥0∞)=2*2 by norm_num,div_eq_mul_inv,mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top,mul_one]
  have hfour : ((4:ℝ≥0):ℝ≥0∞) = 4 := by norm_num
  rw [he,hfour,hd] at h
  exact h

/-- Gaussian variance of the coordinate square, including zero variance. -/
theorem gaussianReal_variance_square (v : ℝ≥0) :
    Var[fun x : ℝ => x^2; gaussianReal 0 v] = 2*(v:ℝ)^2 := by
  rw [variance_eq_sub (gaussianReal_square_memLp v)]
  change (∫ x : ℝ, (x^2)^2 ∂gaussianReal 0 v) - (∫ x : ℝ, x^2 ∂gaussianReal 0 v)^2 = _
  rw [show (fun x : ℝ => (x^2)^2) = (fun x : ℝ => x^4) by funext x; ring,
    gaussianReal_raw_moment v 4,gaussianReal_raw_moment v 2]
  norm_num [gaussianMoment]
  ring

/-- Variance of the diagonal quadratic form with independent Gaussian coordinates. -/
theorem gaussian_diagonal_quadratic_variance (D : Type*) [Fintype D] (v : ℝ≥0) (a : D → ℝ) :
    Var[fun z : D → ℝ => ∑ i, a i*(z i)^2; Measure.pi (fun _ : D => gaussianReal 0 v)] =
      2*(v:ℝ)^2*∑ i, (a i)^2 := by
  rw [show (fun z : D → ℝ => ∑ i, a i*(z i)^2) =
    ∑ i, (fun z : D → ℝ => a i*(z i)^2) by funext z; simp]
  rw [variance_sum_pi (fun i => (gaussianReal_square_memLp v).const_mul (a i))]
  simp_rw [variance_const_mul,gaussianReal_variance_square, mul_comm (_^2) (2*(v:ℝ)^2)]
  rw [← mul_sum]

open scoped InnerProductSpace

private theorem quadratic_in_eigenbasis {D : Type*} [Fintype D] [DecidableEq D]
    (Q : Matrix D D ℝ) (hQ : Q.IsHermitian) (x : D → ℝ) :
    quadEval Q (∑ i, x i • hQ.eigenvectorBasis i) =
      ∑ i, hQ.eigenvalues i * (x i)^2 := by
  let U := hQ.eigenvectorBasis
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  let z := ∑ i, x i • U i
  have he (i : D) : A (U i) = hQ.eigenvalues i • U i := by
    ext j
    exact congrFun (hQ.mulVec_eigenvectorBasis i) j
  have hquad : quadEval Q z = ⟪z,A z⟫_ℝ := by
    rw [quadEval_eq_dotProduct_mulVec,Matrix.inner_toEuclideanCLM]
  rw [hquad]
  unfold z
  rw [map_sum]
  simp_rw [map_smul,he,inner_sum, sum_inner,real_inner_smul_left,real_inner_smul_right,
    orthonormal_iff_ite.mp U.orthonormal]
  apply sum_congr rfl
  intro i _
  simp [mul_ite,pow_two,mul_comm,mul_left_comm,mul_assoc]

private theorem frobenius_eq_sum_eigenvalue_squares {D : Type*} [Fintype D] [DecidableEq D]
    (Q : Matrix D D ℝ) (hQ : Q.IsHermitian) :
    quadFrobSq Q = ∑ i, (hQ.eigenvalues i)^2 := by
  let U := hQ.eigenvectorUnitary
  let D' : Matrix D D ℝ := Matrix.diagonal hQ.eigenvalues
  let f := Unitary.conjStarAlgAut ℝ (Matrix D D ℝ) U
  have hQ' : Q = f D' := hQ.spectral_theorem
  have hsym : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hQ
  have he : Matrix.trace (Q*Q) = quadFrobSq Q := by
    unfold Matrix.trace quadFrobSq
    simp only [Fintype.sum_prod_type,Matrix.mul_apply,Matrix.diag_apply]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [show Q j i = Q i j from congrFun (congrFun hsym i) j,pow_two]
  have hm : Q*Q = f (D'*D') := by
    calc Q*Q = f D' * f D' := congrArg₂ (·*·) hQ' hQ'
         _ = _ := (map_mul f D' D').symm
  rw [← he,hm]
  have hD : (D'*D') = Matrix.diagonal (fun i => (hQ.eigenvalues i)^2) := by
    dsimp [D']
    rw [Matrix.diagonal_mul_diagonal]
    simp [pow_two]
  have htr (B : Matrix D D ℝ) : Matrix.trace (f B) = Matrix.trace B := by
    dsimp [f]
    rw [Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
  rw [htr,hD,Matrix.trace_diagonal]

/-- The quadratic-form variance of a scaled standard Gaussian, used in Appendix C. -/
theorem stdGaussian_quadratic_variance {D : Type*} [Fintype D] [DecidableEq D]
    (Q : Matrix D D ℝ) (hQ : Q.IsSymm) (s : ℝ) :
    Var[fun x : EuclideanSpace ℝ D => quadEval Q (s • x);
      stdGaussian (EuclideanSpace ℝ D)] = 2*s^4*quadFrobSq Q := by
  have hHerm : Q.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hQ
  have hscale (x : EuclideanSpace ℝ D) : quadEval Q (s • x) = s^2*quadEval Q x := by
    simp only [quadEval,quadPair,quadOuter,Matrix.of_apply]
    rw [mul_sum]
    apply sum_congr rfl
    intro ij _
    change Q ij.1 ij.2*((s*x ij.1)*(s*x ij.2)) = _
    ring
  simp_rw [hscale,variance_const_mul]
  rw [stdGaussian_eq_map_pi_orthonormalBasis hHerm.eigenvectorBasis]
  have hm : Measurable (fun x : EuclideanSpace ℝ D => quadEval Q x) := by
    unfold quadEval quadPair quadOuter
    fun_prop
  have hB : Measurable (fun x : D → ℝ => ∑ i, x i • hHerm.eigenvectorBasis i) :=
    Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).smul measurable_const)
  rw [variance_map hm.aemeasurable hB.aemeasurable]
  change (s^2)^2 * Var[fun x : D → ℝ => quadEval Q (∑ i, x i • hHerm.eigenvectorBasis i);
    Measure.pi (fun _ : D => gaussianReal 0 1)] = _
  simp_rw [quadratic_in_eigenbasis Q hHerm]
  rw [gaussian_diagonal_quadratic_variance D 1 hHerm.eigenvalues,
    ← frobenius_eq_sum_eigenvalue_squares Q hHerm]
  norm_num
  ring

end
end DMMAC
