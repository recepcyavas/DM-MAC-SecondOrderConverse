import DMMACProof.BilinearGaussianCouplingCovariance
import DMMACProof.CompensatedCovarianceMean
import DMMACProof.BilinearVectorBounds

/-! Mean and variance of the compensated quadratic term for the actual coupling. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section
universe d
variable {M N : Type*} {D : Type d} [Fintype M] [Fintype N] [Fintype D]
  {p : M → ℝ} {q : N → ℝ} {X : M → GaussianVector D}

private theorem centered_inner_secondMoment (U : M → GaussianVector D) (Z : N → GaussianVector D)
    (hU : ∀ i, expect p (fun m => U m i) = 0) (hZ : ∀ i, expect q (fun n => Z n i) = 0) :
    expect (prodDist p q) (fun z => ⟪Z z.2,U z.1⟫_ℝ^2) =
      quadPair (finiteCovariance p (fun m i => U m i)) (finiteCovariance q (fun n i => Z n i)) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  simp_rw [pow_two,sum_mul_sum,expect_sum]
  unfold quadPair
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [finiteCovariance,Matrix.of_apply,hU,hZ,mul_zero,sub_zero]
  rw [expect_prod_fst]
  have h (m : M) : (fun n => U m i*Z n i*(U m j*Z n j)) =
      fun n => (U m i*U m j)*(Z n i*Z n j) := by funext n; ring
  simp_rw [h,expect_const_mul]
  have he : (fun m => U m i*U m j*expect q (fun n => Z n i*Z n j)) =
      fun m => expect q (fun n => Z n i*Z n j)*(U m i*U m j) := by funext m; ring
  rw [he,expect_const_mul,mul_comm]

/-- The compensated test and the interaction square have the same mean. -/
theorem gaussian_compensated_test_mean (R : GaussianCouplingRows p X)
    (hp : IsPMF p) (hpos : ∀ m, 0 < p m) (r : ℝ) (Z : N → GaussianVector D)
    (hZ : ∀ i, expect q (fun n => Z n i) = 0)
    (hU : ∀ i, expect p (fun m => (r • X m) i) = 0) :
    expect (prodDist p q) (fun z => quadEval (R.compensatedMatrix r z.1) (Z z.2)) =
      expect (prodDist p q) (fun z => ⟪Z z.2,r • X z.1⟫_ℝ^2) := by
  rw [compensated_quadratic_mean _ _ hZ,centered_inner_secondMoment _ _ hU hZ]
  congr 1
  ext i j
  exact R.compensatedMatrix_average hp hpos r hU i j

private theorem quadEval_vector_smul {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (r : ℝ) (v : EuclideanSpace ℝ I) :
    quadEval Q (r • v) = r^2*quadEval Q v := by
  unfold quadEval quadPair quadOuter
  simp only [Matrix.of_apply]
  rw [mul_sum]
  apply sum_congr rfl
  intro ij _
  change Q ij.1 ij.2*((r*v ij.1)*(r*v ij.2)) = _
  ring

private theorem finite_variance_scale {T : Type*} [Fintype T] (p : T → ℝ)
    (h : IsPMF p) (f : T → ℝ) (a : ℝ) :
    variance p (fun z => a*f z) = a^2*variance p f := by
  rw [variance_eq h,expect_const_mul,variance_eq h]
  simp_rw [mul_pow,expect_const_mul]
  ring

/-- The fixed-length bound in (theta_var), with the raw input vectors and exact
scaling of the compensated form. -/
theorem gaussian_compensated_test_variance (R : GaussianCouplingRows p X)
    (hp : IsPMF p) (hq : IsPMF q) (hpos : ∀ m, 0 < p m)
    (tr : CaffarelliGaussianTransport.{d}) (conc : GaussianLipschitzConcentration.{d})
    (n : ℕ) (hn : 0 < n) (r : ℝ) (Z : N → GaussianVector D)
    {L b T K : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hz : BilinearVectorBounds q Z (L*n) b T)
    (hcov : ∀ v, variance q (fun z => ⟪v,Z z⟫_ℝ) ≤ 2*b*‖v‖^2)
    (htrace : ∀ Q : Matrix D D ℝ, Q.IsSymm →
      variance p (fun m => quadPair Q (R.compensatedMatrix r m)) ≤ K*quadFrobSq Q) :
    variance (prodDist p q) (fun z =>
      quadEval (R.compensatedMatrix r z.1) ((Real.sqrt (n:ℝ))⁻¹ • Z z.2)) ≤
      (T*((Fintype.card D:ℝ)*(r^2)^2)+K*(2*b*(L*n)))/(n:ℝ)^2 := by
  let A := R.compensatedMatrix r
  let S := finiteCovariance q (fun z i => Z z i)
  let B := (Fintype.card D:ℝ)*(r^2)^2
  let μ := prodDist p q
  have hS := quadFrobSq_finiteCovariance_le hq Z (show 0 ≤ 2*b by positivity) hcov
  have hSnorm : quadFrobSq S ≤ 2*b*(L*n) := hS.trans
    (mul_le_mul_of_nonneg_left ((expect_mono hq.nonneg hz.norm_sq).trans_eq (expect_const hq _)) (by positivity))
  have hv := compensated_quadratic_variance hp hq A Z (R.compensatedMatrix_symm r) hz.centered
    (fun m => R.compensatedMatrix_frob_bound tr conc m (hpos m) r) hT hz.quadratic_variance htrace
  have hbase : variance μ (fun z => quadEval (A z.1) (Z z.2)) ≤ T*B+K*(2*b*(L*n)) :=
    hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSnorm hK))
  simp_rw [quadEval_vector_smul,finite_variance_scale _ (hp.prodDist hq)]
  have hs : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  rw [inv_pow,Real.sq_sqrt hs,inv_pow,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hbase (inv_nonneg.mpr (sq_nonneg _))

end
end DMMAC
