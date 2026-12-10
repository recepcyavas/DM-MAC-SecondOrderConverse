import DMMACProof.ProductVariance
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.SubGaussian

/-! The comparison and conditional-density inputs in Appendix C. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory
open Finset hiding expect
open scoped BigOperators InnerProductSpace NNReal Topology
noncomputable section
universe u v

abbrev GaussianVector (D : Type u) [Fintype D] := EuclideanSpace ℝ D

/-- A finite mixture of conditional laws, with the weights of the finite message law. -/
def finiteGaussianMixture {M D : Type*} [Fintype M] [Fintype D] (p : M → ℝ)
    (K : M → Measure (GaussianVector D)) : Measure (GaussianVector D) :=
  ∑ m, ENNReal.ofReal (p m) • K m

/-- Convex domination by a scaled standard Gaussian. The finite left-hand expectation
always exists. For tests on the Gaussian, the statement uses the integrable form. -/
def convexDominatedByGaussian {M D : Type*} [Fintype M] [Fintype D] (p : M → ℝ)
    (X : M → GaussianVector D) (a : ℝ) : Prop :=
  ∀ f : GaussianVector D → ℝ, ConvexOn ℝ Set.univ f →
    Integrable (fun x => f (a • x)) (stdGaussian (GaussianVector D)) →
    expect p (fun m => f (X m)) ≤ ∫ x, f (a • x) ∂(stdGaussian (GaussianVector D))

/-- Van Handel's comparison, Theorem 1.1, restricted to finite support. -/
def VanHandelGaussianComparison : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧
    ∀ (D : Type u) [Fintype D] (M : Type v) [Fintype M]
      (p : M → ℝ) (X : M → GaussianVector D),
      IsPMF p → (∑ m, p m • X m) = 0 →
      (∀ w : GaussianVector D, ‖w‖ = 1 → ∀ t : ℝ, 0 ≤ t →
        expect p (fun m => if t < |⟪w,X m⟫_ℝ| then 1 else 0) ≤ 2*Real.exp (-t^2/2)) →
      convexDominatedByGaussian p X c

/-- Row densities relative to the standard Gaussian. The potential is the
negative log of the density factor. -/
structure GaussianCouplingRows {M : Type v} {D : Type u} [Fintype M] [Fintype D]
    (p : M → ℝ) (X : M → GaussianVector D) where
  law : M → Measure (GaussianVector D)
  probability : ∀ m, IsProbabilityMeasure (law m)
  marginal : finiteGaussianMixture p law = stdGaussian (GaussianVector D)
  mean : ∀ m, (∫ x, x ∂(law m)) = X m
  potential : M → GaussianVector D → ℝ
  convex : ∀ m, ConvexOn ℝ Set.univ (potential m)
  density : ∀ m, law m = (stdGaussian (GaussianVector D)).withDensity
    (fun x => ENNReal.ofReal (Real.exp (-potential m x)))

/-- Hua–Song–Tudose, Proposition 3.3, in the Gaussian case. The strict
convex-order slack is fixed at one half. -/
def HuaGaussianDensityCoupling : Prop :=
  ∀ (D : Type u) [Fintype D] (M : Type v) [Fintype M]
    (p : M → ℝ) (X : M → GaussianVector D),
    IsPMF p → (∀ m, 0 < p m) → (∑ m, p m • X m) = 0 →
    convexDominatedByGaussian p X (1/2) → Nonempty (GaussianCouplingRows p X)

/-- The two differential bounds needed by Chen–Chewi–Lu–Zhang.
For a contraction that is the gradient of a convex potential, they follow
from the symmetric derivative lying between zero and the identity. -/
def gaussianTransportDerivativeBounds {D : Type*} [Fintype D]
    (T : GaussianVector D → GaussianVector D) : Prop :=
  ∀ᵐ x ∂(stdGaussian (GaussianVector D)), DifferentiableAt ℝ T x ∧
    ‖fderiv ℝ T x‖ ≤ 1 ∧
      ‖fderiv ℝ T x - ContinuousLinearMap.id ℝ (GaussianVector D)‖ ≤ 1

/-- Caffarelli's Gaussian contraction, Theorem 11. The stated derivative
inequalities are the operator-norm form of the bound on the Hessian. -/
def CaffarelliGaussianTransport : Prop :=
  ∀ (D : Type u) [Fintype D] (η : Measure (GaussianVector D))
    (F : GaussianVector D → ℝ), IsProbabilityMeasure η → ConvexOn ℝ Set.univ F →
    η = (stdGaussian (GaussianVector D)).withDensity (fun x => ENNReal.ofReal (Real.exp (-F x))) →
    ∃ T : GaussianVector D → GaussianVector D, LipschitzWith 1 T ∧
      (stdGaussian (GaussianVector D)).map T = η ∧ gaussianTransportDerivativeBounds T

/-- Boucheron–Lugosi–Massart, Theorem 5.5, in its centered MGF formulation. -/
def GaussianLipschitzConcentration : Prop :=
  ∀ (D : Type u) [Fintype D] (f : GaussianVector D → ℝ) (L : ℝ≥0),
    LipschitzWith L f →
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂(stdGaussian (GaussianVector D))) (L^2)
      (stdGaussian (GaussianVector D))

private theorem finite_chernoff_one_sided {M : Type*} [Fintype M] {p : M → ℝ}
    (hp : IsPMF p) (f : M → ℝ) {b s : ℝ} (hb : 0 < b) (hs : 0 < s)
    (h : ∀ t : ℝ, expect p (fun m => Real.exp (t*f m)) ≤ Real.exp (b*t^2)) :
    expect p (fun m => if s < f m then 1 else 0) ≤ Real.exp (-s^2/(4*b)) := by
  classical
  let t := s/(2*b)
  have ht : 0 ≤ t := by unfold t; positivity
  have hpt (m : M) : (if s < f m then (1:ℝ) else 0) ≤ Real.exp (-t*s)*Real.exp (t*f m) := by
    by_cases he : s < f m
    · rw [if_pos he,← Real.exp_add,← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hl := mul_le_mul_of_nonneg_left he.le ht
      nlinarith only [hl]
    · rw [if_neg he]
      positivity
  calc
    _ ≤ expect p (fun m => Real.exp (-t*s)*Real.exp (t*f m)) := expect_mono hp.nonneg hpt
    _ = Real.exp (-t*s)*expect p (fun m => Real.exp (t*f m)) := by rw [expect_const_mul]
    _ ≤ Real.exp (-t*s)*Real.exp (b*t^2) := mul_le_mul_of_nonneg_left (h t) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      unfold t
      field_simp
      ring

private theorem finite_absolute_tail {M : Type*} [Fintype M] {p : M → ℝ}
    (hp : IsPMF p) (f : M → ℝ) {b s : ℝ} (hb : 0 < b) (hs : 0 < s)
    (h : ∀ t : ℝ, expect p (fun m => Real.exp (t*f m)) ≤ Real.exp (b*t^2)) :
    expect p (fun m => if s < |f m| then 1 else 0) ≤ 2*Real.exp (-s^2/(4*b)) := by
  classical
  let g : M → ℝ := fun m => -f m
  have hg (t : ℝ) : expect p (fun m => Real.exp (t*g m)) ≤ Real.exp (b*t^2) := by
    simpa only [g,mul_neg,neg_mul,neg_sq] using h (-t)
  have hpt (m : M) : (if s < |f m| then (1:ℝ) else 0) ≤
      (if s < f m then 1 else 0)+(if s < g m then 1 else 0) := by
    by_cases he : 0 ≤ f m
    · rw [abs_of_nonneg he]
      split_ifs <;> norm_num
    · rw [abs_of_neg (lt_of_not_ge he)]
      change (if s < g m then (1:ℝ) else 0) ≤ _
      split_ifs <;> norm_num
  refine (expect_mono hp.nonneg hpt).trans ?_
  rw [expect_add,two_mul]
  exact add_le_add (finite_chernoff_one_sided hp f hb hs h) (finite_chernoff_one_sided hp g hb hs hg)

/-- A common constant determines the normalization for every dimension and finite law. -/
theorem finite_gaussian_coupling (comparison : VanHandelGaussianComparison.{u,v})
    (hua : HuaGaussianDensityCoupling.{u,v}) :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ (D : Type u) [Fintype D] (M : Type v) [Fintype M]
        (p : M → ℝ) (Z : M → GaussianVector D) (b : ℝ),
        IsPMF p → (∀ m, 0 < p m) → (∑ m, p m • Z m) = 0 → 0 < b →
        (∀ w : GaussianVector D, ∀ t : ℝ,
          expect p (fun m => Real.exp (t*⟪w,Z m⟫_ℝ)) ≤ Real.exp (b*‖w‖^2*t^2)) →
        Nonempty (GaussianCouplingRows p (fun m => (2*c*Real.sqrt (2*b))⁻¹ • Z m)) := by
  obtain ⟨c,hc,H⟩ := comparison
  refine ⟨c,hc,?_⟩
  intro D _ M _ p Z b hp hpos hcenter hb hM
  have hc' : 0 < c := zero_lt_one.trans_le hc
  let r := Real.sqrt (2*b)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r^2 = 2*b := Real.sq_sqrt (by positivity)
  let X (m : M) := r⁻¹ • Z m
  have hX : (∑ m, p m • X m) = 0 := by
    have eqn (m : M) : p m • X m = r⁻¹ • (p m • Z m) := by
      dsimp [X]
      rw [smul_comm]
    simp_rw [eqn,← smul_sum,hcenter,smul_zero]
  have ht (w : GaussianVector D) (hw : ‖w‖ = 1) (t : ℝ) (ht0 : 0 ≤ t) :
      expect p (fun m => if t < |⟪w,X m⟫_ℝ| then 1 else 0) ≤ 2*Real.exp (-t^2/2) := by
    classical
    by_cases htz : t = 0
    · subst t
      simp only [zero_pow (by norm_num : (2:ℕ) ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one]
      refine ((expect_mono hp.nonneg (g := fun _ => 1) (fun m => ?_)).trans_eq (expect_const hp 1)).trans
        (by norm_num)
      split_ifs <;> norm_num
    · have hposT : 0 < r*t := mul_pos hr (lt_of_le_of_ne ht0 (Ne.symm htz))
      have hfn (m : M) : (t < |⟪w,X m⟫_ℝ|) ↔ r*t < |⟪w,Z m⟫_ℝ| := by
        simp only [X,real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.2 hr)]
        rw [← div_eq_inv_mul,lt_div_iff₀ hr,mul_comm]
      simp_rw [hfn]
      have he := finite_absolute_tail hp (fun m => ⟪w,Z m⟫_ℝ) hb hposT
        (fun t => by simpa only [hw,one_pow,mul_one] using hM w t)
      refine he.trans_eq ?_
      congr 2
      rw [mul_pow,hr2]
      field_simp
      ring
  have hd := H D M p X hp hX ht
  let a := (2*c)⁻¹
  have ha : a*c = 1/2 := by dsimp [a]; field_simp
  have hnorm : (fun m => a • X m) = fun m => (2*c*r)⁻¹ • Z m := by
    funext m
    simp [a,X,smul_smul,mul_inv_rev,mul_comm]
  have hcenter' : (∑ m, p m • (a • X m)) = 0 := by
    simp_rw [smul_comm (p _),← smul_sum,hX,smul_zero]
  have hd' : convexDominatedByGaussian p (fun m => a • X m) (1/2) := by
    intro f hf hi
    let L : GaussianVector D →ₗ[ℝ] GaussianVector D := a • LinearMap.id
    have hconv : ConvexOn ℝ Set.univ (fun x : GaussianVector D => f (a • x)) := by
      simpa [L,Function.comp_def] using hf.comp_linearMap L
    have he (x : GaussianVector D) : f (a • (c • x)) = f ((1/2:ℝ) • x) := by rw [smul_smul,ha]
    have hii : Integrable (fun x => f (a • (c • x))) (stdGaussian (GaussianVector D)) := by
      simpa only [he] using hi
    simpa only [he] using hd (fun x => f (a • x)) hconv hii
  simpa only [r,← hnorm] using hua D M p (fun m => a • X m) hp hpos hcenter' hd'

end
end DMMAC
