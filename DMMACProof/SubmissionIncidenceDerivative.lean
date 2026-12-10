import DMMACProof.SubmissionCongruence
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Differential of the normalized two-use incidence map in the interaction
coordinates. The transpose is the ordinary complex transpose. -/
namespace DMMAC.Genericity.Congruence
open Matrix Finset
open scoped BigOperators Kronecker
noncomputable section

def flatten {D J : Type*} : Matrix D J ℂ ≃ₗ[ℂ] (D × J → ℂ) where
  toFun M := fun x => M x.1 x.2
  invFun f := Matrix.of fun i j => f (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def equation {D J : Type*} [Fintype J] (R : Matrix J J ℂ) (S : Matrix D D ℂ)
    (k : D × J → ℂ) : D × D → ℂ :=
  let K := flatten.symm k
  flatten (K*R*Kᵀ+S)

private theorem equation_apply {D J : Type*} [Fintype J] (R : Matrix J J ℂ)
    (S : Matrix D D ℂ) (k : D × J → ℂ) (i j : D) :
    equation R S k (i,j) = (∑ b, (∑ a, k (i,a)*R a b)*k (j,b))+S i j := rfl

theorem contDiff_equation {D J : Type*} [Fintype D] [Fintype J] (R : Matrix J J ℂ)
    (S : Matrix D D ℂ) : ContDiff ℂ ⊤ (equation R S) := by
  apply contDiff_pi.mpr
  rintro ⟨i,j⟩
  simp only [equation_apply]
  fun_prop

private theorem along {D J : Type*} [Fintype D] [Fintype J] (R : Matrix J J ℂ)
    (S : Matrix D D ℂ) (K H : Matrix D J ℂ) (t : ℂ) :
    equation R S (flatten K+t • flatten H) =
      flatten (K*R*Kᵀ+S)+t • flatten (H*R*Kᵀ+K*R*Hᵀ) + t^2 • flatten (H*R*Hᵀ) := by
  have hu : flatten.symm (flatten K+t • flatten H) = K+t • H := by simp
  rw [equation,hu]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul,map_add,map_smul,pow_two]
  abel

theorem fderiv_equation_apply {D J : Type*} [Fintype D] [Fintype J] (R : Matrix J J ℂ)
    (S : Matrix D D ℂ) (K H : Matrix D J ℂ) :
    fderiv ℂ (equation R S) (flatten K) (flatten H) =
      flatten (H*R*Kᵀ+K*R*Hᵀ) := by
  let x := flatten K
  let v := flatten H
  have hcurve : HasDerivAt (fun t : ℂ => x+t • v) v 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    change HasDerivAt (fun t : ℂ => x i+t*v i) (v i) 0
    simpa using ((hasDerivAt_id (0:ℂ)).mul_const (v i)).const_add (x i)
  have hparam := (contDiff_equation R S).differentiable (by simp)
  have hi := (hparam x).hasFDerivAt
  have hzero : x+ (0:ℂ) • v = x := by simp
  have hc := hi.comp_hasDerivAt_of_eq 0 hcurve hzero.symm
  have hrep : (fun t : ℂ => equation R S (x+t • v)) = fun t =>
      flatten (K*R*Kᵀ+S)+t • flatten (H*R*Kᵀ+K*R*Hᵀ) + t^2 • flatten (H*R*Hᵀ) :=
    funext (along R S K H)
  have hd : HasDerivAt (fun t : ℂ =>
      flatten (K*R*Kᵀ+S)+t • flatten (H*R*Kᵀ+K*R*Hᵀ) + t^2 • flatten (H*R*Hᵀ))
      (flatten (H*R*Kᵀ+K*R*Hᵀ)) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    let c := flatten (K*R*Kᵀ+S) i
    let a := flatten (H*R*Kᵀ+K*R*Hᵀ) i
    let b := flatten (H*R*Hᵀ) i
    change HasDerivAt (fun t : ℂ => c+t*a+t^2*b) a 0
    simpa [Pi.add_def] using ((((hasDerivAt_id (0:ℂ)).mul_const a).const_add c).add
      (((hasDerivAt_id (0:ℂ)).pow 2).mul_const b))
  change HasDerivAt (fun t : ℂ => equation R S (x+t • v)) _ 0 at hc
  rw [hrep] at hc
  exact hc.unique hd

/-- At a zero of the incidence equation, directions H=-XK realize every
tangent vector to the congruence orbit of the padded residual matrix. -/
theorem orbit_le_partial_rank {D J : Type*} [Fintype D] [Fintype J]
    (R : Matrix J J ℂ) (S : Matrix D D ℂ) (k : D × J → ℂ) (h : equation R S k = 0) :
    orbitDimension S ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (equation R S) k).toLinearMap) := by
  let K := flatten.symm k
  have he : K*R*Kᵀ = -S := by
    apply eq_neg_of_add_eq_zero_left
    apply flatten.injective
    rw [map_zero]
    exact h
  have hs : (LinearMap.range (tangent S)).map flatten.toLinearMap ≤
      LinearMap.range (fderiv ℂ (equation R S) k).toLinearMap := by
    rintro _ ⟨_,⟨X,rfl⟩,rfl⟩
    refine ⟨flatten (-(X*K)),?_⟩
    change fderiv ℂ (equation R S) (flatten K) _ = _
    rw [fderiv_equation_apply]
    apply congrArg flatten
    change (-(X*K))*R*Kᵀ+K*R*(-(X*K))ᵀ = X*S+S*Xᵀ
    calc
      _ = -(X*(K*R*Kᵀ)) - (K*R*Kᵀ)*Xᵀ := by
        simp only [Matrix.neg_mul,Matrix.mul_neg,Matrix.transpose_neg,Matrix.transpose_mul,
          Matrix.mul_assoc,sub_eq_add_neg]
      _ = _ := by rw [he]; simp
  exact (flatten.finrank_map_eq (LinearMap.range (tangent S))).ge.trans (Submodule.finrank_mono hs)

theorem padded_orbit_le_incidence_partial {A B : Type*} [Fintype A] [Fintype B]
    (R : Matrix A A ℂ) (S : Matrix B B ℂ) (z : ℕ)
    (k : (((A ⊕ B) ⊕ Fin z) × (A × B)) → ℂ)
    (h : equation (R ⊗ₖ S) (paddedSum R S z) k = 0) :
    orbitDimension (paddedSum R S z) ≤ Module.finrank ℂ
      (LinearMap.range (fderiv ℂ (equation (R ⊗ₖ S) (paddedSum R S z)) k).toLinearMap) :=
  orbit_le_partial_rank _ _ _ h

/-- Analyticity under a varying pair of temporal matrices and a varying
interaction tensor. Applied to coordinate projections this also yields joint
differentiability in all incidence parameters for the chain rule. -/
theorem analytic_parameterized_incidence {A B T : Type*} [Fintype A] [Fintype B]
    [NormedAddCommGroup T] [NormedSpace ℂ T] (z : ℕ) (x : T)
    (R : T → Matrix A A ℂ) (S : T → Matrix B B ℂ)
    (K : T → ((((A ⊕ B) ⊕ Fin z) × (A × B)) → ℂ))
    (hR : ∀ i j, AnalyticAt ℂ (fun t => R t i j) x)
    (hS : ∀ i j, AnalyticAt ℂ (fun t => S t i j) x)
    (hK : ∀ u, AnalyticAt ℂ (fun t => K t u) x) :
    AnalyticAt ℂ (fun t => equation (R t ⊗ₖ S t) (paddedSum (R t) (S t) z) (K t)) x := by
  have hp (i j : (A ⊕ B) ⊕ Fin z) : AnalyticAt ℂ
      (fun t => paddedSum (R t) (S t) z i j) x := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        cases i <;> cases j <;> first | apply hR | apply hS | exact analyticAt_const
      | inr j => exact analyticAt_const
    | inr i => cases j <;> exact analyticAt_const
  have hprod (u v : A × B) : AnalyticAt ℂ (fun t => (R t ⊗ₖ S t) u v) x :=
    (hR u.1 v.1).mul (hS u.2 v.2)
  apply analyticAt_pi_iff.2
  rintro ⟨i,j⟩
  simp only [equation_apply]
  exact (univ.analyticAt_fun_sum fun b _ => (univ.analyticAt_fun_sum
    (fun a _ => (hK (i,a)).mul (hprod a b))).mul (hK (j,b))).add (hp i j)

end
end DMMAC.Genericity.Congruence