import DMMACProof.SubmissionIncidenceDerivative
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Rank of the differential in the moving normal form and the two
congruence factors. Shared canonical parameters are counted only once. -/
namespace DMMAC.Genericity.Congruence
open Matrix Finset
open scoped Matrix.Norms.Elementwise Kronecker
set_option backward.isDefEq.respectTransparency false
noncomputable section

private theorem bound_rank {V W E : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (L : (V × W) →ₗ[ℂ] E) (M : Submodule ℂ E) (h : ∀ w, L (0,w) ∈ M) :
    Module.finrank ℂ (LinearMap.range L) ≤ Module.finrank ℂ V + Module.finrank ℂ M := by
  let A := L.comp (LinearMap.inl ℂ V W)
  have hsub : LinearMap.range L ≤ LinearMap.range A ⊔ M := by
    rintro _ ⟨⟨v,w⟩,rfl⟩
    have he : L (v,w) = A v+L (0,w) := by
      change L (v,w) = L (v,0)+L (0,w)
      rw [← map_add]; simp
    rw [he]
    exact Submodule.add_mem_sup ⟨v,rfl⟩ (h w)
  have hf := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) M
  have hle := Submodule.finrank_mono hsub
  have hA := A.finrank_range_le
  omega

private theorem congruence_line {D : Type*} [Fintype D] (S C H : Matrix D D ℂ) :
    HasDerivAt (fun t : ℂ => (S+t • H)*C*(S+t • H)ᵀ) (H*C*Sᵀ+S*C*Hᵀ) 0 := by
  let O := S*C*Sᵀ
  let A := H*C*Sᵀ+S*C*Hᵀ
  let B := H*C*Hᵀ
  have he : (fun t : ℂ => (S+t • H)*C*(S+t • H)ᵀ) = fun t => O+t • A+t^2 • B := by
    funext t
    simp only [O,A,B,Matrix.add_mul,Matrix.mul_add,Matrix.transpose_add,Matrix.transpose_smul,
      Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul,pow_two]
    abel
  rw [he]
  change HasDerivAt _ A 0
  simpa [Pi.add_def] using ((((hasDerivAt_id (0:ℂ)).smul_const A).const_add O).add
    (((hasDerivAt_id (0:ℂ)).pow 2).smul_const B))

private theorem congruence_line_tangent {D : Type*} [Fintype D] [DecidableEq D]
    (S C H : Matrix D D ℂ) (hu : IsUnit S.det) :
    H*C*Sᵀ+S*C*Hᵀ ∈ LinearMap.range (tangent (S*C*Sᵀ)) := by
  refine ⟨H*S⁻¹,?_⟩
  change (H*S⁻¹)*(S*C*Sᵀ)+(S*C*Sᵀ)*(H*S⁻¹)ᵀ = _
  have h : S⁻¹*S=1 := Matrix.nonsing_inv_mul S hu
  calc
    _ = H*(S⁻¹*S)*C*Sᵀ + S*C*(S⁻¹*S)ᵀ*Hᵀ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = _ := by simp only [h,Matrix.transpose_one,Matrix.mul_one]

variable {V A B : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [Fintype A] [Fintype B]

def singleFamily (C : V → Matrix A A ℂ) (p : V × Matrix A A ℂ) : Matrix A A ℂ :=
  p.2*C p.1*p.2ᵀ

def pairFamily (C₁ : V → Matrix A A ℂ) (C₂ : V → Matrix B B ℂ)
    (p : V × (Matrix A A ℂ × Matrix B B ℂ)) : Matrix A A ℂ × Matrix B B ℂ :=
  (p.2.1*C₁ p.1*p.2.1ᵀ,p.2.2*C₂ p.1*p.2.2ᵀ)

private theorem analytic_matrix {T I J : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]
    [Fintype I] [Fintype J] {F : T → Matrix I J ℂ} {x : T}
    (hf : ∀ i j, AnalyticAt ℂ (fun t => F t i j) x) : AnalyticAt ℂ F x := by
  let e := (flatten : Matrix I J ℂ ≃ₗ[ℂ] (I × J → ℂ)).toContinuousLinearEquiv
  have h : AnalyticAt ℂ (fun t => e (F t)) x := by
    apply analyticAt_pi_iff.2
    rintro ⟨i,j⟩; exact hf i j
  exact (e.symm.toContinuousLinearMap.analyticAt (e (F x))).comp (f := fun t => e (F t)) h

private theorem entry_analytic {I J : Type*} [Fintype I] [Fintype J] (i : I) (j : J) (M : Matrix I J ℂ) :
    AnalyticAt ℂ (fun T : Matrix I J ℂ => T i j) M := by
  let e := (flatten : Matrix I J ℂ ≃ₗ[ℂ] (I × J → ℂ)).toContinuousLinearEquiv
  exact ((ContinuousLinearMap.proj (R := ℂ) (i,j)).comp e.toContinuousLinearMap).analyticAt M

private theorem analytic_congruence {T I : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] [Fintype I]
    {S C : T → Matrix I I ℂ} {p : T} (hs : ∀ i j, AnalyticAt ℂ (fun t => S t i j) p)
    (hc : ∀ i j, AnalyticAt ℂ (fun t => C t i j) p) :
    AnalyticAt ℂ (fun t => S t*C t*(S t)ᵀ) p := by
  apply analytic_matrix
  intro i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact univ.analyticAt_fun_sum fun b _ => (univ.analyticAt_fun_sum
    (fun a _ => (hs i a).mul (hc a b))).mul (hs j b)

omit [FiniteDimensional ℂ V] in
/-- The parameter-to-pair map is holomorphic on the canonical-form charts. -/
theorem analytic_pairFamily (C₁ : V → Matrix A A ℂ) (C₂ : V → Matrix B B ℂ)
    (p : V × (Matrix A A ℂ × Matrix B B ℂ))
    (hc₁ : ∀ i j, AnalyticAt ℂ (fun v => C₁ v i j) p.1)
    (hc₂ : ∀ i j, AnalyticAt ℂ (fun v => C₂ v i j) p.1) : AnalyticAt ℂ (pairFamily C₁ C₂) p := by
  have h₁ : AnalyticAt ℂ (fun t : V × (Matrix A A ℂ × Matrix B B ℂ) =>
      t.2.1*C₁ t.1*t.2.1ᵀ) p := analytic_congruence
    (fun i j => (entry_analytic i j p.2.1).comp (f := fun t : V × (Matrix A A ℂ × Matrix B B ℂ) => t.2.1) (analyticAt_fst.comp analyticAt_snd))
    (fun i j => (hc₁ i j).comp (f := Prod.fst) analyticAt_fst)
  have h₂ : AnalyticAt ℂ (fun t : V × (Matrix A A ℂ × Matrix B B ℂ) =>
      t.2.2*C₂ t.1*t.2.2ᵀ) p := analytic_congruence
    (fun i j => (entry_analytic i j p.2.2).comp (f := fun t : V × (Matrix A A ℂ × Matrix B B ℂ) => t.2.2) (analyticAt_snd.comp analyticAt_snd))
    (fun i j => (hc₂ i j).comp (f := Prod.fst) analyticAt_fst)
  exact h₁.prod h₂

/-- The derivative in a change of congruence factors lies in the two orbit
tangent spaces. The canonical parameter vector stays fixed along this line. -/
theorem pair_parameter_rank [DecidableEq A] [DecidableEq B]
    (C₁ : V → Matrix A A ℂ) (C₂ : V → Matrix B B ℂ)
    (p : V × (Matrix A A ℂ × Matrix B B ℂ))
    (hc₁ : ∀ i j, AnalyticAt ℂ (fun v => C₁ v i j) p.1)
    (hc₂ : ∀ i j, AnalyticAt ℂ (fun v => C₂ v i j) p.1)
    (hS : IsUnit p.2.1.det) (hT : IsUnit p.2.2.det) :
    Module.finrank ℂ (LinearMap.range (fderiv ℂ (pairFamily C₁ C₂) p).toLinearMap) ≤
      Module.finrank ℂ V + orbitDimension (pairFamily C₁ C₂ p).1 + orbitDimension (pairFamily C₁ C₂ p).2 := by
  let f := pairFamily C₁ C₂
  let M := LinearMap.range (tangent (f p).1)
  let N := LinearMap.range (tangent (f p).2)
  have hd := (analytic_pairFamily C₁ C₂ p hc₁ hc₂).differentiableAt.hasFDerivAt
  have hr (h : Matrix A A ℂ × Matrix B B ℂ) : fderiv ℂ f p (0,h) ∈ M.prod N := by
    let w : V × (Matrix A A ℂ × Matrix B B ℂ) := (0,h)
    have path : HasDerivAt (fun t : ℂ => p+t • w) w 0 := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℂ)).smul_const w).const_add p
    have he := hd.comp_hasDerivAt_of_eq 0 path (by simp)
    have eqn : (fun t : ℂ => f (p+t • w)) = fun t =>
        ((p.2.1+t • h.1)*C₁ p.1*(p.2.1+t • h.1)ᵀ,(p.2.2+t • h.2)*C₂ p.1*(p.2.2+t • h.2)ᵀ) := by
      funext t; simp [f,pairFamily,w]
    change HasDerivAt (fun t : ℂ => f (p+t • w)) (fderiv ℂ f p w) 0 at he
    rw [eqn] at he
    have eqder := he.unique ((congruence_line p.2.1 (C₁ p.1) h.1).prodMk (congruence_line p.2.2 (C₂ p.1) h.2))
    change fderiv ℂ f p w ∈ M.prod N
    rw [eqder]
    exact ⟨congruence_line_tangent _ _ _ hS,congruence_line_tangent _ _ _ hT⟩
  have hb := bound_rank (fderiv ℂ f p).toLinearMap (M.prod N) hr
  rw [(M.prodEquiv N).finrank_eq,Module.finrank_prod] at hb
  change Module.finrank ℂ (LinearMap.range (fderiv ℂ f p).toLinearMap) ≤ Module.finrank ℂ V + Module.finrank ℂ M + Module.finrank ℂ N
  simpa only [Nat.add_assoc] using hb

/-- For one moving canonical matrix, the parameters of the canonical entries
contribute at most their number to the derivative rank. -/
theorem single_parameter_rank [DecidableEq A] (C : V → Matrix A A ℂ)
    (p : V × Matrix A A ℂ) (hc : ∀ i j, AnalyticAt ℂ (fun v => C v i j) p.1)
    (hS : IsUnit p.2.det) :
    Module.finrank ℂ (LinearMap.range (fderiv ℂ (singleFamily C) p).toLinearMap) ≤
      Module.finrank ℂ V + orbitDimension (singleFamily C p) := by
  let f := singleFamily C
  have ha : AnalyticAt ℂ f p := analytic_congruence
    (fun i j => (entry_analytic i j p.2).comp (f := Prod.snd) analyticAt_snd)
    (fun i j => (hc i j).comp (f := Prod.fst) analyticAt_fst)
  apply bound_rank _ (LinearMap.range (tangent (f p)))
  intro H
  let w : V × Matrix A A ℂ := (0,H)
  have path : HasDerivAt (fun t : ℂ => p+t • w) w 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℂ)).smul_const w).const_add p
  have he := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 path (by simp)
  have hline : (fun t : ℂ => f (p+t • w)) = fun t => (p.2+t • H)*C p.1*(p.2+t • H)ᵀ := by
    funext t; simp [f,singleFamily,w]
  change HasDerivAt (fun t : ℂ => f (p+t • w)) (fderiv ℂ f p w) 0 at he
  rw [hline] at he
  change fderiv ℂ f p w ∈ _
  rw [he.unique (congruence_line p.2 (C p.1) H)]
  exact congruence_line_tangent _ _ _ hS

/-- Chain rule for the parameter derivative of the incidence equation at a
fixed rectangular tensor. -/
theorem incidence_parameter_rank [DecidableEq A] [DecidableEq B]
    (C₁ : V → Matrix A A ℂ) (C₂ : V → Matrix B B ℂ)
    (p : V × (Matrix A A ℂ × Matrix B B ℂ))
    (hc₁ : ∀ i j, AnalyticAt ℂ (fun v => C₁ v i j) p.1)
    (hc₂ : ∀ i j, AnalyticAt ℂ (fun v => C₂ v i j) p.1)
    (hS : IsUnit p.2.1.det) (hT : IsUnit p.2.2.det) (z : ℕ)
    (k : (((A ⊕ B) ⊕ Fin z) × (A × B)) → ℂ) :
    let f := pairFamily C₁ C₂
    let F := fun t => equation ((f t).1 ⊗ₖ (f t).2) (paddedSum (f t).1 (f t).2 z) k
    Module.finrank ℂ (LinearMap.range (fderiv ℂ F p).toLinearMap) ≤
      Module.finrank ℂ V + orbitDimension (f p).1 + orbitDimension (f p).2 := by
  let f := pairFamily C₁ C₂
  let g := fun t : Matrix A A ℂ × Matrix B B ℂ => equation (t.1 ⊗ₖ t.2) (paddedSum t.1 t.2 z) k
  have hg : AnalyticAt ℂ g (f p) := analytic_parameterized_incidence z (f p) Prod.fst Prod.snd (fun _ => k)
    (fun i j => (entry_analytic i j (f p).1).comp (f := Prod.fst) analyticAt_fst)
    (fun i j => (entry_analytic i j (f p).2).comp (f := Prod.snd) analyticAt_snd)
    (fun _ => analyticAt_const)
  change Module.finrank ℂ (LinearMap.range (fderiv ℂ (g ∘ f) p).toLinearMap) ≤ _
  rw [fderiv_comp p hg.differentiableAt (analytic_pairFamily C₁ C₂ p hc₁ hc₂).differentiableAt]
  change Module.finrank ℂ (LinearMap.range (((fderiv ℂ g (f p)).toLinearMap).comp
    ((fderiv ℂ f p).toLinearMap))) ≤ _
  rw [LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans (pair_parameter_rank C₁ C₂ p hc₁ hc₂ hS hT)

end
end DMMAC.Genericity.Congruence