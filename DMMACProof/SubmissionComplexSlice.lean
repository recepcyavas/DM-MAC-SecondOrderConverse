import DMMACProof.SubmissionIncidenceGeometry
import DMMACProof.SubmissionIncidenceRank
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! The real interaction coordinates in the complex incidence calculation. -/
namespace DMMAC.Genericity.Congruence
open Set
noncomputable section

def embedReal (I : Type*) [Fintype I] : (I → ℝ) →L[ℝ] (I → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

variable {P E I : Type*} [Fintype I] [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P] [FiniteDimensional ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E]

def sliceMap : (P × (I → ℝ)) →L[ℝ] (P × (I → ℂ)) :=
  (ContinuousLinearMap.fst ℝ P (I → ℝ)).prod
    ((embedReal I).comp (ContinuousLinearMap.snd ℝ P (I → ℝ)))

/-- Restricting the interaction array to real entries costs no factor two in
the dimension count. The real directions embed in the complex subspace of
displacements that can be cancelled by varying the other parameters. -/
theorem real_slice_rank (H : P × (I → ℂ) → E) (x : P × (I → ℝ))
    (hH : DifferentiableAt ℂ H (sliceMap x)) :
    let D := fderiv ℂ H (sliceMap x)
    let A := D.comp (ContinuousLinearMap.inl ℂ P (I → ℂ))
    let B := D.comp (ContinuousLinearMap.inr ℂ P (I → ℂ))
    let π := ContinuousLinearMap.snd ℝ P (I → ℝ)
    Module.finrank ℝ ((LinearMap.ker (fderiv ℝ (H ∘ sliceMap) x).toLinearMap).map π.toLinearMap) +
      Module.finrank ℂ B.toLinearMap.range ≤ Fintype.card I + Module.finrank ℂ A.toLinearMap.range := by
  intro D A B π
  let T := A.toLinearMap.range.comap B.toLinearMap
  have hder := ((hH.hasFDerivAt.restrictScalars ℝ).comp x
    (sliceMap (I := I) (P := P)).hasFDerivAt).fderiv
  let R := ((LinearMap.ker (fderiv ℝ (H ∘ sliceMap) x).toLinearMap).map π.toLinearMap)
  have hmem (v : I → ℝ) (hv : v ∈ R) : (fun j => (v j : ℂ)) ∈ T := by
    obtain ⟨⟨w,k⟩,hw,rfl⟩ := hv
    change (fderiv ℝ (H ∘ sliceMap) x) (w,k) = 0 at hw
    rw [hder] at hw
    change D (w,embedReal I k) = 0 at hw
    change ∃ y, D (y,0) = D (0,embedReal I k)
    refine ⟨-w,?_⟩
    have hs : D (w,0) + D (0,embedReal I k) = 0 := by simpa [← map_add] using hw
    rw [show (-w,0) = -((w,0) : P × (I → ℂ)) by simp,map_neg]
    exact neg_eq_of_add_eq_zero_right hs
  have h₁ := real_dimension_le_complex R T hmem
  have h₂ := differential_dimension_bound B.toLinearMap A.toLinearMap
  rw [Module.finrank_pi] at h₂
  exact (Nat.add_le_add_right h₁ _).trans h₂

end
end DMMAC.Genericity.Congruence

