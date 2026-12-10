import DMMACProof.SubmissionCongruence
import Mathlib.Analysis.Complex.Basic

/-! The dimension estimate for the differential of the incidence projection. -/
namespace DMMAC.Genericity.Congruence
open Finset
noncomputable section

/-- Real coordinate vectors which are linearly independent over the reals remain
linearly independent in the complex coordinate space. -/
theorem ofReal_independent {D I : Type*} [Fintype I] (v : I → D → ℝ)
    (hv : LinearIndependent ℝ v) :
    LinearIndependent ℂ (fun i j => (v i j : ℂ)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  have coord (j : D) : ∑ i, g i * (v i j : ℂ) = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun h j
  have re : ∑ i, (g i).re • v i = 0 := by
    ext j
    simpa [Complex.mul_re] using congrArg Complex.re (coord j)
  have im : ∑ i, (g i).im • v i = 0 := by
    ext j
    simpa [Complex.mul_im] using congrArg Complex.im (coord j)
  apply Complex.ext
  · simpa using (Fintype.linearIndependent_iff.mp hv _ re i)
  · simpa using (Fintype.linearIndependent_iff.mp hv _ im i)

theorem real_dimension_le_complex {D : Type*} [Fintype D] (R : Submodule ℝ (D → ℝ))
    (T : Submodule ℂ (D → ℂ)) (h : ∀ v ∈ R, (fun j => (v j : ℂ)) ∈ T) :
    Module.finrank ℝ R ≤ Module.finrank ℂ T := by
  let b := Module.finBasis ℝ R
  let f (i : Fin (Module.finrank ℝ R)) : T := ⟨_,h (b i).val (b i).property⟩
  have hr := b.linearIndependent.map' R.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hc := ofReal_independent (fun i => (b i).val) hr
  have hl : LinearIndependent ℂ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    apply Fintype.linearIndependent_iff.mp hc g _ i
    have hh := congrArg T.subtype hg
    simp only [map_sum,map_smul,map_zero] at hh
    change (∑ j, g j • (T.subtype (f j))) = 0
    exact hh
  simpa using hl.fintype_card_le_finrank

/-- Restrict the derivative in the interaction coordinates to the subspace whose
images can be cancelled by varying the canonical parameters. -/
theorem differential_dimension_bound {K P E : Type*} [AddCommGroup K] [Module ℂ K]
    [FiniteDimensional ℂ K] [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (DK : K →ₗ[ℂ] E) (DP : P →ₗ[ℂ] E) :
    Module.finrank ℂ (DP.range.comap DK) + Module.finrank ℂ DK.range ≤
      Module.finrank ℂ K + Module.finrank ℂ DP.range := by
  let T := DP.range.comap DK
  let g : T →ₗ[ℂ] DP.range := (DK.comp T.subtype).codRestrict _ (fun x => x.property)
  let j : g.ker →ₗ[ℂ] DK.ker :=
    (T.subtype.comp g.ker.subtype).codRestrict _ (fun x => congrArg Subtype.val x.property)
  have hi : Function.Injective j := by
    intro x y he
    have hv := congrArg (fun z : DK.ker => (z : K)) he
    exact Subtype.ext (Subtype.ext hv)
  have hker := LinearMap.finrank_le_finrank_of_injective hi
  have hR := g.range.finrank_le
  have hg := g.finrank_range_add_finrank_ker
  have hk := DK.finrank_range_add_finrank_ker
  change Module.finrank ℂ T + _ ≤ _
  omega

end
end DMMAC.Genericity.Congruence

