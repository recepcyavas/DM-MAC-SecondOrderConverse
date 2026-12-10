import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units

/-! Projection of a regular level set when the nuisance variables have fewer
dimensions than the equations. This is applied to the incidence sets in the
sharp-alphabet note. -/
open MeasureTheory Set
noncomputable section

variable {I U E : Type*} [Fintype I]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace DMMAC.Literature

/-- The parametric transversality theorem for a point, restricted to open Euclidean
parameter and variable domains. See Guillemin and Pollack, *Differential Topology*,
p. 68, and Mas-Colell, *The Theory of General Economic Equilibrium*, p. 320,
for finite differentiability. The regularity requirement is r > max(0, dim U − dim E).
Here r = 1 and dim U < dim E. -/
axiom parametricRegularValue {I U E : Type*} [Fintype I]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Set (I → ℝ)) (T : Set U) (hS : IsOpen S) (hT : IsOpen T)
    (F : (I → ℝ) × U → E) (hF : ContDiffOn ℝ 1 F (S ×ˢ T))
    (hreg : ∀ z ∈ S ×ˢ T, F z = 0 → Function.Surjective (fderiv ℝ F z))
    (hdim : Module.finrank ℝ U < Module.finrank ℝ E) :
    ∀ᵐ s ∂volume, s ∈ S → ∀ u ∈ T, F (s,u) = 0 →
      Function.Surjective (fderiv ℝ (fun v => F (s,v)) u)

end DMMAC.Literature

namespace DMMAC.Genericity

theorem project_regular_zero_null (D : Set ((I → ℝ) × U)) (F : (I → ℝ) × U → E)
    (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hreg : ∀ z ∈ D, F z = 0 → Function.Surjective (fderiv ℝ F z))
    (hdim : Module.finrank ℝ U < Module.finrank ℝ E) :
    volume (Prod.fst '' {z | z ∈ D ∧ F z = 0}) = 0 := by
  classical
  choose S T hS hT hmemS hmemT hsub using
    fun z : D => isOpen_prod_iff.mp hD z.val.1 z.val.2 z.property
  let B (z : D) := S z ×ˢ T z
  obtain ⟨C,hC,hcov⟩ := TopologicalSpace.isOpen_iUnion_countable B
    (fun z => (hS z).prod (hT z))
  have hh (z : D) : ∀ᵐ s ∂volume, s ∈ S z → ∀ u ∈ T z, F (s,u) ≠ 0 := by
    filter_upwards [Literature.parametricRegularValue (S z) (T z) (hS z) (hT z) F
      (hF.mono (hsub z)) (fun w hw => hreg w (hsub z hw)) hdim] with s hs
    intro hs' u hu he
    exact hdim.not_ge (LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℝ (fun v => F (s,v)) u).toLinearMap) (hs hs' u hu he))
  have hgood : ∀ᵐ s ∂volume, s ∉ Prod.fst '' {z | z ∈ D ∧ F z = 0} := by
    filter_upwards [(ae_ball_iff hC).2 fun z _ => hh z] with s hs
    rintro ⟨⟨s',u⟩,⟨hd,he⟩,rfl⟩
    let z : D := ⟨(s',u),hd⟩
    have hmem : (s',u) ∈ ⋃ i ∈ C, B i := by
      rw [hcov]
      exact mem_iUnion.mpr ⟨z,hmemS z,hmemT z⟩
    obtain ⟨w,hw⟩ := mem_iUnion.mp hmem
    obtain ⟨hwC,hwB⟩ := mem_iUnion.mp hw
    exact hs w hwC hwB.1 u hwB.2 he
  simpa only [ae_iff, not_not, ofPred_mem_eq] using hgood

private theorem isOpen_surjective_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsOpen {L : V →L[ℝ] E | Function.Surjective L} := by
  let := FiniteDimensional.completeSpace ℝ E
  apply isOpen_iff_mem_nhds.mpr
  intro L hL
  obtain ⟨R,hR⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hL)
  have hcont : Continuous (fun f : V →L[ℝ] E => f.comp R) := continuous_id.clm_comp continuous_const
  have hunit : IsUnit (L.comp R) := hR ▸ isUnit_one
  filter_upwards [hcont.continuousAt.eventually (Units.isOpen.mem_nhds hunit)] with f h
  exact fun y => by
    obtain ⟨u,hu⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp h).2 y
    exact ⟨R u,hu⟩

theorem project_regular_locus_null (D : Set ((I → ℝ) × U)) (F : (I → ℝ) × U → E)
    (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hdim : Module.finrank ℝ U < Module.finrank ℝ E) :
    volume (Prod.fst '' {z | z ∈ D ∧ Function.Surjective (fderiv ℝ F z) ∧ F z = 0}) = 0 := by
  let S := D ∩ (fderiv ℝ F) ⁻¹' {L | Function.Surjective L}
  have ho : IsOpen S := (hF.continuousOn_fderiv_of_isOpen hD le_rfl).isOpen_inter_preimage
    hD isOpen_surjective_clm
  have hsub : {z | z ∈ D ∧ Function.Surjective (fderiv ℝ F z) ∧ F z = 0} ⊆
      {z | z ∈ S ∧ F z = 0} := fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  exact measure_mono_null (image_mono hsub)
    (project_regular_zero_null S F ho (hF.mono inter_subset_left) (fun _ h _ => h.2) hdim)

theorem image_null_of_lower_dimension {J : Type*} [Fintype J] (S : Set (I → ℝ))
    (f : (I → ℝ) → (J → ℝ)) (hf : DifferentiableOn ℝ f S)
    (hd : Fintype.card I < Fintype.card J) : volume (f '' S) = 0 := by
  let d := Module.finrank ℝ (J → ℝ)
  apply Measure.absolutelyContinuous_isAddHaarMeasure volume (Measure.hausdorffMeasure d)
  apply hausdorffMeasure_of_dimH_lt (d := (d : NNReal))
  apply hf.dimH_image_le.trans_lt
  apply (dimH_mono (subset_univ S)).trans_lt
  rw [Real.dimH_univ_eq_finrank]
  simpa [d,Module.finrank_pi] using hd

theorem image_null_of_equal_dimension {J : Type*} [Fintype J] (S : Set (I → ℝ))
    (f : (I → ℝ) → (J → ℝ)) (hf : DifferentiableOn ℝ f S)
    (hd : Fintype.card I = Fintype.card J) (hS : volume S = 0) : volume (f '' S) = 0 := by
  let d := Module.finrank ℝ (J → ℝ)
  apply Measure.absolutelyContinuous_isAddHaarMeasure volume (Measure.hausdorffMeasure d)
  apply hf.hausdorffMeasure_image_eq_zero (by positivity)
  change Measure.hausdorffMeasure ((Module.finrank ℝ (J → ℝ) : ℕ) : ℝ) S = 0
  rw [show Module.finrank ℝ (J → ℝ) = Module.finrank ℝ (I → ℝ) by simpa [Module.finrank_pi] using hd.symm]
  exact Measure.absolutelyContinuous_isAddHaarMeasure _ volume hS

end DMMAC.Genericity
end

