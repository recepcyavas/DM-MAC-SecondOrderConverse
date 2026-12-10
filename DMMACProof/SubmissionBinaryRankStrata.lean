import DMMACProof.SubmissionGenericGeometry
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Regular zero sets of analytic equations used in the binary rank argument -/
namespace DMMAC.Genericity
open Set MeasureTheory Filter Topology
open Classical
noncomputable section

def axis {I : Type*} (i : I) : I → ℝ := fun j => if j=i then 1 else 0

/-- An ordered mixed coordinate derivative. -/
def mixedPartial {I : Type*} [Fintype I] (f : (I → ℝ) → ℝ) : List I → (I → ℝ) → ℝ
  | [] => f
  | i::l => fun x => fderiv ℝ (mixedPartial f l) x (axis i)

end
end DMMAC.Genericity

namespace DMMAC.Literature
open Set
/-- Mityagin, *The Zero Set of a Real Analytic Function*, arXiv:1512.07276v1,
Claim 2, equations (6a), (6b) and (8). The multi-index of the mixed partial
is represented by a word of coordinate directions. -/
axiom mityaginRegularPartial {I : Type*} [Fintype I] (U : Set (I → ℝ))
    (hopen : IsOpen U) (hc : IsConnected U) (f : (I → ℝ) → ℝ)
    (ha : ∀ x ∈ U, AnalyticAt ℝ f x) (hn : ∃ y∈U, f y≠0)
    (x : I → ℝ) (hx : x∈U) (hf : f x=0) :
    ∃ (w : List I) (i : I), Genericity.mixedPartial f w x=0 ∧
      fderiv ℝ (Genericity.mixedPartial f w) x (Genericity.axis i) ≠ 0
end DMMAC.Literature

namespace DMMAC.Genericity
open Set MeasureTheory Filter Topology
open Classical
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

private theorem derivative_eval_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (h : AnalyticAt ℝ f x) (v : E) :
    AnalyticAt ℝ (fun y => fderiv ℝ f y v) x := by
  let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  exact (ev.analyticAt _).comp h.fderiv

theorem mixedPartial_analytic {f : (I → ℝ) → ℝ} {x : I → ℝ} (h : AnalyticAt ℝ f x) (w : List I) :
    AnalyticAt ℝ (mixedPartial f w) x := by
  induction w with
  | nil => exact h
  | cons i _ ih => exact derivative_eval_analytic ih (axis i)

def fiberPartial (f : (I → ℝ) × (J → ℝ) → ℝ) (w : List J) (z : (I → ℝ) × (J → ℝ)) :=
  mixedPartial (fun b => f (z.1,b)) w z.2

private theorem fiber_derivative_rule {f : (I → ℝ) × (J → ℝ) → ℝ} (w : List J)
    {z : (I → ℝ) × (J → ℝ)} (hd : DifferentiableAt ℝ (fiberPartial f w) z) (j : J) :
    fiberPartial f (j::w) z = fderiv ℝ (fiberPartial f w) z (0,axis j) := by
  have hg : HasFDerivAt (fun b : J → ℝ => (z.1,b))
      (ContinuousLinearMap.inr ℝ (I → ℝ) (J → ℝ)) z.2 := by
    convert (hasFDerivAt_const z.1 z.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id z.2) using 1 <;> rfl
  have hh := hd.hasFDerivAt.comp z.2 hg
  change fderiv ℝ (fun b => fiberPartial f w (z.1,b)) z.2 (axis j) = _
  exact congrArg (fun L : (J → ℝ) →L[ℝ] ℝ => L (axis j)) hh.fderiv

theorem fiberPartial_analytic {f : (I → ℝ) × (J → ℝ) → ℝ} {D : Set ((I → ℝ) × (J → ℝ))}
    (ho : IsOpen D) (hf : ∀ z∈D,AnalyticAt ℝ f z) (w : List J) :
    ∀ z∈D, AnalyticAt ℝ (fiberPartial f w) z := by
  induction w with
  | nil => exact hf
  | cons j l ih =>
    intro z hz
    apply (derivative_eval_analytic (ih z hz) (0,axis j)).congr
    filter_upwards [ho.mem_nhds hz] with y hy
    exact (fiber_derivative_rule l (ih y hy).differentiableAt j).symm

section RegularImage
variable {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The image of a regular zero locus is null when its dimension is below
that of the target. Adjoin the graph equations for the smooth image map and
apply the parametric regular-value theorem. -/
theorem regular_image_null (D : Set U) (hD : IsOpen D) (F : U → E) (R : U → K → ℝ)
    (hF : ContDiffOn ℝ 1 F D) (hR : ContDiffOn ℝ 1 R D)
    (hdim : Module.finrank ℝ U < Module.finrank ℝ ((K → ℝ) × E)) :
    volume (R '' {u | u∈D ∧ Function.Surjective (fderiv ℝ F u) ∧ F u=0}) = 0 := by
  let V : Set ((K → ℝ) × U) := Set.univ ×ˢ D
  let G : (K → ℝ) × U → (K → ℝ) × E := fun z => (z.1-R z.2,F z.2)
  have hV : IsOpen V := isOpen_univ.prod hD
  have hfst : ContDiffOn ℝ 1 (Prod.fst : (K → ℝ) × U → K → ℝ) V := contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ 1 (Prod.snd : (K → ℝ) × U → U) V := contDiff_snd.contDiffOn
  have hG : ContDiffOn ℝ 1 G V :=
    (hfst.sub (hR.comp hsnd (fun _ h => h.2))).prodMk (hF.comp hsnd (fun _ h => h.2))
  apply measure_mono_null _ (project_regular_locus_null V G hV hG hdim)
  rintro x ⟨u,⟨hu,hs,hzero⟩,rfl⟩
  refine ⟨(R u,u),⟨⟨mem_univ _,hu⟩,?_,by simp [G,hzero]⟩,rfl⟩
  have hFd := (hF u hu).differentiableWithinAt (by norm_num) |>.differentiableAt (hD.mem_nhds hu)
  have hRd := (hR u hu).differentiableWithinAt (by norm_num) |>.differentiableAt (hD.mem_nhds hu)
  have fstD : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (K → ℝ) U) (R u,u) := hasFDerivAt_fst
  have sndD : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ (K → ℝ) U) (R u,u) := hasFDerivAt_snd
  have hdG := (fstD.sub (hRd.hasFDerivAt.comp (R u,u) sndD)).prodMk
    (hFd.hasFDerivAt.comp (R u,u) sndD)
  rintro ⟨a,b⟩
  obtain ⟨v,hv⟩ := hs b
  refine ⟨(a+fderiv ℝ R u v,v),?_⟩
  rw [show fderiv ℝ G (R u,u) = _ from hdG.fderiv]
  exact Prod.ext (add_sub_cancel_right _ _) hv

end RegularImage

private theorem onto_pair {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (P Q : U →L[ℝ] ℝ) (a b : U) (ha : P a ≠ 0) (hb : P b = 0) (hc : Q b ≠ 0) :
    Function.Surjective (P.prod Q) := by
  rintro ⟨u,v⟩
  let k := u/P a
  let l := (v-k*Q a)/Q b
  refine ⟨k • a+l • b,Prod.ext ?_ ?_⟩
  · change P (k • a+l • b)=u
    simp [map_add,map_smul,hb,k,ha]
  · change Q (k • a+l • b)=v
    simp [map_add,map_smul,l,hc]

/-- Two analytic equations in triangular blocks. The base test is nontrivial
on the full connected base. At each admissible base point the fiber test is
nontrivial on its connected open fiber. -/
theorem two_analytic_equations_image_null
    (D : Set ((I → ℝ) × (J → ℝ))) (hD : IsOpen D) (B : Set (I → ℝ))
    (ho : IsOpen B) (hc : IsConnected B) (f : (I → ℝ) → ℝ)
    (hf : ∀ w∈B, AnalyticAt ℝ f w) (hn : ∃ w∈B, f w≠0)
    (g : (I → ℝ) × (J → ℝ) → ℝ) (hg : ∀ z∈D,AnalyticAt ℝ g z)
    (base : ∀ z∈D,z.1∈B)
    (fiber : ∀ z∈D, ∃ T : Set (J → ℝ), IsOpen T ∧ IsConnected T ∧ z.2∈T ∧
      (∀ y∈T, AnalyticAt ℝ (fun b => g (z.1,b)) y) ∧ ∃ y∈T, g (z.1,y)≠0)
    (R : (I → ℝ) × (J → ℝ) → K → ℝ) (hR : ContDiffOn ℝ 1 R D)
    (hdim : Module.finrank ℝ ((I → ℝ) × (J → ℝ)) < Module.finrank ℝ ((K → ℝ) × (ℝ×ℝ))) :
    volume (R '' {z | z∈D ∧ f z.1=0 ∧ g z=0}) = 0 := by
  let P (w : List I) (v : List J) (z : (I → ℝ) × (J → ℝ)) := (mixedPartial f w z.1,fiberPartial g v z)
  have hP (w : List I) (v : List J) : ContDiffOn ℝ 1 (P w v) D := by
    apply AnalyticOnNhd.contDiffOn_of_completeSpace
    intro z hz
    exact ((mixedPartial_analytic (hf _ (base z hz)) w).comp ((ContinuousLinearMap.fst ℝ (I → ℝ) (J → ℝ)).analyticAt z)).prod
      (fiberPartial_analytic hD hg v _ hz)
  let C (w : List I) (v : List J) := {z | z∈D ∧ Function.Surjective (fderiv ℝ (P w v) z) ∧ P w v z=0}
  have hC (w : List I) (v : List J) : volume (R '' C w v) = 0 :=
    regular_image_null D hD (P w v) R (hP w v) hR hdim
  apply measure_mono_null _ (measure_iUnion_null fun w => measure_iUnion_null (hC w))
  rintro x ⟨z,⟨hz,hfzero,hgzero⟩,rfl⟩
  obtain ⟨w,i,hw,hi⟩ := Literature.mityaginRegularPartial B ho hc f hf hn z.1 (base z hz) hfzero
  obtain ⟨T,hT,hcT,hzT,hgT,hnT⟩ := fiber z hz
  obtain ⟨v,j,hv,hj⟩ := Literature.mityaginRegularPartial T hT hcT (fun y => g (z.1,y)) hgT hnT z.2 hzT hgzero
  apply mem_iUnion.mpr
  refine ⟨w,mem_iUnion.mpr ⟨v,⟨z,⟨hz,?_,Prod.ext hw hv⟩,rfl⟩⟩⟩
  have hbase := (mixedPartial_analytic (hf _ (base _ hz)) w).differentiableAt.hasFDerivAt.comp z hasFDerivAt_fst
  have hbor := (fiberPartial_analytic hD hg v z hz).differentiableAt
  have hdp := hbase.prodMk hbor.hasFDerivAt
  rw [show fderiv ℝ (P w v) z = _ from hdp.fderiv]
  apply onto_pair _ _ (axis i,0) (0,axis j) hi
  · simp
  · exact (fiber_derivative_rule v hbor j).symm ▸ hj

end
end DMMAC.Genericity

