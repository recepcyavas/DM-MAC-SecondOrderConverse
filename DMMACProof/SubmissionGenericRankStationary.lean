import DMMACProof.SubmissionGenericRankAlgebra
import DMMACProof.SubmissionGenericUniqueGradient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Interior stationarity for one-use rank. The probability coordinates of
each active marginal omit the two corresponding reference symbols. -/
namespace DMMAC.Genericity
open InfoTheory Real Filter Topology
open Finset hiding expect
open Classical
noncomputable section
variable {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]

abbrev MarginalCoords (I J : Type*) := (I ⊕ J) → ℝ
abbrev JointCoords (I J O : Type*) := Coordinates (Option I) (Option J) O × MarginalCoords I J

def fillMarginal {T : Type*} [Fintype T] (c : ℝ) (r : T → ℝ) : Option T → ℝ :=
  Option.elim' (c-∑ i, r i) r

def leftMarginal (c : ℝ) (r : MarginalCoords I J) := fillMarginal c (fun i => r (.inl i))
def rightMarginal (c : ℝ) (r : MarginalCoords I J) := fillMarginal c (fun i => r (.inr i))

theorem fillMarginal_mass {T : Type*} [Fintype T] (c : ℝ) (r : T → ℝ) :
    ∑ i, fillMarginal c r i = c := by simp [fillMarginal,Fintype.sum_option]

def interiorPoint (z : JointCoords I J O) : Prop :=
  (∀ r y, 0 < entry z.1 r y) ∧
  (∀ i, 0 < leftMarginal 1 z.2 i) ∧ (∀ j, 0 < rightMarginal 1 z.2 j)

theorem open_interiorPoint : IsOpen {z : JointCoords I J O | interiorPoint z} := by
  have hE (r : Option I × Option J) (y : Option O) :
      Continuous (fun z : JointCoords I J O => entry z.1 r y) := by
    cases y <;> unfold entry <;> fun_prop
  have hL (i : Option I) : Continuous (fun z : JointCoords I J O => leftMarginal 1 z.2 i) := by
    cases i <;> unfold leftMarginal fillMarginal <;> dsimp <;> fun_prop
  have hR (j : Option J) : Continuous (fun z : JointCoords I J O => rightMarginal 1 z.2 j) := by
    cases j <;> unfold rightMarginal fillMarginal <;> dsimp <;> fun_prop
  unfold interiorPoint
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun r => isOpen_iInter_of_finite fun y =>
    isOpen_lt continuous_const (hE r y)).inter ((isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (hL i)).inter (isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (hR j)))

theorem interiorPoint_pmfs {z : JointCoords I J O} (hz : interiorPoint z) :
    IsPMF (leftMarginal 1 z.2) ∧ IsPMF (rightMarginal 1 z.2) :=
  ⟨⟨fun i => (hz.2.1 i).le,fillMarginal_mass _ _⟩,
    ⟨fun j => (hz.2.2 j).le,fillMarginal_mass _ _⟩⟩

def objectiveChart (α : ℝ) (z : JointCoords I J O) : ℝ :=
  extendedObjective z.1 α (leftMarginal 1 z.2) (rightMarginal 1 z.2)

private theorem smooth_entry (r : Option I × Option J) (y : Option O) :
    ContDiff ℝ 2 (fun z : JointCoords I J O => entry z.1 r y) := by
  cases y <;> unfold entry <;> fun_prop

private theorem smooth_left (i : Option I) :
    ContDiff ℝ 2 (fun z : JointCoords I J O => leftMarginal 1 z.2 i) := by
  cases i <;> unfold leftMarginal fillMarginal <;> dsimp <;> fun_prop

private theorem smooth_right (j : Option J) :
    ContDiff ℝ 2 (fun z : JointCoords I J O => rightMarginal 1 z.2 j) := by
  cases j <;> unfold rightMarginal fillMarginal <;> dsimp <;> fun_prop

private theorem c2_entropy {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype T]
    {x : E} (F : E → T → ℝ) (hF : ∀ i, ContDiffAt ℝ 2 (fun t => F t i) x)
    (hpos : ∀ i, 0 < F x i) : ContDiffAt ℝ 2 (fun t => entropy (F t)) x := by
  change ContDiffAt ℝ 2 (fun t => -(∑ i, F t i*log (F t i))) x
  apply ContDiffAt.neg
  apply ContDiffAt.sum
  intro i _
  exact (hF i).mul ((hF i).log (hpos i).ne')

theorem smooth_objectiveChart (α : ℝ) {z : JointCoords I J O} (hz : interiorPoint z) :
    ContDiffAt ℝ 2 (objectiveChart α) z := by
  obtain ⟨hp,hq⟩ := interiorPoint_pmfs hz
  have h1 := smooth_left (I := I) (J := J) (O := O)
  have h2 := smooth_right (I := I) (J := J) (O := O)
  have he := smooth_entry (I := I) (J := J) (O := O)
  have hP (r : Option I × Option J) : ContDiff ℝ 2 (fun v : JointCoords I J O =>
      prodDist (leftMarginal 1 v.2) (rightMarginal 1 v.2) r) :=
    (h1 r.1).mul (h2 r.2)
  have hH : ContDiffAt ℝ 2 (fun v : JointCoords I J O =>
      entropy (rowMixture v.1 (prodDist (leftMarginal 1 v.2) (rightMarginal 1 v.2)))) z := by
    apply c2_entropy
    · intro y
      apply ContDiffAt.sum
      intro i _
      exact ((hP i).mul (he i y)).contDiffAt
    · exact rowMixture_positive z.1 hz.1 (hp.prodDist hq)
  have hC (j : Option J) : ContDiffAt ℝ 2 (fun v : JointCoords I J O =>
      entropy (rowMixture v.1 (columnWeight (leftMarginal 1 v.2) j))) z := by
    apply c2_entropy
    · intro y
      simp_rw [combined_column]
      apply ContDiffAt.sum
      intro i _
      exact ((h1 i).mul (he (i,j) y)).contDiffAt
    · exact rowMixture_positive z.1 hz.1 (column_pmf hp j)
  have hr (r : Option I × Option J) : ContDiffAt ℝ 2
      (fun v : JointCoords I J O => entropy (entry v.1 r)) z :=
    c2_entropy _ (fun y => (he r y).contDiffAt) (hz.1 r)
  unfold objectiveChart extendedObjective
  exact ((contDiffAt_const.mul hH).add (contDiffAt_const.mul
    (ContDiffAt.sum (fun j _ => (h2 j).contDiffAt.mul (hC j))))).sub
      (ContDiffAt.sum (fun r _ => (hP r).contDiffAt.mul (hr r)))

/-- Fermat's rule at every interior maximizing product law. The channel is
held fixed; all free coordinates of the two marginals are varied. -/
theorem interior_stationarity (α : Set.Ioc (0:ℝ) 1) {z : JointCoords I J O}
    (hz : interiorPoint z)
    (hmax : objectiveChart α.1 z = weightedCapacity (channel z.1 (fun i y => (hz.1 i y).le)) α) :
    ∀ v : MarginalCoords I J, fderiv ℝ (objectiveChart α.1) z (0,v) = 0 := by
  let g (m : MarginalCoords I J) : JointCoords I J O := (z.1,m)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have hloc : IsLocalMax (objectiveChart α.1 ∘ g) z.2 := by
    have hev : ∀ᶠ m in 𝓝 z.2, interiorPoint (g m) :=
      hg.continuousAt.preimage_mem_nhds (open_interiorPoint.mem_nhds hz)
    filter_upwards [hev] with m hm
    obtain ⟨hp,hq⟩ := interiorPoint_pmfs hm
    change objectiveChart α.1 (g m) ≤ objectiveChart α.1 z
    rw [hmax]
    rw [objectiveChart,extendedObjective_eq z.1 (fun i y => (hz.1 i y).le) α.1 hp hq]
    exact productObjective_le_weightedCapacity _ _ hp hq
  have hg' : HasFDerivAt g (ContinuousLinearMap.inr ℝ (Coordinates (Option I) (Option J) O)
      (MarginalCoords I J)) z.2 := by
    convert (hasFDerivAt_const z.1 z.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id z.2) using 1 <;> rfl
  have hf := (smooth_objectiveChart α.1 hz).differentiableAt (by norm_num)
  have h := hf.hasFDerivAt.comp z.2 hg'
  intro v
  have hc : (fderiv ℝ (objectiveChart α.1) z).comp
      (ContinuousLinearMap.inr ℝ (Coordinates (Option I) (Option J) O) (MarginalCoords I J)) = 0 :=
    h.fderiv.symm.trans hloc.fderiv_eq_zero
  exact DFunLike.congr_fun hc v

end
end DMMAC.Genericity

