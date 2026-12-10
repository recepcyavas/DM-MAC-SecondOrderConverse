import DMMACProof.SubmissionGenericRankMixed
import DMMACProof.SubmissionGenericRankIncidence
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The bordered stationarity and rank-defect system in probability
coordinates. A projective tangent has one chosen coordinate equal to one. -/
namespace DMMAC.Genericity
open InfoTheory Filter Topology
open Finset hiding expect
open Classical
noncomputable section
variable {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]

abbrev BorderAux (k : I ⊕ J) := MarginalCoords I J × ({l : I ⊕ J // l ≠ k} → ℝ)
abbrev BorderPoint (O : Type*) (k : I ⊕ J) := Coordinates (Option I) (Option J) O × BorderAux k

def normalizedDirection (k : I ⊕ J) (d : {l : I ⊕ J // l ≠ k} → ℝ) (l : I ⊕ J) :=
  if h : l=k then 1 else d ⟨l,h⟩

def primal {k : I ⊕ J} (s : BorderPoint O k) : JointCoords I J O := (s.1,s.2.1)

def stationaryResidual (α : ℝ) (k : I ⊕ J) (s : BorderPoint O k) : (I ⊕ J) ⊕ O → ℝ :=
  Sum.elim (fun l => fderiv ℝ (objectiveChart α) (primal s) (0,Pi.single l 1))
    (fun o => ∑ r, jointTangent s.2.1 (normalizedDirection k s.2.2) r * s.1 (r,o))

private theorem smooth_fill_comp {T E : Type*} [Fintype T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → T → ℝ) (c : ℝ) (a : Option T) (hf : ∀ i, ContDiff ℝ 1 (fun e => f e i)) :
    ContDiff ℝ 1 (fun e => fillMarginal c (f e) a) := by
  cases a <;> simp [fillMarginal] <;> fun_prop

theorem stationaryResidual_smooth (α : ℝ) (k : I ⊕ J) {s : BorderPoint O k}
    (hz : interiorPoint (primal s)) : ContDiffAt ℝ 1 (stationaryResidual α k) s := by
  apply contDiffAt_pi.mpr
  intro l
  cases l with
  | inl a =>
    have h := (smooth_objectiveChart α hz).fderiv_right (m := 1) (by norm_num)
    have hc : ContDiff ℝ 1 (primal (O := O) (k := k)) := by unfold primal; fun_prop
    exact (h.comp s hc.contDiffAt).clm_apply contDiffAt_const
  | inr o =>
    have hdir (l : I ⊕ J) : ContDiff ℝ 1 (fun t : BorderPoint O k => normalizedDirection k t.2.2 l) := by
      by_cases he : l=k <;> simp [normalizedDirection,he] <;> fun_prop
    apply ContDiffAt.sum
    intro r _
    apply ContDiffAt.mul _ (by fun_prop)
    unfold jointTangent leftMarginal rightMarginal
    apply ContDiffAt.add
    · exact ((smooth_fill_comp (fun (t : BorderPoint O k) i => normalizedDirection k t.2.2 (.inl i)) 0 r.1 (fun i => hdir (.inl i))).mul
        (smooth_fill_comp (fun (t : BorderPoint O k) j => t.2.1 (.inr j)) 1 r.2 (fun j => by fun_prop))).contDiffAt
    · exact ((smooth_fill_comp (fun (t : BorderPoint O k) i => t.2.1 (.inl i)) 1 r.1 (fun i => by fun_prop)).mul
        (smooth_fill_comp (fun (t : BorderPoint O k) j => normalizedDirection k t.2.2 (.inr j)) 0 r.2 (fun j => hdir (.inr j)))).contDiffAt

theorem linear_sum_coordinates {E : Type*} [Fintype E] [DecidableEq E] (L : (E → ℝ) →ₗ[ℝ] ℝ) (z : E → ℝ) :
    L z = ∑ a, z a * L (Pi.single a 1) := by
  conv_lhs => rw [pi_eq_sum_univ' z,map_sum]
  simp only [map_smul,smul_eq_mul]

private theorem gradient_sum_coordinates (z : JointCoords I J O) (α : ℝ) (ell : MarginalCoords I J) :
    (∑ l, ell l * fderiv ℝ (objectiveChart α) z (0,Pi.single l 1)) =
      fderiv ℝ (objectiveChart α) z (0,ell) := by
  simpa only [LinearMap.comp_apply,LinearMap.inr_apply,ContinuousLinearMap.coe_coe] using
    (linear_sum_coordinates ((fderiv ℝ (objectiveChart α) z).toLinearMap.comp
      (LinearMap.inr ℝ (Coordinates (Option I) (Option J) O) (MarginalCoords I J))) ell).symm

def borderRowDir (k : I ⊕ J) (r : Option I × Option J) (o : O) : BorderPoint O k :=
  (Pi.single (r,o) 1,0)

theorem deriv_test (α : ℝ) (k : I ⊕ J) (s : BorderPoint O k) (r : Option I × Option J)
    (o : O) (L : (((I ⊕ J) ⊕ O) → ℝ) →ₗ[ℝ] ℝ) (hz : interiorPoint (primal s))
    (hker : ∀ b, L (fderiv ℝ (stationaryResidual α k) s b) = 0) :
    let ell : MarginalCoords I J := fun a => L (Pi.single (Sum.inl a) 1)
    let η : O → ℝ := fun a => L (Pi.single (Sum.inr a) 1)
    let m := s.2.1
    let ξ := normalizedDirection k s.2.2
    jointTangent m ell r *
      (logOdds (entry s.1 r) o-columnIntercept s.1 α (leftMarginal 1 m) (rightMarginal 1 m) r.2 o)
      -prodDist (leftMarginal 1 m) (rightMarginal 1 m) r * interceptVelocity (primal s) α ell r.2 o
      +jointTangent m ξ r * η o = 0 := by
  dsimp only
  let ell : MarginalCoords I J := fun a => L (Pi.single (Sum.inl a) 1)
  let η : O → ℝ := fun a => L (Pi.single (Sum.inr a) 1)
  let ξ := normalizedDirection k s.2.2
  let b := borderRowDir k r o
  let g (t : ℝ) := s+t • b
  have hg : HasDerivAt g b 0 := by
    simpa only [g,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const b).const_add s
  have hF := (stationaryResidual_smooth α k hz).differentiableAt (by norm_num)
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp [g])
  let φ := L.toContinuousLinearMap
  have hD := φ.hasFDerivAt.comp_hasDerivAt 0 h
  have hD' : deriv (fun t => L (stationaryResidual α k (g t))) 0 = 0 :=
    hD.deriv.trans (hker b)
  let lin (t : ℝ) := ∑ a : O, η a * ∑ i, jointTangent s.2.1 ξ i * (s.1 (i,a) +
    t*(if (i,a)=(r,o) then 1 else 0))
  have hg' (t : ℝ) : primal (g t) = primal s+t • eRow r o := by
    ext <;> simp [primal,g,b,borderRowDir,eRow,Pi.single_apply]
  have he : (fun t => L (stationaryResidual α k (g t))) =
      fun t => fderiv ℝ (objectiveChart α) (primal s+t • eRow r o) (0,ell) + lin t := by
    funext t
    rw [linear_sum_coordinates,Fintype.sum_sum_type]
    apply congrArg₂ (·+·)
    · rw [← hg',← gradient_sum_coordinates]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    · apply sum_congr rfl
      intro a _
      change _*η a = η a*_
      rw [mul_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      simp [g,b,borderRowDir,ξ,Pi.single_apply,eq_comm]
  have he2 : ∀ t, lin t = lin 0+t*(jointTangent s.2.1 ξ r*η o) := by
    intro t
    have hi (a : O) : (∑ i, jointTangent s.2.1 ξ i * (t*(if (i,a)=(r,o) then 1 else 0))) =
        if a=o then jointTangent s.2.1 ξ r*t else 0 := by
      by_cases ha : a=o
      · subst a; simp [mul_ite,Prod.mk.injEq]
      · simp [Prod.mk.injEq,ha]
    simp only [lin,zero_mul,mul_add,sum_add_distrib]
    simp_rw [hi]
    simp [mul_ite]
    ring
  have hlin : HasDerivAt lin (jointTangent s.2.1 ξ r*η o) 0 := by
    rw [funext he2]
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const _).const_add (lin 0)
  have hd1 := directionDerivative (objectiveChart α) (smooth_objectiveChart α hz) (eRow r o) (0,ell)
  rw [he] at hD'
  have hh : deriv (fun t : ℝ => fderiv ℝ (objectiveChart α) (primal s + t • eRow r o) (0,ell)+lin t) 0 =
      _ := (hd1.fun_add hlin).deriv
  rw [hh] at hD'
  have eq' := mixed_stationary_row α hz ell r o
  rw [hd1.deriv] at eq'
  exact eq'.symm ▸ hD'

end
end DMMAC.Genericity

