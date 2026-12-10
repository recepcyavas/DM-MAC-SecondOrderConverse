import DMMACProof.SubmissionGenericRankBorder
import DMMACProof.SubmissionGenericRankPosition

/-! Applying the multiplier criterion to the full bordered Jacobian. -/
namespace DMMAC.Genericity
open InfoTheory Real MeasureTheory Filter Topology
open Finset hiding expect
open Classical
noncomputable section
variable {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]

private theorem centered_scores {T : Type*} [Fintype T] (p : Option T → ℝ) (hp : ∀ i, 0 < p i)
    (v : T → ℝ) : ∑ i, p i*(fillMarginal 0 v i/p i) = 0 := by
  simpa only [mul_div_cancel₀ _ (hp _).ne'] using (fillMarginal_mass (0:ℝ) v)

private theorem tangent_factors (m d : MarginalCoords I J) (a : Option I) (b : Option J)
    (ha : 0 < leftMarginal 1 m a) (hb : 0 < rightMarginal 1 m b) :
    jointTangent m d (a,b) = prodDist (leftMarginal 1 m) (rightMarginal 1 m) (a,b) *
      (leftMarginal 0 d a/leftMarginal 1 m a + rightMarginal 0 d b/rightMarginal 1 m b) := by
  unfold jointTangent prodDist
  field_simp [ha.ne',hb.ne']

omit [Fintype O] in
private theorem tangent_nonzero (k : I ⊕ J) (s : BorderPoint O k) :
    ∃ r, jointTangent s.2.1 (normalizedDirection k s.2.2) r ≠ 0 := by
  let m := s.2.1
  let d := normalizedDirection k s.2.2
  by_contra! h
  have hleft (i : Option I) : leftMarginal 0 d i = 0 := by
    have he : (∑ j : Option J, jointTangent m d (i,j)) = 0 := by simp [m,d,h]
    simp only [jointTangent,sum_add_distrib,← mul_sum, rightMarginal,fillMarginal_mass,mul_one,mul_zero,add_zero] at he
    exact he
  have hright (j : Option J) : rightMarginal 0 d j = 0 := by
    have he : (∑ i : Option I, jointTangent m d (i,j)) = 0 := by simp [m,d,h]
    simp only [jointTangent,sum_add_distrib,← sum_mul,leftMarginal,fillMarginal_mass,one_mul,zero_mul,zero_add] at he
    exact he
  have hk : d k = 1 := by simp [d,normalizedDirection]
  have hd (i : I ⊕ J) : d i = 0 := by
    cases i with
    | inl a => exact hleft (some a)
    | inr b => exact hright (some b)
  linarith only [hk,hd k]

/-- Criterion on stochastic channel rows sufficient for the stationarity
and kernel equations together to have surjective derivative. -/
def noMultiplier (z : JointCoords I J O) (α : ℝ) : Prop :=
  ∀ (R : Option J → O → ℝ) (Q : O → ℝ) (x u : Option I → ℝ) (y v : Option J → ℝ) (η : O → ℝ),
    (∑ i, leftMarginal 1 z.2 i*x i) = 0 →
    (∑ j, rightMarginal 1 z.2 j*y j) = 0 →
    columnMultiplier (fun a b => logOdds (entry z.1 (a,b)))
      (fun b o => (1-α)*logOdds (rowMixture z.1 (columnWeight (leftMarginal 1 z.2) b)) o+α*Q o)
      R x u y v η → x=0 ∧ y=0

set_option maxHeartbeats 1200000 in
theorem stationaryResidual_regular (α : ℝ) (k : I ⊕ J) {s : BorderPoint O k}
    (hz : interiorPoint (primal s)) (hm : noMultiplier (primal s) α) :
    Function.Surjective (fderiv ℝ (stationaryResidual α k) s) := by
  let D := (fderiv ℝ (stationaryResidual α k) s).toLinearMap
  by_contra hf
  have hproper : LinearMap.range D < ⊤ := lt_top_iff_ne_top.mpr (fun hh => hf (LinearMap.range_eq_top.mp hh))
  obtain ⟨L,hL,hker⟩ := (LinearMap.range D).exists_le_ker_of_lt_top hproper
  have htest (b : BorderPoint O k) : L (fderiv ℝ (stationaryResidual α k) s b) = 0 :=
    hker ⟨b,rfl⟩
  let m := s.2.1
  let ell : MarginalCoords I J := fun a => L (Pi.single (Sum.inl a) 1)
  let η : O → ℝ := fun o => L (Pi.single (Sum.inr o) 1)
  let ξ := normalizedDirection k s.2.2
  let p := leftMarginal 1 m
  let q := rightMarginal 1 m
  let left (v : MarginalCoords I J) (a : Option I) := leftMarginal 0 v a / p a
  let right (v : MarginalCoords I J) (b : Option J) := rightMarginal 0 v b / q b
  have hfact (v : MarginalCoords I J) (a : Option I) (b : Option J) :
      jointTangent m v (a,b) = (p a*q b)*(left v a+right v b) :=
    tangent_factors m v a b (hz.2.1 a) (hz.2.2 b)
  let S := fun r o => logOdds (entry s.1 r) o - columnIntercept s.1 α p q r.2 o
  have hconst (a : Option I) (b : Option J) (o : O) :
      (left ell a+right ell b)*S (a,b) o + (left ξ a+right ξ b)*η o =
        interceptVelocity (primal s) α ell b o := by
    have h := deriv_test α k s (a,b) o L hz htest
    change jointTangent m ell (a,b)*S (a,b) o-(p a*q b)*interceptVelocity (primal s) α ell b o+
      jointTangent m ξ (a,b)*η o = 0 at h
    rw [hfact,hfact] at h
    have hn : p a*q b ≠ 0 := (mul_pos (hz.2.1 a) (hz.2.2 b)).ne'
    apply mul_left_cancel₀ hn
    linear_combination h
  have hLz := hm (interceptVelocity (primal s) α ell) (logOdds (rowMixture s.1 (prodDist p q)))
    (left ell) (left ξ) (right ell) (right ξ) η
    (centered_scores p hz.2.1 (fun i => ell (.inl i))) (centered_scores q hz.2.2 (fun j => ell (.inr j))) hconst
  have hl : ell = 0 := by
    funext i
    cases i with
    | inl a =>
      have h : ell (.inl a)/p (some a) = 0 := congrFun hLz.1 (some a)
      exact (div_eq_zero_iff.mp h).resolve_right (hz.2.1 _).ne'
    | inr b =>
      have h : ell (.inr b)/q (some b) = 0 := congrFun hLz.2 (some b)
      exact (div_eq_zero_iff.mp h).resolve_right (hz.2.2 _).ne'
  obtain ⟨r,hr⟩ := tangent_nonzero k s
  have hη (o : O) : η o = 0 := by
    have h := deriv_test α k s r o L hz htest
    change jointTangent m ell r*S r o - _*interceptVelocity (primal s) α ell r.2 o +
      jointTangent m ξ r*η o = 0 at h
    have hl0 (i : Option I) : leftMarginal 0 (0 : MarginalCoords I J) i = 0 := by
      cases i <;> simp [leftMarginal,fillMarginal]
    have hr0 (j : Option J) : rightMarginal 0 (0 : MarginalCoords I J) j = 0 := by
      cases j <;> simp [rightMarginal,fillMarginal]
    rw [hl] at h
    simp only [jointTangent,hl0,hr0,zero_mul,mul_zero,zero_add,interceptVelocity,primal,oddsVelocity,
      columnWeight,ite_self,rowMixture,sum_const_zero,zero_div,sub_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hr
  apply hL
  apply LinearMap.ext
  intro f
  change L f = 0
  rw [linear_sum_coordinates,Fintype.sum_sum_type]
  change (∑ a, f (.inl a)*ell a) + ∑ o, f (.inr o)*η o = 0
  simp [hl,hη]

end
end DMMAC.Genericity

