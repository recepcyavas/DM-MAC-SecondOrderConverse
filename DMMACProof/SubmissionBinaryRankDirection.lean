import DMMACProof.SubmissionBinaryRankColumns
import DMMACProof.SubmissionGenericRankAlgebra
import DMMACProof.SubmissionGenericity

/-! # A one-use rank failure forces all three columns onto a common plane -/
namespace DMMAC.Genericity.BinaryPlane
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y]

private theorem normalized_tangent (s : ℝ) (hs : 0<s) (u : BIndex → ℝ) (hu : ∑ i,u i=0) :
    ∃ c : ℝ, ∀ i,u i=c*(law s i*score s i) := by
  have h := score_center s hs
  rw [Fin.sum_univ_two] at h hu
  have hn : law s 1*score s 1 ≠ 0 := mul_ne_zero (law_pos hs 1).ne' hs.ne'
  let c := u 1/(law s 1*score s 1)
  have e : u 1=c*(law s 1*score s 1) := by dsimp [c]; rw [div_mul_cancel₀ _ hn]
  refine ⟨c,?_⟩
  intro i
  fin_cases i
  · change u 0=c*(law s 0*score s 0)
    linear_combination hu - c*h - e
  · exact e

private theorem firstRow (W : Channel BIndex BIndex Y) (s t : ℝ) (y : Y) (hm : mass W s t y≠0) :
    mass W s t y*firstMoment W s t y =
      ∑ a,(law s a*score s a)*outputGivenFirst W (law t) a y := by
  change mass W s t y*average s t (fun i j => score s i*column W s t y i j) = _
  rw [unnormalize_test W s t y hm]
  simp only [outputGivenFirst,outDist,mul_sum]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

private theorem secondRow (W : Channel BIndex BIndex Y) (s t : ℝ) (y : Y) (hm : mass W s t y≠0) :
    mass W s t y*secondMoment W s t y =
      ∑ b,(law t b*score t b)*outputGivenSecond W (law s) b y := by
  change mass W s t y*average s t (fun i j => score t j*column W s t y i j) = _
  rw [unnormalize_test W s t y hm,sum_comm]
  simp only [outputGivenSecond,outDist,mul_sum]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

theorem rank_failure_direction (W : Channel BIndex BIndex Y) (hW : ∀ r y,0<W.transition r y)
    (s t : ℝ) (hs : 0<s) (ht : 0<t) (hb : ∃ y,secondMoment W s t y≠0)
    (hRank : ¬outputRankCondition W (law s) (law t)) :
    ∃ lam : ℝ, ∀ y,firstMoment W s t y = lam*secondMoment W s t y := by
  have he : ¬ ∀ (u v : BIndex → ℝ), ∑ i,u i=0 →
      (stackedOutput W (law s) (law t)).transpose.mulVecLin (Sum.elim u v)=0 →
      u=0 ∧ v=0 := fun h => hRank (outputRank_of_tangent_injective W (law_pmf s) (law t) h)
  push Not at he
  obtain ⟨u,v,hu,hkernel,hne⟩ := he
  have hrow (y : Y) := congrFun hkernel y
  simp only [stackedOutput_apply,Pi.zero_apply] at hrow
  have hv : ∑ b,v b=0 := by
    have e : ∑ y, ((∑ a,u a*outputGivenFirst W (law t) a y)+
        ∑ b,v b*outputGivenSecond W (law s) b y) = 0 := by simp only [hrow,sum_const_zero]
    rw [sum_add_distrib,sum_comm (f := fun y a => u a*outputGivenFirst W (law t) a y),
      sum_comm (f := fun y b => v b*outputGivenSecond W (law s) b y)] at e
    simpa only [← mul_sum,(outputGivenFirst_isChannel W (law_pmf t) _).sum_eq_one,
      (outputGivenSecond_isChannel W (law_pmf s) _).sum_eq_one,mul_one,hu,zero_add] using e
  obtain ⟨c,hc⟩ := normalized_tangent s hs u hu
  obtain ⟨d,hd⟩ := normalized_tangent t ht v hv
  have e (y : Y) : c*firstMoment W s t y + d*secondMoment W s t y=0 := by
    have hp := mass_pos W hW hs ht y
    apply mul_left_cancel₀ hp.ne'
    change mass W s t y*(c*firstMoment W s t y+d*secondMoment W s t y)=mass W s t y*0
    rw [mul_add, mul_left_comm _ c, mul_left_comm _ d,
      firstRow W s t y hp.ne', secondRow W s t y hp.ne', mul_zero]
    simpa only [hc,hd,mul_assoc,← mul_sum] using hrow y
  have hn : c≠0 := by
    intro hzero
    obtain ⟨y,hy⟩ := hb
    have h := e y
    rw [hzero,zero_mul,zero_add] at h
    have h₀ : d=0 := (mul_eq_zero.mp h).resolve_right hy
    have e₁ : u=0 := funext fun a => by simp [hc,hzero]
    have e₂ : v=0 := funext fun b => by simp [hd,h₀]
    tauto
  refine ⟨-d/c,?_⟩
  intro y
  rw [div_mul_eq_mul_div,eq_div_iff hn]
  linear_combination e y

theorem nonzero_second_moment
    (x : Coordinates BIndex BIndex (Fin 2)) (hx : valid x)
    (hp : ∀ r y,0<entry x r y) (s t : ℝ) (hs : 0<s) (ht : 0<t)
    (hid : ∀ (p : BIndex → ℝ) (z : BIndex → ℝ),
      (∑ b,z b=0) → (∀ o,∑ r : BIndex×BIndex,p r.1*z r.2*x (r,o)=0) → p=0 ∨ z=0) :
    ∃ y,secondMoment (channel x hx) s t y≠0 := by
  by_contra! h
  let W := channel x hx
  let z := fun b => law t b*score t b
  have he (o : Fin 2) : ∑ r : BIndex×BIndex,law s r.1*z r.2*x (r,o)=0 := by
    have eq := secondRow W s t (some o) (mass_pos W hp hs ht _).ne'
    rw [h,mul_zero] at eq
    rw [Fintype.sum_prod_type,sum_comm]
    calc
      _ = ∑ b, z b*outputGivenSecond W (law s) b (some o) := by
        simp only [outputGivenSecond,outDist,mul_sum]
        repeat' (apply sum_congr rfl; intro _ _)
        change _ = z _ * (_ * x _)
        ring
      _ = 0 := eq.symm
  rcases hid (law s) z (score_center t ht) he with hz | hz
  · exact (law_pos hs 0).ne' (congrFun hz 0)
  · exact (mul_ne_zero (law_pos ht 1).ne' ht.ne') (congrFun hz 1)

end
end DMMAC.Genericity.BinaryPlane

