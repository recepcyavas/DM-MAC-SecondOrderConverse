import DMMACProof.SubmissionBinaryRankColumns

/-! # Stationarity in the binary column plane -/
namespace DMMAC.Genericity.BinaryPlane
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y]

private theorem conditional_to_column (W : Channel BIndex BIndex Y) (s t : ℝ) (y : Y) (b : BIndex) :
    outputGivenSecond W (law s) b y / mass W s t y =
      ∑ a, law s a*column W s t y a b := by
  simp only [outputGivenSecond,outDist,column,← mul_div_assoc,← sum_div]

private theorem plane_density (W : Channel BIndex BIndex Y) (hW : ∀ r y,0<W.transition r y)
    (s t lam : ℝ) (α : Set.Ioc (0:ℝ) 1) (hs : 0<s) (ht : 0<t)
    (h : ∀ y,firstMoment W s t y=lam*secondMoment W s t y) (y : Y) (a b : BIndex) :
    Submission.weightedInformationDensity W α (law s) (law t) ((a,b),y) =
      Real.log (1+linearInput s t lam 1 (point W s t y) a b) -
        (1-α.val)*Real.log (1+linearColumn t 1 (point W s t y) b) := by
  let v := point W s t y
  have hm := (mass_pos W hW hs ht y).ne'
  have hu (i j) : 1+linearInput s t lam 1 v i j = column W s t y i j :=
    column_as_plane W hW s t lam hs ht h y i j
  have hp : positiveTable s t lam 1 v := fun i j => (hu i j) ▸
    div_pos (hW _ _) (mass_pos W hW hs ht y)
  have e : outputGivenSecond W (law s) b y / mass W s t y = 1+linearColumn t 1 v b := by
    rw [conditional_to_column]
    simpa only [hu] using conditional_column s t lam 1 hs v b
  have hc : outputGivenSecond W (law s) b y ≠ 0 := by
    intro hz
    simp [hz] at e
    exact (positive_column hs hp b).ne e
  have hw := (hW (a,b) y).ne'
  change (1-α.val)*Real.log (W.transition (a,b) y / outputGivenSecond W (law s) b y) +
    α.val*Real.log (W.transition (a,b) y / mass W s t y) = _
  rw [← e,hu,column,Real.log_div hw hc,Real.log_div hw hm,Real.log_div hc hm]
  ring

theorem score_stationarity (W : Channel BIndex BIndex Y) (hW : ∀ r y,0<W.transition r y)
    (s t lam : ℝ) (α : Set.Ioc (0:ℝ) 1) (hs : 0<s) (ht : 0<t)
    (h : ∀ y,firstMoment W s t y=lam*secondMoment W s t y)
    (hcap : productObjective W α (law s) (law t)=weightedCapacity W α) (r : Fin 2) :
    ∑ y, mass W s t y*phi s t lam 1 α (point W s t y) r = 0 := by
  let D := Submission.weightedInformationDensity W α (law s) (law t)
  let T := fun (a b : BIndex) => if r=0 then score s a else score t b
  let μ := macJoint (law s) (law t) W.transition
  obtain ⟨h₁,h₂⟩ := Submission.optimalityConditionalMeansOfAttains W α (law_pmf s) (law_pmf t) hcap
  have e : expect μ (fun z => D z*T z.1.1 z.1.2)=0 := by
    by_cases hr : r=0
    · simp only [T,ite_eq_left hr]
      rw [meanGivenFirst_expect_test W (law s) (law t) D (score s)]
      have hm a : meanGivenFirst W (law t) D a = weightedCapacity W α := h₁ _ (law_pos hs a)
      simp only [expect,hm,mul_assoc,← mul_sum,mul_comm (score s _) (law s _),score_center s hs,mul_zero]
    · simp only [T,ite_eq_right hr]
      rw [meanGivenSecond_expect_test W (law s) (law t) D (score t)]
      have hm b : meanGivenSecond W (law s) D b = weightedCapacity W α := h₂ _ (law_pos ht b)
      simp only [expect,hm,mul_assoc,← mul_sum,mul_comm (score t _) (law t _),score_center t ht,mul_zero]
  have ep (y : Y) : mass W s t y*phi s t lam 1 α (point W s t y) r =
      ∑ i,∑ j, D ((i,j),y) * T i j * macJoint (law s) (law t) W.transition ((i,j),y) := by
    simp only [phi,average,mul_sum]
    repeat' (apply sum_congr rfl; intro _ _)
    rename_i i _ j _
    have hm := (mass_pos W hW hs ht y).ne'
    rw [show D ((i,j),y) = _ from plane_density W hW s t lam α hs ht h y i j]
    simp only [macJoint,jointOf,prodDist,T]
    rw [column_as_plane W hW s t lam hs ht h]
    unfold column
    field_simp
  rw [Finset.sum_congr rfl (fun y _ => ep y),sum_comm]
  change (∑ i,∑ y,∑ j, _) = 0
  simpa only [μ,expect,Fintype.sum_prod_type,
    sum_comm (f := fun y j => D ((_,j),y)*T _ j*macJoint (law s) (law t) W.transition ((_,j),y))]
    using e

end
end DMMAC.Genericity.BinaryPlane

