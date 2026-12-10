import DMMACProof.SubmissionBinaryRankPlane
import DMMACProof.SubmissionConverseOptimality
import DMMACProof.SubmissionGenericUnique

/-! # Expansion of a binary-input channel column in its four product scores -/
namespace DMMAC.Genericity.BinaryPlane
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y]

theorem score_center (s : ℝ) (hs : 0<s) : ∑ i,law s i*score s i = 0 := by
  simp only [Fin.sum_univ_two,law,score,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h : 1+s^2 ≠ 0 := by positivity
  field_simp [h,hs.ne']
  ring

private theorem point_kernel (s : ℝ) (hs : 0<s) (i k : BIndex) :
    law s k*(1+score s i*score s k) = if k=i then 1 else 0 := by
  have h : 1+s^2 ≠ 0 := by positivity
  fin_cases i <;> fin_cases k <;> norm_num [law,score] <;> field_simp [h,hs.ne'] <;> ring <;> simp

private theorem table_expansion (s t : ℝ) (hs : 0<s) (ht : 0<t) (u : BIndex → BIndex → ℝ)
    (a b : BIndex) :
    u a b = average s t u + score s a*average s t (fun i j => score s i*u i j) +
      score t b*average s t (fun i j => score t j*u i j) +
      score s a*score t b*average s t (fun i j => score s i*score t j*u i j) := by
  have e : (∑ i, ∑ j, (law s i*(1+score s a*score s i)) *
      (law t j*(1+score t b*score t j))*u i j)=u a b := by
    simp [point_kernel s hs,point_kernel t ht,ite_mul,mul_ite]
  rw [← e]
  simp only [average,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def mass (W : Channel BIndex BIndex Y) (s t : ℝ) := outputLaw W (law s) (law t)
def column (W : Channel BIndex BIndex Y) (s t : ℝ) (y : Y) (i j : BIndex) :=
  W.transition (i,j) y / mass W s t y
def firstMoment (W : Channel BIndex BIndex Y) (s t : ℝ) (y : Y) :=
  average s t fun i j => score s i * column W s t y i j
def secondMoment (W : Channel BIndex BIndex Y) (s t : ℝ) (y : Y) :=
  average s t fun i j => score t j * column W s t y i j
def interactionMoment (W : Channel BIndex BIndex Y) (s t : ℝ) (y : Y) :=
  average s t fun i j => score s i * score t j * column W s t y i j

theorem mass_pos (W : Channel BIndex BIndex Y) (hW : ∀ r y,0<W.transition r y)
    {s t : ℝ} (hs : 0<s) (ht : 0<t) (y : Y) : 0 < mass W s t y := by
  rw [mass,outputLaw_eq_sum]
  exact sum_pos (fun a _ => sum_pos (fun b _ => mul_pos
    (mul_pos (law_pos hs a) (law_pos ht b)) (hW _ _)) univ_nonempty) univ_nonempty

private theorem column_mean (W : Channel BIndex BIndex Y) (s t : ℝ) (y : Y) (hm : mass W s t y ≠ 0) :
    average s t (column W s t y) = 1 := by
  simp only [average,column,mul_div_assoc',← sum_div]
  rw [← outputLaw_eq_sum]
  exact div_self hm

theorem exact_column (W : Channel BIndex BIndex Y) (s t : ℝ) (hs : 0<s) (ht : 0<t)
    (y : Y) (hm : mass W s t y ≠ 0) (i j : BIndex) :
    column W s t y i j =
      1 + score s i*firstMoment W s t y + score t j*secondMoment W s t y +
        score s i*score t j*interactionMoment W s t y := by
  simpa only [column_mean W s t y hm,firstMoment,secondMoment,interactionMoment] using
    table_expansion s t hs ht (column W s t y) i j

theorem unnormalize_test (W : Channel BIndex BIndex Y) (s t : ℝ)
    (y : Y) (hm : mass W s t y ≠ 0) (g : BIndex → BIndex → ℝ) :
    mass W s t y * average s t (fun i j => g i j*column W s t y i j) =
      ∑ i, ∑ j, law s i*law t j*W.transition (i,j) y*g i j := by
  simp only [average,column,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  field_simp

private theorem sum_over_outputs (W : Channel BIndex BIndex Y) (s t : ℝ)
    (hm : ∀ y,mass W s t y ≠ 0) (g : BIndex → BIndex → ℝ) :
    (∑ y,mass W s t y * average s t (fun i j => g i j*column W s t y i j)) = average s t g := by
  simp_rw [unnormalize_test W s t _ (hm _) g]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [← sum_mul,← mul_sum,(W.stochastic _).sum_eq_one,mul_one]

theorem barycenter (W : Channel BIndex BIndex Y) (hW : ∀ r y,0<W.transition r y)
    (s t : ℝ) (hs : 0<s) (ht : 0<t) :
    (∑ y,mass W s t y) = 1 ∧
      (∑ y,mass W s t y*secondMoment W s t y) = 0 ∧
      (∑ y,mass W s t y*interactionMoment W s t y) = 0 := by
  refine ⟨(outputLaw_isPMF W (law_pmf s) (law_pmf t)).sum_eq_one,?_,?_⟩
  · rw [show (∑ y,mass W s t y*secondMoment W s t y) = average s t (fun _ j => score t j) from
      sum_over_outputs W s t (fun y => (mass_pos W hW hs ht y).ne') _]
    simp only [average,mul_assoc,← mul_sum,score_center t ht,mul_zero,sum_const_zero]
  · rw [show (∑ y,mass W s t y*interactionMoment W s t y) =
      average s t (fun i j => score s i*score t j) from
        sum_over_outputs W s t (fun y => (mass_pos W hW hs ht y).ne') _]
    have e (i j : BIndex) : law s i*law t j*(score s i*score t j) =
        (law s i*score s i)*(law t j*score t j) := by ring
    simp only [average,e,← mul_sum,score_center t ht,mul_zero,sum_const_zero]

def point (W : Channel BIndex BIndex Y) (s t : ℝ) (y : Y) : V :=
  ![secondMoment W s t y,interactionMoment W s t y]

theorem column_as_plane (W : Channel BIndex BIndex Y) (hW : ∀ r y,0<W.transition r y)
    (s t lam : ℝ) (hs : 0<s) (ht : 0<t) (h : ∀ y,firstMoment W s t y=lam*secondMoment W s t y)
    (y : Y) (i j : BIndex) :
    1+linearInput s t lam 1 (point W s t y) i j = column W s t y i j := by
  rw [exact_column W s t hs ht y (mass_pos W hW hs ht y).ne' i j,h]
  simp only [point,linearInput,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul]
  ring

end
end DMMAC.Genericity.BinaryPlane

