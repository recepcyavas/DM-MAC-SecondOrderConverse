import DMMACProof.ConverseChannel

/-! The binary channel of Section IV of manuscript v6.8. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect

noncomputable section

/-- Unit weight in the paper's generalized sum rate. -/
def sumRateWeight : Set.Ioc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩

/-- The uniform binary law. -/
def binaryUniform : Bool → ℝ := fun _ => 1/2

@[simp] theorem binaryUniform_apply (a : Bool) : binaryUniform a = 1/2 := rfl

theorem binaryUniform_isPMF : IsPMF binaryUniform := by
  constructor
  · intro a
    norm_num
  · norm_num [Fintype.sum_bool]

/-- For agreeing inputs the channel is a BSC. For disagreeing inputs the
output is uniform. The rows are those of `dep_channel`. -/
def dependentMAC (q : Set.Ioo (0 : ℝ) (1/2)) : Channel Bool Bool Bool where
  transition x y := if x.1 = x.2 then
    if y = x.1 then 1-q.1 else q.1
    else 1/2
  stochastic := by
    rintro ⟨a,b⟩
    constructor
    · intro y
      have hq : q.1 < 1 := q.2.2.trans (by norm_num)
      have hq₀ := q.2.1
      have hq₁ := sub_pos.mpr hq
      dsimp
      split_ifs <;> positivity
    · cases a <;> cases b <;> simp [Fintype.sum_bool] <;> ring

@[simp] theorem dependentMAC_apply (q : Set.Ioo (0 : ℝ) (1/2)) (a b y : Bool) :
    (dependentMAC q).transition (a,b) y =
      if a = b then (if y = a then 1-q.1 else q.1) else 1/2 := rfl

theorem dependentMAC_pos (q : Set.Ioo (0 : ℝ) (1/2)) :
    ∀ xy y, 0 < (dependentMAC q).transition xy y := by
  rintro ⟨a,b⟩ y
  rw [dependentMAC_apply]
  have h₀ := q.2.1
  have h₁ : q.1 < 1 := q.2.2.trans (by norm_num)
  split_ifs <;> positivity

/-- The biased common-input divergence, in nats. -/
def dependentD (q : ℝ) : ℝ := Real.log 2 - Real.binEntropy q

theorem dependentD_eq_log (q : Set.Ioo (0 : ℝ) (1/2)) :
    dependentD q.1 = q.1 * Real.log (2*q.1) + (1-q.1) * Real.log (2*(1-q.1)) := by
  have hq : q.1 ≠ 0 := q.2.1.ne'
  have hr : 1-q.1 ≠ 0 := (sub_pos.mpr (q.2.2.trans (by norm_num : (1:ℝ)/2 < 1))).ne'
  rw [dependentD, Real.binEntropy, Real.log_inv, Real.log_inv,
    Real.log_mul (by norm_num) hq, Real.log_mul (by norm_num) hr]
  ring

theorem dependentD_pos (q : Set.Ioo (0 : ℝ) (1/2)) : 0 < dependentD q.1 := by
  apply sub_pos.mpr
  apply Real.binEntropy_lt_log_two.mpr
  exact ne_of_lt (by simpa only [one_div] using q.2.2)

theorem dependentMAC_output_uniform (q : Set.Ioo (0 : ℝ) (1/2)) :
    outputLaw (dependentMAC q) binaryUniform binaryUniform = binaryUniform := by
  funext y
  cases y <;> simp [outputLaw_eq_sum,Fintype.sum_bool] <;> ring

/-- Determinant of the two input rows and columns with one fixed output. -/
theorem dependentMAC_minor (q : Set.Ioo (0 : ℝ) (1/2)) (y : Bool) :
    (dependentMAC q).transition (false,false) y * (dependentMAC q).transition (true,true) y -
      (dependentMAC q).transition (false,true) y * (dependentMAC q).transition (true,false) y =
      -(1-2*q.1)^2/4 := by
  cases y <;> simp <;> ring

theorem dependentMAC_rank_fails (q : Set.Ioo (0 : ℝ) (1/2)) :
    ¬ outputRankCondition (dependentMAC q) binaryUniform binaryUniform := by
  intro h
  have hc := outputRank_card (dependentMAC q) h
  norm_num at hc

end
end DMMAC
