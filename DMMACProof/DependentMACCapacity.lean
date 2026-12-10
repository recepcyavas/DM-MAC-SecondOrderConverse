import DMMACProof.DependentMAC
import DMMACProof.OptimalFace
import InfoTheoryLib.RelativeEntropy.Pinsker

/-! Capacity and its unique maximizing product distribution in Section IV. -/

namespace DMMAC

open InfoTheory
open scoped BigOperators

private theorem bool_pmf_false {p : Bool → ℝ} (hp : IsPMF p) : p false = 1-p true := by
  have h := hp.sum_eq_one
  rw [Fintype.sum_bool] at h
  linarith

private theorem bool_pmf_eq_uniform_of_true {p : Bool → ℝ} (hp : IsPMF p)
    (h : p true = 1/2) : p = binaryUniform := by
  funext a
  cases a
  · rw [bool_pmf_false hp, h, binaryUniform_apply]
    norm_num
  · exact h

private theorem bool_entropy_eq {p : Bool → ℝ} (hp : IsPMF p) :
    entropy p = Real.binEntropy (p true) := by
  have he : p = fun b => if b then p true else 1-p true := by
    funext b
    cases b <;> simp [bool_pmf_false hp]
  exact (congrArg entropy he).trans (entropy_bernoulli _)

private theorem binaryUniform_entropy : entropy binaryUniform = Real.log 2 := by
  rw [bool_entropy_eq binaryUniform_isPMF, binaryUniform_apply, Real.binEntropy_eq_log_two]
  norm_num

/-- The output probability in `dep_PY` for arbitrary independent binary inputs. -/
theorem dependentMAC_output_true (q : Set.Ioo (0 : ℝ) (1/2))
    {p₁ p₂ : Bool → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    outputLaw (dependentMAC q) p₁ p₂ true =
      (1 + (p₁ true + p₂ true - 1)*(1-2*q.1))/2 := by
  simp [outputLaw_eq_sum, bool_pmf_false h₁, bool_pmf_false h₂]
  ring

/-- Entropies of the agreeing and disagreeing rows of the binary channel. -/
theorem dependentMAC_row_entropy (q : Set.Ioo (0 : ℝ) (1/2)) (a b : Bool) :
    entropy ((dependentMAC q).transition (a,b)) =
      if a = b then Real.binEntropy q.1 else Real.log 2 := by
  rw [bool_entropy_eq ((dependentMAC q).stochastic (a,b)), dependentMAC_apply]
  cases a <;> cases b <;> simp

/-- Binary Pinsker at the uniform law, expressed as an entropy deficit. -/
private theorem binaryUniform_entropy_deficit_ge {p : Bool → ℝ} (hp : IsPMF p) :
    2*(p true - 1/2)^2 ≤ Real.log 2 - entropy p := by
  have hU : binaryUniform = uniformPMF Bool := by
    funext b
    norm_num [uniformPMF, Fintype.card_bool]
  have hP := pinsker hp binaryUniform_isPMF (show AbsCont p binaryUniform from by
    intro a h
    norm_num at h)
  have hD : relEntropyReal p binaryUniform = Real.log 2 - entropy p := by
    simpa only [hU, Fintype.card_bool, Nat.cast_ofNat] using relEntropyReal_uniform hp
  have hd : l1Dist p binaryUniform = 2*|p true - 1/2| := by
    rw [l1Dist, Fintype.sum_bool, bool_pmf_false hp]
    simp only [binaryUniform_apply]
    rw [show (1:ℝ)-p true-1/2 = -(p true-1/2) by ring, abs_neg]
    ring
  rw [hD, hd, mul_pow, sq_abs] at hP
  linarith

/-- The output divergence lower bound in `dep_two`. -/
theorem dependentMAC_output_pinsker (q : Set.Ioo (0 : ℝ) (1/2))
    {p₁ p₂ : Bool → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    (1-2*q.1)^2*(p₁ true + p₂ true - 1)^2/2 ≤
      Real.log 2 - entropy (outputLaw (dependentMAC q) p₁ p₂) := by
  convert binaryUniform_entropy_deficit_ge (outputLaw_isPMF (dependentMAC q) h₁ h₂) using 1
  rw [dependentMAC_output_true q h₁ h₂]
  ring

/-- The strict upper bound on the agreeing-row divergence in `dep_dq`. -/
theorem dependentD_lt_sq (q : Set.Ioo (0 : ℝ) (1/2)) :
    dependentD q.1 < (1-2*q.1)^2 := by
  have h₀ := q.2.1
  have h₁ := q.2.2
  have hr : 0 < 1-q.1 := by linarith
  have hqlog := Real.log_lt_sub_one_of_pos (x := 2*q.1) (by positivity) (by linarith)
  have hrlog := Real.log_lt_sub_one_of_pos (x := 2*(1-q.1)) (by positivity) (by linarith)
  rw [dependentD_eq_log]
  calc
    _ < q.1*(2*q.1-1) + (1-q.1)*(2*(1-q.1)-1) :=
      add_lt_add (mul_lt_mul_of_pos_left hqlog h₀) (mul_lt_mul_of_pos_left hrlog hr)
    _ = _ := by ring

/-- Mutual information equals the agreeing-row contribution minus the output
entropy deficit, as in `dep_I`. -/
theorem dependentMAC_info_eq (q : Set.Ioo (0 : ℝ) (1/2))
    {p₁ p₂ : Bool → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    macInfo₁₂ p₁ p₂ (dependentMAC q).transition =
      dependentD q.1*(p₁ true*p₂ true + (1-p₁ true)*(1-p₂ true)) -
        (Real.log 2 - entropy (outputLaw (dependentMAC q) p₁ p₂)) := by
  change mutualInfoOf (prodDist p₁ p₂) (dependentMAC q).transition = _
  rw [mutualInfoOf_eq (h₁.prodDist h₂) (dependentMAC q).stochastic]
  change entropy (outputLaw (dependentMAC q) p₁ p₂) - _ = _
  simp [Fintype.sum_prod_type, prodDist,
    dependentMAC_row_entropy, bool_pmf_false h₁, bool_pmf_false h₂, dependentD]
  ring

/-- The squared-gap bound in `dep_cap`. -/
theorem dependentMAC_info_le (q : Set.Ioo (0 : ℝ) (1/2))
    {p₁ p₂ : Bool → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    macInfo₁₂ p₁ p₂ (dependentMAC q).transition ≤
      dependentD q.1/2 -
        ((1-2*q.1)^2-dependentD q.1)*(p₁ true+p₂ true-1)^2/2 -
        dependentD q.1*(p₁ true-p₂ true)^2/2 := by
  rw [dependentMAC_info_eq q h₁ h₂]
  refine (sub_le_sub_left (dependentMAC_output_pinsker q h₁ h₂) _).trans_eq ?_
  ring

private theorem dependentMAC_info_le_half (q : Set.Ioo (0 : ℝ) (1/2))
    {p₁ p₂ : Bool → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    macInfo₁₂ p₁ p₂ (dependentMAC q).transition ≤ dependentD q.1/2 := by
  have hA := sub_pos.mpr (dependentD_lt_sq q)
  have hB := dependentD_pos q
  refine (dependentMAC_info_le q h₁ h₂).trans ?_
  exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

private theorem productObjective_sumRate {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂]
    [Fintype Y] [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    productObjective W sumRateWeight.1 p₁ p₂ = macInfo₁₂ p₁ p₂ W.transition := by
  simp [productObjective, sumRateWeight]

theorem dependentMAC_uniform_info (q : Set.Ioo (0 : ℝ) (1/2)) :
    macInfo₁₂ binaryUniform binaryUniform (dependentMAC q).transition = dependentD q.1/2 := by
  rw [dependentMAC_info_eq q binaryUniform_isPMF binaryUniform_isPMF,
    dependentMAC_output_uniform, binaryUniform_entropy]
  simp only [binaryUniform_apply]
  ring

theorem dependentMAC_capacity (q : Set.Ioo (0 : ℝ) (1/2)) :
    weightedCapacity (dependentMAC q) sumRateWeight = dependentD q.1/2 := by
  have hmax := weightedCapacity_isGreatest_product (dependentMAC q) sumRateWeight
  apply le_antisymm
  · obtain ⟨p₁,p₂,h₁,h₂,h⟩ := hmax.1
    rw [← h, productObjective_sumRate]
    exact dependentMAC_info_le_half q h₁ h₂
  · exact hmax.2 ⟨binaryUniform,binaryUniform,binaryUniform_isPMF,binaryUniform_isPMF,
      (productObjective_sumRate _ _ _).trans (dependentMAC_uniform_info q)⟩

theorem dependentMAC_unique_optimizer (q : Set.Ioo (0 : ℝ) (1/2)) :
    IsUniqueProductMaximizer (dependentMAC q) sumRateWeight binaryUniform binaryUniform := by
  refine ⟨binaryUniform_isPMF,binaryUniform_isPMF,?_,?_⟩
  · rw [productObjective_sumRate, dependentMAC_uniform_info, dependentMAC_capacity]
  intro p₁ p₂ h₁ h₂ hopt
  rw [productObjective_sumRate, dependentMAC_capacity] at hopt
  have hA := sub_pos.mpr (dependentD_lt_sq q)
  have hB := dependentD_pos q
  have hsum := dependentMAC_info_le q h₁ h₂
  rw [hopt] at hsum
  have hx₀ : 0 ≤ ((1-2*q.1)^2-dependentD q.1)*(p₁ true+p₂ true-1)^2/2 := by positivity
  have hy₀ : 0 ≤ dependentD q.1*(p₁ true-p₂ true)^2/2 := by positivity
  have hx : p₁ true+p₂ true-1 = 0 := by
    by_contra hn
    have hpos : 0 < ((1-2*q.1)^2-dependentD q.1)*(p₁ true+p₂ true-1)^2/2 := by positivity
    linarith
  have hy : p₁ true-p₂ true = 0 := by
    by_contra hn
    have hpos : 0 < dependentD q.1*(p₁ true-p₂ true)^2/2 := by positivity
    linarith
  exact ⟨bool_pmf_eq_uniform_of_true h₁ (by linarith), bool_pmf_eq_uniform_of_true h₂ (by linarith)⟩

end DMMAC
