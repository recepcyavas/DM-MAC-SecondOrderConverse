import DMMACProof.DependentMAC
import DMMACProof.SumDispersionVariance
import DMMACProof.MaximalErrorComparison

/-! Conditional means and variances for a single binary channel use. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
noncomputable section

def dependentNoise (q : ℝ) : ℝ := (q*(1-q)/2) * (Real.log ((1-q)/q))^2

def dependentInteraction (q : ℝ) : ℝ := (dependentD q)^2/4

def dependentMean (q : ℝ) (a b : Bool) : ℝ := if a = b then dependentD q else 0

theorem dependentNoise_pos (q : Set.Ioo (0 : ℝ) (1/2)) : 0 < dependentNoise q.1 := by
  have hq := q.2.1
  have hc := q.2.2
  have h1 : 0 < 1-q.1 := by linarith
  have hr : 1 < (1-q.1)/q.1 := (lt_div_iff₀ hq).2 (by linarith)
  unfold dependentNoise
  exact mul_pos (div_pos (mul_pos hq h1) (by norm_num)) (sq_pos_of_pos (Real.log_pos hr))

theorem dependentInteraction_pos (q : Set.Ioo (0 : ℝ) (1/2)) : 0 < dependentInteraction q.1 :=
  div_pos (sq_pos_of_pos (dependentD_pos q)) (by norm_num)

theorem dependentMAC_sum_density (q : Set.Ioo (0 : ℝ) (1/2)) (a b y : Bool) :
    infoDensity (dependentMAC q) binaryUniform binaryUniform ((a,b),y) 1 =
      Real.log (2*(dependentMAC q).transition (a,b) y) := by
  change Real.log ((dependentMAC q).transition (a,b) y /
    outputLaw (dependentMAC q) binaryUniform binaryUniform y) = _
  rw [dependentMAC_output_uniform, binaryUniform_apply]
  congr 1
  ring

theorem dependentMAC_conditional_mean (q : Set.Ioo (0 : ℝ) (1/2)) (a b : Bool) :
    expect ((dependentMAC q).transition (a,b))
      (fun y => infoDensity (dependentMAC q) binaryUniform binaryUniform ((a,b),y) 1) =
      dependentMean q.1 a b := by
  cases a <;> cases b <;>
    simp [dependentMean,dependentD_eq_log,expect,Fintype.sum_bool,dependentMAC_sum_density] <;> ring

theorem dependentMAC_conditional_variance (q : Set.Ioo (0 : ℝ) (1/2)) (a b : Bool) :
    variance ((dependentMAC q).transition (a,b))
      (fun y => infoDensity (dependentMAC q) binaryUniform binaryUniform ((a,b),y) 1) =
      if a = b then 2*dependentNoise q.1 else 0 := by
  have hq : q.1 ≠ 0 := q.2.1.ne'
  have hr : 1-q.1 ≠ 0 := (sub_pos.mpr (q.2.2.trans (by norm_num : (1:ℝ)/2 < 1))).ne'
  have hlog : Real.log ((1-q.1)/q.1) =
      Real.log (2*(1-q.1)) - Real.log (2*q.1) := by
    rw [Real.log_div hr hq, Real.log_mul (by norm_num) hr, Real.log_mul (by norm_num) hq]
    ring
  rw [variance, dependentMAC_conditional_mean]
  cases a <;> cases b <;>
    simp [dependentMean,dependentD_eq_log,expect,Fintype.sum_bool,dependentMAC_sum_density,
      dependentNoise,hlog] <;> ring

/-- The average of the within-row variances agrees with the Section IV formula. -/
theorem dependentMAC_noise_variance (q : Set.Ioo (0 : ℝ) (1/2)) :
    noiseSumVariance (dependentMAC q) binaryUniform binaryUniform = dependentNoise q.1 := by
  calc
    _ = ∑ a, ∑ b, binaryUniform a * binaryUniform b *
        variance ((dependentMAC q).transition (a,b)) (fun y =>
          infoDensity (dependentMAC q) binaryUniform binaryUniform ((a,b),y) 1) := by
      simp only [noiseSumVariance,variance,expect]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      congr 1
      apply sum_congr rfl
      intro y _
      have hm : (∑ z, (dependentMAC q).transition (a,b) z *
          infoDensity (dependentMAC q) binaryUniform binaryUniform ((a,b),z) 1) =
          ∑ z, infoDensity (dependentMAC q) binaryUniform binaryUniform ((a,b),z) 1 *
            (dependentMAC q).transition (a,b) z := by
        exact sum_congr rfl fun z _ => mul_comm _ _
      rw [hm, mul_comm]
    _ = _ := by simp [dependentMAC_conditional_variance,Fintype.sum_bool] <;> ring

theorem dependentMAC_mean_variance (q : Set.Ioo (0 : ℝ) (1/2)) :
    variance (prodDist binaryUniform binaryUniform)
      (fun z => dependentMean q.1 z.1 z.2) = dependentInteraction q.1 := by
  simp [variance, expect, Fintype.sum_prod_type,Fintype.sum_bool,prodDist,dependentMean,
    dependentInteraction] <;> ring

theorem dependentMAC_individual_means (q : Set.Ioo (0 : ℝ) (1/2)) :
    (∀ a, meanGivenFirst (dependentMAC q) binaryUniform
      (fun z => infoDensity (dependentMAC q) binaryUniform binaryUniform z 1) a = dependentD q.1/2) ∧
    (∀ b, meanGivenSecond (dependentMAC q) binaryUniform
      (fun z => infoDensity (dependentMAC q) binaryUniform binaryUniform z 1) b = dependentD q.1/2) := by
  constructor
  · intro a
    unfold meanGivenFirst
    simp_rw [dependentMAC_conditional_mean]
    cases a <;> simp [expect, Fintype.sum_bool, dependentMean] <;> ring
  · intro b
    unfold meanGivenSecond
    simp_rw [dependentMAC_conditional_mean]
    cases b <;> simp [expect, Fintype.sum_bool, dependentMean] <;> ring

theorem dependentMAC_sum_dispersion (q : Set.Ioo (0 : ℝ) (1/2)) :
    dispersion (dependentMAC q) binaryUniform binaryUniform 1 1 =
      dependentNoise q.1 + dependentInteraction q.1 := by
  obtain ⟨h₁,h₂⟩ := dependentMAC_individual_means q
  rw [dispersion_sum_eq_variance_of_constant_means (dependentMAC q)
      binaryUniform_isPMF binaryUniform_isPMF _ _ h₁ h₂]
  change variance (jointOf (prodDist binaryUniform binaryUniform) (dependentMAC q).transition)
    (fun z => infoDensity (dependentMAC q) binaryUniform binaryUniform z 1) = _
  rw [variance_jointOf (binaryUniform_isPMF.prodDist binaryUniform_isPMF) (dependentMAC q).stochastic]
  have hmean (x : Bool × Bool) :
      expect ((dependentMAC q).transition x) (fun y =>
        infoDensity (dependentMAC q) binaryUniform binaryUniform (x,y) 1) =
        dependentMean q.1 x.1 x.2 :=
    dependentMAC_conditional_mean q x.1 x.2
  have hvar (x : Bool × Bool) :
      variance ((dependentMAC q).transition x) (fun y =>
        infoDensity (dependentMAC q) binaryUniform binaryUniform (x,y) 1) =
        if x.1 = x.2 then 2*dependentNoise q.1 else 0 :=
    dependentMAC_conditional_variance q x.1 x.2
  simp_rw [hmean,hvar]
  rw [dependentMAC_mean_variance]
  simp [expect,Fintype.sum_prod_type,Fintype.sum_bool,prodDist] <;> ring

end
end DMMAC
