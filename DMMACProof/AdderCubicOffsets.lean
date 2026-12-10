import DMMACProof.AdderCubicMeanLower
import DMMACProof.CubicRestrictedRows

/-! Bounding the two offset terms in the conditional cubic mean. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
noncomputable section

variable {I : Type*} [Fintype I]

/-- Weighted Cauchy--Schwarz for the offset of one readout at each anchor. -/
theorem sum_scaled_offset_abs_le (d u v e : I → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (he : ∀ i, |e i| ≤ b*u i*v i) :
    |∑ i, d i*e i| ≤ b*Real.sqrt ((∑ i, (d i*u i)^2)*(∑ i, (v i)^2)) := by
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun i => |d i| *u i) v
  have hcs : (∑ i, |d i| *u i*v i) ≤ Real.sqrt ((∑ i, (d i*u i)^2)*(∑ i, (v i)^2)) := by
    apply Real.le_sqrt_of_sq_le
    simpa only [mul_pow,sq_abs] using hc
  calc
    _ ≤ ∑ i, |d i*e i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |d i| *(b*u i*v i) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
    _ = b*∑ i, |d i| *u i*v i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hcs hb

variable {M N : Type*} [Fintype M] [Fintype N]

/-- The sum of the two conditional-mean offset bounds. The row functions
may already be restricted to the three colors. -/
theorem adder_triple_offsets_abs_le
    {p : M → ℝ} {q : N → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (X : M → I → ℝ) (Z : N → I → ℝ) (k l : I → I → ℝ) (d θ a b : I → ℝ)
    {β : ℝ} (hβ : 0 ≤ β)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hk : ∀ i, ∑ s, (k i s)^2 ≤ (a i)^2) (hl : ∀ i, ∑ t, (l i t)^2 ≤ (b i)^2)
    (hX : ∀ m i, |X m i| ≤ 1)
    (hp2 : ∀ v : I → ℝ, expect p (fun m => (∑ s, v s*X m s)^2) ≤ β*∑ s, (v s)^2)
    (hq2 : ∀ v : I → ℝ, expect q (fun m => (∑ s, v s*Z m s)^2) ≤ β*∑ s, (v s)^2) :
    |∑ i, d i*(∑ s, ∑ t, (k i s*l i t)*expect p (fun m => X m i*X m s*X m t))| +
      |∑ i, θ i*(∑ s, ∑ t, (k i s*l i t)*
        (centeredScalarCov p X s t+centeredScalarCov q Z s t))| ≤
    β*Real.sqrt ((∑ i, (d i*a i)^2)*(∑ i, (b i)^2)) +
      (2*β)*Real.sqrt ((∑ i, (θ i)^2)*(∑ i, (a i*b i)^2)) := by
  have hd (i : I) :=
    two_row_expect_abs_le hp (fun m => X m i) X (k i) (l i) hβ (ha i) (hb i)
      (fun m => hX m i) hp2 (hk i) (hl i)
  have he (i : I) :
      |∑ s, ∑ t, (k i s*l i t)*(centeredScalarCov p X s t+centeredScalarCov q Z s t)| ≤
        2*β*(a i*b i) := by
    have h1 := two_row_expect_abs_le hp (fun _ => 1) X (k i) (l i) hβ (ha i) (hb i)
      (fun _ => by norm_num) hp2 (hk i) (hl i)
    have h2 := two_row_expect_abs_le hq (fun _ => 1) Z (k i) (l i) hβ (ha i) (hb i)
      (fun _ => by norm_num) hq2 (hk i) (hl i)
    simp only [one_mul] at h1 h2
    simp_rw [mul_add,sum_add_distrib,centeredScalarCov]
    exact (abs_add_le ..).trans (by nlinarith only [h1,h2])
  refine add_le_add (sum_scaled_offset_abs_le d a b _ hβ hd) ?_
  simpa only [mul_one,mul_assoc,one_pow] using
    sum_scaled_offset_abs_le θ (fun _ => 1) (fun i => a i*b i) _
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hβ) (fun i => by simpa only [mul_one,mul_assoc] using he i)

end
end DMMAC
