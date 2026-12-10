import DMMACProof.CharacteristicFromMoments
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand

/-! Multiplication by the Gaussian power series in Appendix C. -/
namespace DMMAC
open PowerSeries Filter Topology
open Finset
open scoped BigOperators
noncomputable section

def gaussianSeries (v : ℝ) : PowerSeries ℝ :=
  PowerSeries.expand 2 (by norm_num) (PowerSeries.rescale (v/2) (PowerSeries.exp ℝ))

private theorem gaussianSeries_mul_neg (v : ℝ) : gaussianSeries v * gaussianSeries (-v) = 1 := by
  unfold gaussianSeries
  rw [← map_mul,PowerSeries.exp_mul_exp_eq_exp_add]
  have h : v/2+(-v)/2 = 0 := by ring
  rw [h,PowerSeries.rescale_zero]
  simp

theorem gaussianSeries_coeff (v : ℝ) (k : ℕ) :
    PowerSeries.coeff k (gaussianSeries v) = gaussianMoment v k/(k.factorial:ℝ) := by
  unfold gaussianSeries
  rw [PowerSeries.coeff_expand]
  by_cases hk : 2 ∣ k
  · have he : k%2=0 := Nat.dvd_iff_mod_eq_zero.1 hk
    simp only [hk, ite_true,PowerSeries.coeff_rescale,PowerSeries.coeff_exp,gaussianMoment,he]
    push_cast
    have hn : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp
  · have he : k%2≠0 := fun he => hk (Nat.dvd_iff_mod_eq_zero.2 he)
    simp [hk,gaussianMoment,he]

/-- Formal multiplication recovers the Gaussian moment errors from the
coefficients of the compensated series. -/
theorem recover_moment_coefficients (v : ℝ) (m : ℕ → ℝ) (k : ℕ) :
    let S := PowerSeries.mk fun j => m j/(j.factorial:ℝ)
    let E := gaussianSeries (-v)*S-1
    (m k-gaussianMoment v k)/(k.factorial:ℝ) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, PowerSeries.coeff ij.1 (gaussianSeries v)*PowerSeries.coeff ij.2 E := by
  intro S E
  have he : gaussianSeries v * E = S - gaussianSeries v := by
    change gaussianSeries v * (gaussianSeries (-v)*S-1) = _
    rw [mul_sub,← mul_assoc,gaussianSeries_mul_neg,one_mul,mul_one]
  rw [← PowerSeries.coeff_mul,he,map_sub,gaussianSeries_coeff]
  rw [show PowerSeries.coeff k S = m k/(k.factorial:ℝ) from PowerSeries.coeff_mk _ _]
  ring

/-- A bounded sequence of variances preserves convergence to zero when the
coefficient errors are multiplied by the Gaussian series. -/
theorem gaussian_moment_error_tendsto (v : ℕ → ℝ) (m : ℕ → ℕ → ℝ) (V : ℝ)
    (hv : ∀ n, v n ∈ Set.Icc 0 V)
    (hE : ∀ k, Tendsto (fun n => coeff k (gaussianSeries (-v n) *
      PowerSeries.mk (fun j => m n j/(j.factorial:ℝ)) - 1)) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => m n k-gaussianMoment (v n) k) atTop (𝓝 0) := by
  let S (n : ℕ) := PowerSeries.mk fun j => m n j/(j.factorial:ℝ)
  let E (n : ℕ) := gaussianSeries (-v n)*S n-1
  have hbounded (j : ℕ) : IsBoundedUnder (· ≤ ·) atTop
      (fun n => ‖coeff j (gaussianSeries (v n))‖) := by
    set C := (|V|/2)^(j/2)/((j/2).factorial:ℝ)
    have hC : 0 ≤ C := by unfold C; positivity
    refine ⟨C,Filter.eventually_map.mpr (Eventually.of_forall fun n => ?_)⟩
    change ‖coeff j (gaussianSeries (v n))‖ ≤ C
    rw [gaussianSeries_coeff]
    by_cases hj : j%2=0
    · have hjpos : 0 < (j.factorial:ℝ) := by exact_mod_cast j.factorial_pos
      have he : gaussianMoment (v n) j/(j.factorial:ℝ) =
          (v n/2)^(j/2)/((j/2).factorial:ℝ) := by
        unfold gaussianMoment
        rw [if_pos hj]
        field_simp
      rw [he,Real.norm_eq_abs,abs_of_nonneg (by have := (hv n).1; positivity)]
      unfold C
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by have := (hv n).1; positivity)
        (div_le_div_of_nonneg_right ((hv n).2.trans (le_abs_self V)) (by norm_num)) _
    · simpa [gaussianMoment,hj] using hC
  have hsum : Tendsto (fun n => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      coeff ij.1 (gaussianSeries (v n))*coeff ij.2 (E n)) atTop (𝓝 0) := by
    rw [show (0:ℝ) = ∑ _ij ∈ Finset.HasAntidiagonal.antidiagonal k, (0:ℝ) by simp]
    apply tendsto_finsetSum
    intro ij _
    exact Filter.isBoundedUnder_le_mul_tendsto_zero (hbounded ij.1) (hE ij.2)
  have hn : Tendsto (fun n => (k.factorial:ℝ) * ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      coeff ij.1 (gaussianSeries (v n))*coeff ij.2 (E n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsum.const_mul (k.factorial:ℝ)
  refine hn.congr' (Eventually.of_forall fun n => ?_)
  rw [← recover_moment_coefficients (v n) (m n) k]
  field_simp

end
end DMMAC
