import DMMACProof.GaussianFormalSeries

/-! The last passage from the compensated moment identity to the Gaussian
characteristic function in Appendix C. -/
namespace DMMAC
open InfoTheory Filter Topology
open Finset hiding expect
open scoped BigOperators
noncomputable section

private def expTail (x : ℝ) (k : ℕ) : ℝ :=
  Real.exp x - ∑ j ∈ range k, x^j/(j.factorial:ℝ)

private theorem expTail_eq_tsum (x : ℝ) (k : ℕ) :
    expTail x k = ∑' j : ℕ, x^(j+k)/((j+k).factorial:ℝ) := by
  have hs : HasSum (fun j : ℕ => x^j/(j.factorial:ℝ)) (Real.exp x) := by
    simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have h := hs.summable.sum_add_tsum_nat_add k
  rw [hs.tsum_eq] at h
  unfold expTail
  linarith only [h]

private theorem expTail_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    expTail a k ≤ expTail b k := by
  rw [expTail_eq_tsum,expTail_eq_tsum]
  exact ((summable_nat_add_iff k).2 (Real.summable_pow_div_factorial a)).tsum_le_tsum
    (fun j => div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab _) (by positivity))
    ((summable_nat_add_iff k).2 (Real.summable_pow_div_factorial b))

private theorem expTail_tendsto (x : ℝ) : Tendsto (expTail x) atTop (𝓝 0) := by
  have hs : HasSum (fun j : ℕ => x^j/(j.factorial:ℝ)) (Real.exp x) := by
    simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  unfold expTail
  simpa only [sub_self] using (tendsto_const_nhds (x := Real.exp x)).sub hs.tendsto_sum_nat

private theorem gaussian_even_normalized (v : ℝ) {K : ℕ} (hK : 0 < K) :
    gaussianMoment v (2*K)/((2*K-1).factorial:ℝ) =
      2*(v/2)^K/((K-1).factorial:ℝ) := by
  have h₁ : (2*K).factorial = (2*K)*(2*K-1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ 2*K by omega),Nat.factorial_succ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*K)]
  have h₂ : K.factorial = K*(K-1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hK,Nat.factorial_succ]
    rw [Nat.sub_add_cancel hK]
  rw [gaussianMoment_even]
  push_cast [h₁,h₂]
  field_simp

/-- Convergence of all fixed-order moment errors suffices even when the
comparison variance varies within a bounded interval. -/
theorem bilinear_char_error_tendsto_of_moments {M : ℕ → Type*} [∀ n, Fintype (M n)]
    (p : ∀ n, M n → ℝ) (hp : ∀ n, IsPMF (p n)) (J : ∀ n, M n → ℝ)
    (v : ℕ → ℝ) (V : ℝ) (hv : ∀ n, v n ∈ Set.Icc 0 V)
    (hm : ∀ k, Tendsto (fun n => expect (p n) (fun x => (J n x)^k)-gaussianMoment (v n) k)
      atTop (𝓝 0)) :
    Tendsto (fun n => ‖expectComplex (p n) (fun x => cf (J n x)) -
      Complex.exp (-(v n:ℂ)/2)‖) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro e he
    exact Eventually.of_forall fun n => he.trans_le (norm_nonneg _)
  · intro e he
    have hV : 0 ≤ V := (hv 0).1.trans (hv 0).2
    have ht := (FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop (2:ℝ) (V/2) 1).add
      (expTail_tendsto (V/2))
    rw [zero_add] at ht
    obtain ⟨K, hK, hKbound⟩ := ((eventually_gt_atTop 0).and
      (ht.eventually_lt_const (show 0 < e/2 by positivity))).exists
    let err (n k : ℕ) := |expect (p n) (fun x => (J n x)^k)-gaussianMoment (v n) k|
    have he₁ (k : ℕ) : Tendsto (fun n => err n k) atTop (𝓝 0) := by
      simpa [err,Real.norm_eq_abs] using (hm k).norm
    have he₂ : Tendsto (fun n => (∑ j ∈ range (2*K), err n j/(j.factorial:ℝ))) atTop (𝓝 0) := by
      rw [show (0:ℝ) = ∑ _j ∈ range (2*K), (0:ℝ) by simp]
      apply tendsto_finsetSum
      intro j _
      simpa only [zero_div] using (he₁ j).div_const (j.factorial:ℝ)
    have he₃ : Tendsto (fun n => err n (2*K)/((2*K-1).factorial:ℝ)) atTop (𝓝 0) := by
      simpa only [zero_div] using (he₁ (2*K)).div_const ((2*K-1).factorial:ℝ)
    have hend := (he₂.add he₃).eventually_lt_const (by linarith only [he] : (0:ℝ)+0 < e/2)
    filter_upwards [hend] with n hn
    have h := bilinear_charFun_of_moments (hp n) (J n) (v n) K hK
    have heven (x : M n) : |J n x|^(2*K) = (J n x)^(2*K) := by
      simp only [pow_mul,sq_abs]
    simp_rw [heven,abs_of_nonneg (hv n).1] at h
    have hT := expTail_mono (by linarith only [(hv n).1] : 0 ≤ v n/2)
      (by linarith only [(hv n).2] : v n/2 ≤ V/2) K
    have hGa := gaussian_even_normalized (v n) hK
    have hmax : 2*(v n/2)^K/((K-1).factorial:ℝ) ≤ 2*(V/2)^K/((K-1).factorial:ℝ) := by
      gcongr
      · linarith only [(hv n).1]
      · exact (hv n).2
    have hrem : expect (p n) (fun x => (J n x)^(2*K))/((2*K-1).factorial:ℝ) ≤
        2*(V/2)^K/((K-1).factorial:ℝ) + err n (2*K)/((2*K-1).factorial:ℝ) := by
      have hk0 : 0 < ((2*K-1).factorial:ℝ) := by positivity
      have hx := le_abs_self (expect (p n) (fun x => (J n x)^(2*K))-gaussianMoment (v n) (2*K))
      have he := div_le_div_of_nonneg_right hx hk0.le
      rw [sub_div,hGa] at he
      linarith only [he,hmax]
    change _ ≤ _ + (∑ j ∈ range (2*K), err n j/(j.factorial:ℝ)) + expTail (v n/2) K at h
    linarith only [h,hT,hrem,hKbound,hn]

end
end DMMAC
