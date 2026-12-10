import DMMACProof.CompensatedMomentGrowth
import DMMACProof.OutputCorrelationRates

/-! Polynomial decay dominates fixed powers of the logarithmic scale. -/
namespace DMMAC
open InfoTheory Filter Topology
noncomputable section

def logScale (n : ℕ) : ℝ := max 1 (Real.log n)

theorem logScale_ge_one (n : ℕ) : 1 ≤ logScale n := le_max_left _ _

theorem logScale_power_over_rpow (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => (logScale n)^k/(n:ℝ)^r) atTop (𝓝 0) := by
  refine (log_pow_over_rpow_tendsto k hr).congr' ?_
  filter_upwards [((Real.tendsto_log_atTop).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1]
    with n hn
  change 1 ≤ Real.log (n:ℝ) at hn
  simp [logScale,max_eq_right hn]

variable {M : ℕ → Type*} [∀ n, Fintype (M n)] {p : ∀ n, M n → ℝ}

/-- A decaying upper bound on the square of each even moment implies all
of the weighted absolute-moment conditions needed in the recurrence. -/
theorem vanishing_weighted_of_even_moment_rate (hp : ∀ n, IsPMF (p n))
    (X : ∀ n, M n → ℝ)
    (hX : ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 ≤ C ∧ ∃ j : ℕ, ∃ r : ℝ, 0 < r ∧
      ∀ᶠ n : ℕ in atTop,
        (expect (p n) (fun x => (X n x)^(2*k)))^2 ≤ C*(logScale n)^j/(n:ℝ)^r) :
    VanishingWeightedMoments p logScale X := by
  intro k hk w
  obtain ⟨C,hC,j,r,hr,H⟩ := hX k hk
  let h (n : ℕ) := (logScale n)^w*expect (p n) (fun x => |X n x|^k)
  let q (n : ℕ) := C*(logScale n)^(4*w+j)/(n:ℝ)^r
  have hq : Tendsto q atTop (𝓝 0) := by
    simpa only [q,mul_div_assoc,mul_zero] using (logScale_power_over_rpow (4*w+j) hr).const_mul C
  have hs : Tendsto (fun n => Real.sqrt (Real.sqrt (q n))) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hq
    simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · exact Eventually.of_forall fun n => mul_nonneg (pow_nonneg (zero_le_one.trans (logScale_ge_one n)) _)
      (expect_nonneg (hp n).nonneg (fun _ => pow_nonneg (abs_nonneg _) _))
  · filter_upwards [H] with n hn
    let f : M n → ℝ := fun x => |X n x|^k
    have he : (expect (p n) f)^2 ≤ expect (p n) (fun x => (X n x)^(2*k)) := by
      have h := variance_nonneg (hp n).nonneg f
      rw [variance_eq (hp n)] at h
      have hs : (fun x => (f x)^2) = fun x => (X n x)^(2*k) := by
        funext x
        dsimp [f]
        rw [← pow_mul, Nat.mul_comm k 2,pow_mul |X n x| 2 k,pow_mul (X n x) 2 k,sq_abs]
      rw [hs] at h
      exact sub_nonneg.mp h
    have hb : (h n)^4 ≤ q n := by
      change (((logScale n)^w)*expect (p n) f)^4 ≤ _
      have h₀ : 0 ≤ (expect (p n) f)^2 := sq_nonneg _
      have he' := pow_le_pow_left₀ h₀ he 2
      calc
        _ = (logScale n)^(4*w)*((expect (p n) f)^2)^2 := by
          rw [mul_pow,← pow_mul,← pow_mul]
          congr 1 <;> ring
        _ ≤ (logScale n)^(4*w)*(expect (p n) (fun x => (X n x)^(2*k)))^2 :=
          mul_le_mul_of_nonneg_left he' (pow_nonneg (zero_le_one.trans (logScale_ge_one n)) _)
        _ ≤ _ := by
          have hm := mul_le_mul_of_nonneg_left hn (pow_nonneg (zero_le_one.trans (logScale_ge_one n)) (4*w))
          refine hm.trans_eq ?_
          dsimp [q]
          rw [pow_add]
          ring
    exact Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by simpa only [← pow_mul] using hb))

/-- A bounded variable with polynomially decaying second moment has
vanishing weighted moments at every positive order. -/
theorem vanishing_weighted_of_second_moment {p : ∀ n, M n → ℝ}
    (hp : ∀ n, IsPMF (p n)) (X : ∀ n, M n → ℝ)
    (L C : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) (j k : ℕ) {r : ℝ} (hr : 0 < r)
    (hBound : ∀ᶠ n : ℕ in atTop, ∀ x, |X n x| ≤ L*(logScale n)^j)
    (hSecond : ∀ᶠ n : ℕ in atTop,
      expect (p n) (fun x => (X n x)^2) ≤ C*(logScale n)^k/(n:ℝ)^r) :
    VanishingWeightedMoments p logScale X := by
  apply vanishing_weighted_of_even_moment_rate hp X
  intro m hm
  let d := 2*m-2
  let c := (L^d*C)^2
  refine ⟨c,sq_nonneg _,2*(j*d+k),2*r,by positivity,?_⟩
  filter_upwards [hBound,hSecond] with n hB hS
  let u := logScale n
  have hU : 0 ≤ u := zero_le_one.trans (logScale_ge_one n)
  let L' := L*u^j
  have hL' : 0 ≤ L' := by dsimp [L']; positivity
  have he (x : M n) : (X n x)^(2*m) ≤ (L')^d*(X n x)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hB x) d
    have heq : (X n x)^(2*m) = |X n x|^d * (X n x)^2 := by
      have hd : 2*m = d + 2 := by dsimp [d]; omega
      have ha : (X n x)^(2*m) = |X n x|^(2*m) := by simp only [pow_mul,sq_abs]
      calc _ = |X n x|^(2*m) := ha
           _ = |X n x|^d*(X n x)^2 := by rw [hd,pow_add,sq_abs]
    rw [heq]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have hM : expect (p n) (fun x => (X n x)^(2*m)) ≤
      (L')^d*(C*u^k/(n:ℝ)^r) := by
    refine (expect_mono (hp n).nonneg he).trans ?_
    rw [expect_const_mul]
    exact mul_le_mul_of_nonneg_left hS (pow_nonneg hL' _)
  have hM0 : 0 ≤ expect (p n) (fun x => (X n x)^(2*m)) := by
    apply expect_nonneg (hp n).nonneg
    intro x
    rw [pow_mul]
    positivity
  refine (pow_le_pow_left₀ hM0 hM 2).trans_eq ?_
  change (((L*u^j)^d)*(C*u^k/(n:ℝ)^r))^2 = (L^d*C)^2*u^(2*(j*d+k))/(n:ℝ)^(2*r)
  have hrw : ((n:ℝ)^r)^2 = (n:ℝ)^(2*r) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    ring
  have he : (2*(j*d+k):ℕ) = j*d*2+k*2 := by ring
  rw [← hrw,he,pow_add]
  simp only [mul_pow,div_pow,← pow_mul]
  ring

/-- A vanishing family is bounded in every fixed moment. -/
theorem momentGrowth_of_vanishing {p : ∀ n, M n → ℝ} {s : ℕ → ℝ}
    (hp : ∀ n, IsPMF (p n)) {X : ∀ n, M n → ℝ}
    (h : VanishingWeightedMoments p s X) : MomentGrowth p s X := by
  intro k
  by_cases h0 : k = 0
  · subst k
    refine ⟨1,zero_le_one,0,Eventually.of_forall fun n => ?_⟩
    simpa [expect_const (hp n)]
  · refine ⟨1,zero_le_one,0,?_⟩
    have ht := (h k (Nat.pos_of_ne_zero h0) 0).eventually_lt_const zero_lt_one
    filter_upwards [ht] with n hn
    simpa only [pow_zero,one_mul] using hn.le

end
end DMMAC
