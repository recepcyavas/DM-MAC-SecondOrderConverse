import DMMACProof.WeightedMomentRates
import DMMACProof.TensorContractionMoments

/-! The vanishing cumulant remainders from the finite tensor estimates. -/
namespace DMMAC
open InfoTheory Filter Topology
open Finset hiding expect
open scoped BigOperators
noncomputable section

variable {M N D : ℕ → Type*} [∀ n, Fintype (M n)] [∀ n, Fintype (N n)]
  [∀ n, Fintype (D n)]

/-- When the projection MGF and squared cumulant tensor have the sizes used
in Appendix C, a tensor contraction of order at least three vanishes in
every fixed weighted moment after normalization. -/
theorem normalized_cumulant_weighted_moments
    (p : ∀ n, M n → ℝ) (q : ∀ n, N n → ℝ)
    (hp : ∀ n, IsPMF (p n)) (hq : ∀ n, IsPMF (q n))
    (r : ℕ) (hr : 3 ≤ r)
    (C : ∀ n, M n → (Fin r → D n) → ℝ) (Z : ∀ n, N n → D n → ℝ)
    (B₀ b₀ L₀ : ℝ) (hB₀ : 0 ≤ B₀) (hb₀ : 0 < b₀) (hL₀ : 0 < L₀)
    (a b : ℕ)
    (hC : ∀ᶠ n : ℕ in atTop, ∀ m, ∑ i, (C n m i)^2 ≤ B₀*(logScale n)^a*n)
    (hZ : ∀ᶠ n : ℕ in atTop, ∀ m, ∑ d, (Z n m d)^2 ≤ L₀*n)
    (hmgf : ∀ᶠ n : ℕ in atTop, ∀ (v : D n → ℝ) (t : ℝ),
      expect (q n) (fun m => Real.exp (t*(∑ d, v d*Z n m d))) ≤
        Real.exp ((b₀*(logScale n)^b)*(∑ d, (v d)^2)*t^2)) :
    VanishingWeightedMoments (fun n => prodDist (p n) (q n)) logScale
      (fun n z => (∑ i : Fin r → D n, C n z.1 i*(∏ j, Z n z.2 (i j)))/
        (Real.sqrt (n:ℝ))^r) := by
  apply vanishing_weighted_of_even_moment_rate (fun n => (hp n).prodDist (hq n))
  intro k hk
  let c := B₀^(2*k)*(2*Real.exp 1*((r*(2*k)).factorial:ℝ))*(b₀*L₀)^(r*k)
  have hr' : 0 < r-2 := by omega
  refine ⟨c,by dsimp [c]; positivity, a*(2*k)+b*(r*k),((r-2)*k:ℕ), by positivity,?_⟩
  filter_upwards [hC,hZ,hmgf,eventually_gt_atTop (0:ℕ)] with n hC' hZ' hmgf' hn
  let u := logScale n
  let s := Real.sqrt (n:ℝ)
  let f (z : M n × N n) := ∑ i : Fin r → D n, C n z.1 i*(∏ j, Z n z.2 (i j))
  have hu : 0 < u := zero_lt_one.trans_le (logScale_ge_one n)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < s := Real.sqrt_pos.2 hn'
  have hs2 : s^2 = n := Real.sq_sqrt hn'.le
  have hA := random_tensor_contraction_moment (hp n) (hq n) r (2*k) (C n) (Z n)
    (show 0 < L₀*(n:ℝ) by positivity) (show 0 < b₀*u^b by positivity)
    (show 0 ≤ B₀*u^a*(n:ℝ) by positivity) hC' hZ' hmgf'
  let μ := prodDist (p n) (q n)
  change (expect μ (fun z => (f z/s^r)^(2*k)))^2 ≤ _
  have he : expect μ (fun z => (f z/s^r)^(2*k)) =
      (expect μ (fun z => (f z)^(2*k)))/(s^r)^(2*k) := by
    simp_rw [div_pow,div_eq_inv_mul,expect_const_mul]
  rw [he,div_pow,← pow_mul,← pow_mul]
  have hsp : s^(r*(2*k*2)) = (n:ℝ)^(r*(2*k)) := by
    rw [show r*(2*k*2)=2*(r*(2*k)) by ring,pow_mul,hs2]
  rw [hsp]
  have hN : 0 ≤ (n:ℝ)^(r*(2*k)) := by positivity
  refine (div_le_div_of_nonneg_right hA hN).trans_eq ?_
  rw [Real.rpow_natCast]
  change (B₀*u^a*(n:ℝ))^(2*k) * ((2*Real.exp 1*((r*(2*k)).factorial:ℝ))*
    (Real.sqrt ((b₀*u^b)*(L₀*n)))^(r*(2*k))) / (n:ℝ)^(r*(2*k)) =
      c*u^(a*(2*k)+b*(r*k))/(n:ℝ)^((r-2)*k:ℕ)
  have hSq : (Real.sqrt ((b₀*u^b)*(L₀*n)))^(r*(2*k)) =
      ((b₀*u^b)*(L₀*n))^(r*k) := by
    rw [show r*(2*k)=2*(r*k) by ring,pow_mul,Real.sq_sqrt (by positivity)]
  rw [hSq]
  have hnPow : r*(2*k) = (2*k+r*k)+(r-2)*k := by
    calc
      _ = (r+r)*k := by ring
      _ = ((2+r)+(r-2))*k := by congr 1; omega
      _ = _ := by ring
  simp only [mul_pow,← pow_mul]
  have hden : (n:ℝ)^(r*(2*k)) = (n:ℝ)^(2*k)*(n:ℝ)^(r*k)*(n:ℝ)^((r-2)*k) := by
    rw [hnPow,pow_add,pow_add]
  rw [hden]
  dsimp [c]
  field_simp
  ring

end
end DMMAC
