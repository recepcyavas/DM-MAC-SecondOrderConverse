import DMMACProof.GaussianCompensatedExponent
import DMMACProof.CompensatedDerivativeLimit
import DMMACProof.WeightedMomentRates

/-! Use the exact coupled exponent to complete the analytic part of the bilinear limit. -/
namespace DMMAC
open InfoTheory Filter Topology
open Finset hiding expect
open scoped InnerProductSpace
open Classical
noncomputable section
variable {M N D : ℕ → Type*} [∀ n, Fintype (M n)] [∀ n, Fintype (N n)] [∀ n, Fintype (D n)]

/-- The compensated quadratic and higher-order remainder estimates
suffice for Gaussian approximation of the actual interaction. -/
theorem bilinear_limit_of_coupled_rows
    (p : ∀ n, M n → ℝ) (q : ∀ n, N n → ℝ) (hp : ∀ n, IsPMF (p n)) (hq : ∀ n, IsPMF (q n))
    (hpos : ∀ n m, 0 < p n m) (X : ∀ n, M n → GaussianVector (D n))
    (R : ∀ n, GaussianCouplingRows (p n) (X n)) (r : ℕ → ℝ)
    (w : ∀ n, N n → GaussianVector (D n)) (v s : ℕ → ℝ) (V : ℝ)
    (hv : ∀ n, v n ∈ Set.Icc 0 V) (hs : ∀ n, 1 ≤ s n) :
    let μ := fun n => prodDist (p n) (q n)
    let J := fun n (z : M n × N n) => ⟪w n z.2,r n • X n z.1⟫_ℝ
    let A := fun n (z : M n × N n) => quadEval ((R n).compensatedMatrix (r n) z.1) (w n z.2)
    MomentGrowth μ s J →
    VanishingWeightedMoments μ s (fun n z => A n z-v n) →
    (∀ k, 3 ≤ k → VanishingWeightedMoments μ s (fun n z =>
      iteratedDeriv k (scalarCumulantGenerating ((R n).residualLaw (r n) z.1) (w n z.2)) 0)) →
    Tendsto (fun n => ‖expectComplex (μ n) (fun z => cf (J n z)) -
      Complex.exp (-(v n:ℂ)/2)‖) atTop (𝓝 0) := by
  intro μ J A hJ hA hHigher
  have hμ (n : ℕ) : IsPMF (μ n) := (hp n).prodDist (hq n)
  let F (n : ℕ) (z : M n × N n) := gaussianCompensatedExponent (R n) (r n) (w n) z
  let G (n : ℕ) (z : M n × N n) (t : ℝ) := J n z*t-(v n/2)*t^2
  have hGderiv (k n : ℕ) (z : M n × N n) : iteratedDeriv k (G n z) 0 =
      if k=1 then J n z else if k=2 then -v n else 0 := by
    have h : (G n z) = fun t => t*J n z-v n*t^2/2 := by funext t; unfold G; ring
    rw [h,iteratedDeriv_compensation_polynomial]
  have hGM (k : ℕ) : MomentGrowth μ s (fun n z => iteratedDeriv k (G n z) 0) := by
    simp_rw [hGderiv]
    by_cases hk : k=1
    · simpa only [hk,↓reduceIte] using hJ
    · by_cases hk' : k=2
      · simp only [hk,hk',↓reduceIte]
        intro i
        refine ⟨V^i,by have := (hv 0).1.trans (hv 0).2; positivity,0,
          Eventually.of_forall (fun n => ?_)⟩
        change expect (μ n) (fun _ => |-v n|^i) ≤ V^i*s n^0
        rw [expect_const (hμ n),abs_neg,abs_of_nonneg (hv n).1,pow_zero,mul_one]
        exact pow_le_pow_left₀ (hv n).1 (hv n).2 i
      · simpa only [hk,hk',↓reduceIte] using momentGrowth_const (s := s) hμ 0
  have hDiff (k : ℕ) : VanishingWeightedMoments μ s
      (fun n z => iteratedDeriv k (F n z) 0-iteratedDeriv k (G n z) 0) := by
    by_cases hk0 : k=0
    · subst k
      simp only [F,G,iteratedDeriv_zero,gaussianCompensatedExponent_zero _ (hpos _),
        zero_mul,mul_zero,zero_pow two_ne_zero,sub_zero,sub_self]
      exact vanishing_zero
    simp_rw [F,gaussianCompensatedExponent_derivatives _ (hpos _),hGderiv]
    by_cases hk1 : k=1
    · simp only [hk1,↓reduceIte,sub_self,J]
      exact vanishing_zero
    · by_cases hk2 : k=2
      · simp only [hk1,hk2,↓reduceIte]
        have he : (fun n (z : M n × N n) => -quadEval ((R n).compensatedMatrix (r n) z.1) (w n z.2) - -v n) =
            fun n z => -(A n z-v n) := by funext n z; dsimp [A]; ring
        change VanishingWeightedMoments μ s (fun n (z : M n × N n) => -quadEval ((R n).compensatedMatrix (r n) z.1) (w n z.2) - -v n)
        rw [he]
        intro k hk j
        simpa only [abs_neg] using hA k hk j
      · simpa only [hk1,hk2,↓reduceIte,sub_zero] using hHigher k (by omega)
  have hFM (k : ℕ) : MomentGrowth μ s (fun n z => iteratedDeriv k (F n z) 0) := by
    have h := momentGrowth_add hμ hs (momentGrowth_of_vanishing hμ (hDiff k)) (hGM k)
    have he : (fun n z => iteratedDeriv k (F n z) 0-iteratedDeriv k (G n z) 0+
        iteratedDeriv k (G n z) 0) = (fun n z => iteratedDeriv k (F n z) 0) := by funext n z; ring
    rwa [he] at h
  exact bilinear_limit_of_compensated_exponent μ hμ s hs J v V hv F
    (fun n z => gaussianCompensatedExponent_analytic _ (hpos n) _ _ z)
    (fun n z => gaussianCompensatedExponent_zero _ (hpos n) _ _ z)
    (fun n => Eventually.of_forall fun t =>
      gaussianCompensatedExponent_exp_mean (R n) (hp n) (hpos n) (hq n) (r n) (w n) t)
    hFM hGM hDiff

end
end DMMAC
