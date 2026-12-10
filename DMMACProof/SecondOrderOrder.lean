import DMMACProof.Achievability
import DMMACProof.KosutComparison

/-! The two-sided order statement at the end of v6.8 Section II-C. -/

namespace DMMAC

open Filter Topology Asymptotics

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- Equations (23) and (24) together bound the absolute second-order excess.
The lower half uses the hypotheses of Theorem 1; the upper half only needs
Kosut's finite-alphabet regional outer bound. -/
theorem secondOrder_excess_isBigO (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0 : ℝ) 1)
    (α : Set.Ioc (0 : ℝ) 1) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hp : IsUniqueProductMaximizer W α p₁ p₂) (hgap : positiveGap W p₁ p₂)
    (hinner : ScarlettLocalInnerBound W ε) (houter : KosutRegionalOuterBound W ε) :
    (fun k : ℕ => cStar W ⟨k+1, Nat.succ_pos k⟩ ε α -
      blockLengthReal k * weightedCapacity W α) =O[atTop] sqrtBlock := by
  obtain ⟨r, hr, hlower⟩ := secondOrder_achievability W ε α hp hgap hinner
  obtain ⟨K, _, hupper⟩ := kosut_cStar_upper W ε α houter
  let B := gaussianCoefficient (dispersion W p₁ p₂) ε α
  refine isBigO_iff.2 ⟨max K (1 - B), ?_⟩
  filter_upwards [hlower, hupper, hr.bound (show (0 : ℝ) < 1 by norm_num)] with k hl hu hsmall
  have hpos := (sqrtBlock_pos k).le
  change blockLengthReal k * weightedCapacity W α + sqrtBlock k * B + r k ≤ _ at hl
  simp only [Real.norm_eq_abs, abs_of_nonneg hpos, one_mul] at hsmall ⊢
  apply abs_le.2
  constructor
  · have hrlo := (abs_le.mp hsmall).1
    have hm := mul_le_mul_of_nonneg_right (le_max_right K (1 - B)) hpos
    nlinarith only [hl, hrlo, hm]
  · have hm := mul_le_mul_of_nonneg_right (le_max_left K (1 - B)) hpos
    linarith only [hu, hm]

end DMMAC
