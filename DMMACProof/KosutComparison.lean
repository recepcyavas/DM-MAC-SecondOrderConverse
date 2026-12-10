import DMMACProof.LocalRates

/-! The cited average-error converse in Section II-C. The literature input is a
rate-region enlargement for individual codes. The weighted consequence uses
the same operational capacity and finite-blocklength maximum as Section II-B. -/

namespace DMMAC

open Filter Topology

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- One-sided coordinate consequence of Kosut (2022), Corollary 8, (178).
Theorem 9 supplies the regularity hypotheses for finite alphabets. This
zero-cost specialization applies to deterministic codes under average error.
The radius is common to the codes and has no dependence on a weight. -/
def KosutRegionalOuterBound (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0 : ℝ) 1) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k : ℕ in atTop,
    ∀ (M₁ M₂ : ℕ) (c : Code X₁ X₂ Y (k+1) M₁ M₂), IsCode W ε.1 c →
      ∃ R ∈ capacityRegion W,
        Real.log (M₁ : ℝ) / blockLengthReal k ≤ R.1 + K / sqrtBlock k ∧
        Real.log (M₂ : ℝ) / blockLengthReal k ≤ R.2 + K / sqrtBlock k

/-- Equation (24). After optimizing over admissible codes, the upper excess
over the first-order weighted log size is eventually at most a constant times √n. -/
theorem kosut_cStar_upper (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0 : ℝ) 1)
    (α : Set.Ioc (0 : ℝ) 1) (hK : KosutRegionalOuterBound W ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k : ℕ in atTop,
      cStar W ⟨k+1, Nat.succ_pos k⟩ ε α ≤
        blockLengthReal k * weightedCapacity W α + K * sqrtBlock k := by
  obtain ⟨K, hK₀, hall⟩ := hK
  refine ⟨(1 + α.1) * K, mul_nonneg (by linarith [α.2.1]) hK₀, ?_⟩
  filter_upwards [hall] with k hk
  obtain ⟨M₁, M₂, c, hc, heq⟩ := (cStar_isGreatest W ⟨k+1, Nat.succ_pos k⟩ ε α).1
  obtain ⟨R, hR, h₁, h₂⟩ := hk M₁ M₂ c hc
  have hreg := (weightedCapacity_isGreatest W α).2 ⟨R, hR, rfl⟩
  change R.1 + α.1 * R.2 ≤ weightedCapacity W α at hreg
  have hn : 0 < blockLengthReal k := by unfold blockLengthReal; positivity
  have hrate : weightedLogSize α.1 M₁ M₂ / blockLengthReal k ≤
      weightedCapacity W α + (1 + α.1) * (K / sqrtBlock k) := by
    rw [weightedLogSize, add_div, mul_div_assoc]
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ α.2.1.le, hreg]
  have hscale : (K / sqrtBlock k) * blockLengthReal k = K * sqrtBlock k := by
    have hs : sqrtBlock k * sqrtBlock k = blockLengthReal k := Real.mul_self_sqrt hn.le
    rw [← hs]
    field_simp [(sqrtBlock_pos k).ne']
  calc
    _ = weightedLogSize α.1 M₁ M₂ := heq
    _ ≤ (weightedCapacity W α + (1 + α.1) * (K / sqrtBlock k)) * blockLengthReal k :=
      (div_le_iff₀ hn).mp hrate
    _ = blockLengthReal k * weightedCapacity W α +
        (1 + α.1) * ((K / sqrtBlock k) * blockLengthReal k) := by ring
    _ = _ := by rw [hscale]; ring

/-- The earlier √n log n upper order, as a consequence of the sharper order.
No second copy of the older coding argument is needed to deduce this inequality. -/
theorem cStar_upper_sqrt_mul_log_of_kosut (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0 : ℝ) 1)
    (α : Set.Ioc (0 : ℝ) 1) (hK : KosutRegionalOuterBound W ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k : ℕ in atTop,
      cStar W ⟨k+1, Nat.succ_pos k⟩ ε α ≤
        blockLengthReal k * weightedCapacity W α + K * sqrtBlock k * Real.log (blockLengthReal k) := by
  obtain ⟨K, hK₀, hupper⟩ := kosut_cStar_upper W ε α hK
  have hgrow : Tendsto blockLengthReal atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlog := (Real.tendsto_log_atTop.comp hgrow).eventually_ge_atTop 1
  refine ⟨K, hK₀, ?_⟩
  filter_upwards [hupper, hlog] with k hu hl
  exact hu.trans (add_le_add_right (le_mul_of_one_le_right
    (mul_nonneg hK₀ (sqrtBlock_pos k).le) hl) _)

end DMMAC
