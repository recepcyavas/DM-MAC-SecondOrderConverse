import DMMACProof.Pentagon
import InfoTheoryLib.Network.MACCardinality

/-! Section II-B: the operational region and the two-value time-sharing bound. -/

namespace DMMAC

open InfoTheory Finset
open scoped BigOperators

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The operational capacity region in the nonnegative quadrant of the paper. -/
def capacityRegion (W : Channel X₁ X₂ Y) : Set (ℝ × ℝ) :=
  {R | (0 ≤ R.1 ∧ 0 ≤ R.2) ∧ R ∈ macCapacityRegion W.transition}

/-- Any convex average of two real numbers strictly below t is strictly below t. -/
private theorem mix_lt {x y t a b : ℝ} (hx : x < t) (hy : y < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : a*x + b*y < t :=
  calc
    _ ≤ a * max x y + b * max x y :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = max x y := by rw [← add_mul, hab, one_mul]
    _ < t := max_lt hx hy

/-- The library's open rate sets extend below zero. They all contain (-1,-1). -/
private theorem rateUnion_connected (W : Channel X₁ X₂ Y) :
    IsConnected (macRateRegions W.transition) := by
  let o : ℝ × ℝ := (-1,-1)
  have center {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
      o ∈ macRateRegion W.transition p₁ p₂ := by
    have hA := macInfo₁_nonneg h₁ h₂ W.stochastic
    have hB := macInfo₂_nonneg h₁ h₂ W.stochastic
    have hC := hA.trans (macInfo₁_le_macInfo₁₂ h₁ h₂ W.stochastic)
    exact ⟨by change (-1:ℝ) < _; linarith, by change (-1:ℝ) < _; linarith,
      by change (-1:ℝ) + -1 < _; linarith⟩
  have ho : o ∈ macRateRegions W.transition :=
    ⟨uniformPMF X₁, uniformPMF X₂, uniformPMF_isPMF, uniformPMF_isPMF,
      center uniformPMF_isPMF uniformPMF_isPMF⟩
  have hstar : StarConvex ℝ o (macRateRegions W.transition) := by
    rintro R ⟨p₁, p₂, h₁, h₂, hx, hy, hs⟩ a b ha hb hab
    obtain ⟨ox, oy, os⟩ := center h₁ h₂
    refine ⟨p₁, p₂, h₁, h₂, mix_lt ox hx ha hb hab, mix_lt oy hy ha hb hab, ?_⟩
    change (a * o.1 + b * R.1) + (a * o.2 + b * R.2) < _
    linarith only [show a * (o.1 + o.2) + b * (R.1 + R.2) < _ from mix_lt os hs ha hb hab]
  exact (hstar.isPathConnected ho).isConnected

/-- Preserve just the two rate coordinates of a mixture. Closedness of the
two-state region is used separately to include boundary points. -/
private theorem convexHull_subset_binary (W : Channel X₁ X₂ Y) :
    convexHull ℝ (macRateRegions W.transition) ⊆ macRegionCard W.transition 2 := by
  intro R hR
  obtain ⟨k, _, a, r, hr, ha, ha1, har⟩ := exists_convex_combination_le_three hR
  let g : Fin 2 → (ℝ × ℝ) → ℝ := ![Prod.fst, Prod.snd]
  have hg : ∀ j, ContinuousOn (g j) (macRateRegions W.transition) := by
    intro j
    fin_cases j
    · exact continuous_fst.continuousOn
    · exact continuous_snd.continuousOn
  have h := exists_fin_mixture_eq_sum (g := g) (rateUnion_connected W) hg ha ha1 hr
  rw [Fintype.card_fin] at h
  obtain ⟨w, z, hz, hw, hw1, hcoord⟩ := h
  choose p₁ p₂ hp₁ hp₂ hb using hz
  have hx : ∑ i, w i * (z i).1 = R.1 := by
    calc _ = ∑ i, a i * (r i).1 := hcoord 0
         _ = R.1 := by simpa [Prod.fst_sum] using congrArg Prod.fst har
  have hy : ∑ i, w i * (z i).2 = R.2 := by
    calc _ = ∑ i, a i * (r i).2 := hcoord 1
         _ = R.2 := by simpa [Prod.snd_sum] using congrArg Prod.snd har
  refine ⟨w, p₁, p₂, ⟨hw, hw1⟩, hp₁, hp₂, ?_, ?_, ?_⟩
  · rw [← hx]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i).1.le (hw i)
  · rw [← hy]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i).2.1.le (hw i)
  · rw [← hx, ← hy, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hb i).2.2.le (hw i)

/-- Equations (4)–(6) with at most two time-sharing values, including
boundary rates and zero-probability time-sharing states. -/
theorem mem_capacityRegion_iff_two (W : Channel X₁ X₂ Y) (R : ℝ × ℝ) :
    R ∈ capacityRegion W ↔
      (0 ≤ R.1 ∧ 0 ≤ R.2) ∧ R ∈ macRegionCard W.transition 2 := by
  constructor
  · rintro ⟨hn, hR⟩
    rw [macCapacityRegion_eq W.stochastic] at hR
    exact ⟨hn, closure_minimal (convexHull_subset_binary W)
      (isClosed_macRegionCard W.stochastic 2) hR⟩
  · rintro ⟨hn, q, p₁, p₂, h⟩
    refine ⟨hn, ?_⟩
    rw [macCapacityRegion_eq_closure_macRegion W.stochastic]
    exact subset_closure (show R ∈ macRegion W.transition from ⟨2, q, p₁, p₂, h⟩)

/-- Every point of a product-input pentagon has a constant-U representation. -/
theorem productPentagon_subset_capacityRegion (W : Channel X₁ X₂ Y)
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    productPentagon W p₁ p₂ ⊆ capacityRegion W := by
  rintro R ⟨hx, hy, hA, hB, hS⟩
  refine ⟨⟨hx, hy⟩, ?_⟩
  rw [macCapacityRegion_eq_closure_macRegion W.stochastic]
  apply subset_closure
  refine ⟨1, (fun _ => 1), (fun _ => p₁), (fun _ => p₂),
    ⟨fun _ => zero_le_one, by simp⟩, fun _ => h₁, fun _ => h₂, ?_, ?_, ?_⟩
  · simpa using hA
  · simpa using hB
  · simpa using hS

end DMMAC
