import DMMACProof.TimeSharing
import DMMACProof.ProductMaximum

/-! Equations (7)–(9) of v6.8. -/

namespace DMMAC

open InfoTheory Finset
open scoped BigOperators

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- Equation (7). The objective is maximized over the operational capacity region. -/
noncomputable def weightedCapacity (W : Channel X₁ X₂ Y) (α : Set.Ioc (0 : ℝ) 1) : ℝ :=
  sSup (weightedRate α.1 '' capacityRegion W)

/-- Equation (8), with the conditional mutual informations expanded over U. -/
theorem timeSharing_weighted_bound (W : Channel X₁ X₂ Y) (α : Set.Ioc (0 : ℝ) 1)
    {k : ℕ} (q : Fin k → ℝ) (p₁ : Fin k → X₁ → ℝ) (p₂ : Fin k → X₂ → ℝ) (R : ℝ × ℝ)
    (h₁ : R.1 ≤ ∑ i, q i * macInfo₁ (p₁ i) (p₂ i) W.transition)
    (hSum : R.1 + R.2 ≤ ∑ i, q i * macInfo₁₂ (p₁ i) (p₂ i) W.transition) :
    weightedRate α.1 R ≤ ∑ i, q i * productObjective W α.1 (p₁ i) (p₂ i) := by
  refine (weightedRate_le_of_le α.2.1.le α.2.2 h₁ hSum).trans_eq ?_
  simp only [productObjective, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem corner_isGreatest_of_maximizing (W : Channel X₁ X₂ Y)
    (α : Set.Ioc (0 : ℝ) 1) {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ}
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hm : ∀ p₁ p₂, IsPMF p₁ → IsPMF p₂ →
      productObjective W α.1 p₁ p₂ ≤ productObjective W α.1 s₁ s₂) :
    IsGreatest (weightedRate α.1 '' capacityRegion W) (productObjective W α.1 s₁ s₂) := by
  refine ⟨⟨productCorner W s₁ s₂,
    productPentagon_subset_capacityRegion W hs₁ hs₂ (productCorner_mem W hs₁ hs₂),
    weightedRate_productCorner W α.1 s₁ s₂⟩, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  obtain ⟨_, q, p₁, p₂, hq, hp₁, hp₂, h₁, _, hSum⟩ := (mem_capacityRegion_iff_two W R).1 hR
  calc
    _ ≤ ∑ i, q i * productObjective W α.1 (p₁ i) (p₂ i) :=
      timeSharing_weighted_bound W α q p₁ p₂ R h₁ hSum
    _ ≤ ∑ i, q i * productObjective W α.1 s₁ s₂ :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm _ _ (hp₁ i) (hp₂ i)) (hq.nonneg i)
    _ = _ := by rw [← sum_mul, hq.sum_eq_one, one_mul]

/-- Both maxima in (7) and (9) exist without any uniqueness or positivity assumption on W. -/
theorem weightedCapacity_isGreatest (W : Channel X₁ X₂ Y) (α : Set.Ioc (0 : ℝ) 1) :
    IsGreatest (weightedRate α.1 '' capacityRegion W) (weightedCapacity W α) := by
  obtain ⟨p₁, p₂, h₁, h₂, hm⟩ := exists_maximizing_product W α.1
  have h := corner_isGreatest_of_maximizing W α h₁ h₂ hm
  rwa [weightedCapacity, h.csSup_eq]

theorem productObjective_le_weightedCapacity (W : Channel X₁ X₂ Y) (α : Set.Ioc (0 : ℝ) 1)
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    productObjective W α.1 p₁ p₂ ≤ weightedCapacity W α :=
  (weightedCapacity_isGreatest W α).2 ⟨productCorner W p₁ p₂,
    productPentagon_subset_capacityRegion W h₁ h₂ (productCorner_mem W h₁ h₂),
    weightedRate_productCorner W α.1 p₁ p₂⟩

/-- Equation (9) as an attained maximum over the two probability simplices. -/
theorem weightedCapacity_isGreatest_product (W : Channel X₁ X₂ Y) (α : Set.Ioc (0 : ℝ) 1) :
    IsGreatest {v : ℝ | ∃ p₁ p₂, IsPMF p₁ ∧ IsPMF p₂ ∧
      productObjective W α.1 p₁ p₂ = v} (weightedCapacity W α) := by
  obtain ⟨p₁, p₂, h₁, h₂, hm⟩ := exists_maximizing_product W α.1
  have hv := (corner_isGreatest_of_maximizing W α h₁ h₂ hm).csSup_eq
  refine ⟨⟨p₁, p₂, h₁, h₂, hv.symm⟩, ?_⟩
  rintro _ ⟨s₁, s₂, hs₁, hs₂, rfl⟩
  exact productObjective_le_weightedCapacity W α hs₁ hs₂

end DMMAC
