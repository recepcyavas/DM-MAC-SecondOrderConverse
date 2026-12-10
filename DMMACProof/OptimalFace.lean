import DMMACProof.WeightedCapacity

/-! Equality in the weighted bound and the maximizing rates in Section II-B. -/

namespace DMMAC

open InfoTheory
open scoped BigOperators

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The manuscript's standing uniqueness assumption for the specified weight. -/
structure IsUniqueProductMaximizer (W : Channel X₁ X₂ Y) (α : Set.Ioc (0 : ℝ) 1)
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : Prop where
  first_pmf : IsPMF p₁
  second_pmf : IsPMF p₂
  attains : productObjective W α.1 p₁ p₂ = weightedCapacity W α
  unique {q₁ : X₁ → ℝ} {q₂ : X₂ → ℝ} : IsPMF q₁ → IsPMF q₂ →
    productObjective W α.1 q₁ q₂ = weightedCapacity W α → q₁ = p₁ ∧ q₂ = p₂

/-- If the right side of (8) attains capacity, the marginals at every
positive-probability value of the time-sharing variable equal the optimizer. -/
theorem timeSharing_eq_optimizer_of_mean_eq (W : Channel X₁ X₂ Y)
    (α : Set.Ioc (0 : ℝ) 1) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hstar : IsUniqueProductMaximizer W α p₁ p₂)
    {ι : Type*} [Fintype ι] {q : ι → ℝ} {a : ι → X₁ → ℝ} {b : ι → X₂ → ℝ}
    (hq : IsPMF q) (ha : ∀ i, IsPMF (a i)) (hb : ∀ i, IsPMF (b i))
    (hmean : ∑ i, q i * productObjective W α.1 (a i) (b i) = weightedCapacity W α)
    {i : ι} (hi : 0 < q i) : a i = p₁ ∧ b i = p₂ :=
  hstar.unique (ha i) (hb i)
    (eq_of_weighted_average_eq hq
      (fun j => productObjective_le_weightedCapacity W α (ha j) (hb j)) hmean hi)

private theorem average_of_equal_on_support {ι : Type*} [Fintype ι]
    {q : ι → ℝ} (hq : IsPMF q) {f : ι → ℝ} {c : ℝ}
    (h : ∀ i, 0 < q i → f i = c) : ∑ i, q i * f i = c := by
  calc
    ∑ i, q i * f i = ∑ i, q i * c := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hz : q i = 0
      · simp [hz]
      · rw [h i (lt_of_le_of_ne (hq.nonneg i) (Ne.symm hz))]
    _ = c := by rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]

/-- A rate pair attaining the weighted capacity lies in the pentagon of the unique
maximizing product law, including when the supporting line contains a full face. -/
theorem mem_productPentagon_of_optimalRate (W : Channel X₁ X₂ Y)
    (α : Set.Ioc (0 : ℝ) 1) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hstar : IsUniqueProductMaximizer W α p₁ p₂) {R : ℝ × ℝ}
    (hR : R ∈ capacityRegion W) (hopt : weightedRate α.1 R = weightedCapacity W α) :
    R ∈ productPentagon W p₁ p₂ := by
  obtain ⟨hRpos, q, a, b, hq, ha, hb, h₁, h₂, hsum⟩ :=
    (mem_capacityRegion_iff_two W R).mp hR
  have hupper : ∑ i, q i * productObjective W α.1 (a i) (b i) ≤ weightedCapacity W α := by
    calc
      _ ≤ ∑ i, q i * weightedCapacity W α :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (productObjective_le_weightedCapacity W α (ha i) (hb i)) (hq.nonneg i)
      _ = _ := by rw [← Finset.sum_mul, hq.sum_eq_one, one_mul]
  have hmean := le_antisymm hupper (hopt ▸ timeSharing_weighted_bound W α q a b R h₁ hsum)
  have hs (i) (hi : 0 < q i) : a i = p₁ ∧ b i = p₂ :=
    timeSharing_eq_optimizer_of_mean_eq W α hstar hq ha hb hmean hi
  have hcal (f : (X₁ → ℝ) → (X₂ → ℝ) → ℝ) :
      ∑ i, q i * f (a i) (b i) = f p₁ p₂ :=
    average_of_equal_on_support hq fun i hi => by rw [(hs i hi).1, (hs i hi).2]
  exact ⟨hRpos.1, hRpos.2, h₁.trans_eq (hcal fun p r => macInfo₁ p r W.transition),
    h₂.trans_eq (hcal fun p r => macInfo₂ p r W.transition),
    hsum.trans_eq (hcal fun p r => macInfo₁₂ p r W.transition)⟩

/-- For a strictly subunit positive weight the unique maximizing rate is the corner. -/
theorem optimalRate_iff_corner (W : Channel X₁ X₂ Y) (α : Set.Ioc (0 : ℝ) 1)
    (hα : α.1 < 1) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hstar : IsUniqueProductMaximizer W α p₁ p₂) (R : ℝ × ℝ) :
    (R ∈ capacityRegion W ∧ weightedRate α.1 R = weightedCapacity W α) ↔
      R = productCorner W p₁ p₂ := by
  constructor
  · rintro ⟨hR, hopt⟩
    exact (weightedRate_eq_productObjective_iff W α.2.1 hα
      (mem_productPentagon_of_optimalRate W α hstar hR hopt)).mp (hopt.trans hstar.attains.symm)
  · rintro rfl
    exact ⟨productPentagon_subset_capacityRegion W hstar.first_pmf hstar.second_pmf
      (productCorner_mem W hstar.first_pmf hstar.second_pmf),
      (weightedRate_productCorner W α.1 p₁ p₂).trans hstar.attains⟩

/-- At unit weight the maximizing rates are precisely the sum-rate face of the
pentagon of the unique optimal product law. -/
theorem optimalRate_iff_sumFace (W : Channel X₁ X₂ Y) (α : Set.Ioc (0 : ℝ) 1)
    (hα : α.1 = 1) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hstar : IsUniqueProductMaximizer W α p₁ p₂) (R : ℝ × ℝ) :
    (R ∈ capacityRegion W ∧ weightedRate α.1 R = weightedCapacity W α) ↔
      R ∈ productPentagon W p₁ p₂ ∧ R.1 + R.2 = macInfo₁₂ p₁ p₂ W.transition := by
  have hi : weightedRate α.1 R = productObjective W α.1 p₁ p₂ ↔
      R.1 + R.2 = macInfo₁₂ p₁ p₂ W.transition := by
    rw [hα]
    exact weightedRate_one_eq_productObjective_iff W p₁ p₂ R
  constructor
  · rintro ⟨hR, hopt⟩
    exact ⟨mem_productPentagon_of_optimalRate W α hstar hR hopt,
      hi.mp (hopt.trans hstar.attains.symm)⟩
  · rintro ⟨hR, hsum⟩
    exact ⟨productPentagon_subset_capacityRegion W hstar.first_pmf hstar.second_pmf hR,
      (hi.mpr hsum).trans hstar.attains⟩

end DMMAC
