import DMMACProof.OptimalFace

/-! Part A, Lemma 2: capacity deficits control the number of positions whose
two input marginals are far from the unique maximizing pair. -/
namespace DMMAC

open InfoTheory Finset
open scoped BigOperators

noncomputable section

/-- Euclidean distance between vectors of input probabilities. -/
def pmfL2Distance {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  Real.sqrt (∑ x, (p x - q x)^2)

theorem pmfL2Distance_eq_dist {X : Type*} [Fintype X] (p q : X → ℝ) :
    pmfL2Distance p q = Dist.dist (WithLp.toLp 2 p : EuclideanSpace ℝ X) (WithLp.toLp 2 q) := by
  simp [pmfL2Distance, EuclideanSpace.dist_eq, Real.dist_eq]

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- A uniform positive deficit outside every fixed Euclidean neighborhood
of the unique maximizing pair; the implication also covers an empty exterior. -/
theorem productDeficit_separated (W : Channel X₁ X₂ Y) (α : Set.Ioc (0:ℝ) 1)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs : IsUniqueProductMaximizer W α s₁ s₂)
    {r : ℝ} (hr : 0 < r) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ), IsPMF p₁ → IsPMF p₂ →
      r ≤ pmfL2Distance p₁ s₁ + pmfL2Distance p₂ s₂ →
        γ ≤ weightedCapacity W α - productObjective W α.1 p₁ p₂ := by
  classical
  let K : Set ((X₁ → ℝ) × (X₂ → ℝ)) := {p | IsPMF p.1 ∧ IsPMF p.2}
  let distance (p : (X₁ → ℝ) × (X₂ → ℝ)) := pmfL2Distance p.1 s₁ + pmfL2Distance p.2 s₂
  let deficit (p : (X₁ → ℝ) × (X₂ → ℝ)) := weightedCapacity W α - productObjective W α.1 p.1 p.2
  let exterior := K ∩ {p | r ≤ distance p}
  have hK : IsCompact K := isCompact_setOf_isPMF.prod isCompact_setOf_isPMF
  have hdist : Continuous distance := by unfold distance pmfL2Distance; fun_prop
  have hcompact : IsCompact exterior := hK.inter_right (isClosed_le continuous_const hdist)
  have hcont : ContinuousOn deficit exterior :=
    (continuousOn_const.sub (continuousOn_productObjective W α.1)).mono Set.inter_subset_left
  by_cases hne : exterior.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hcompact.exists_isMinOn hne hcont
    have h₁ : IsPMF z.1 := hz.1.1
    have h₂ : IsPMF z.2 := hz.1.2
    have hpos : 0 < deficit z := by
      apply sub_pos.mpr
      refine lt_of_le_of_ne (productObjective_le_weightedCapacity W α h₁ h₂) ?_
      intro heq
      obtain ⟨e₁,e₂⟩ := hs.unique h₁ h₂ heq
      have hfar : r ≤ distance z := hz.2
      simp [distance, pmfL2Distance, e₁, e₂] at hfar
      linarith
    refine ⟨deficit z,hpos,fun p₁ p₂ hp₁ hp₂ hd => ?_⟩
    exact isMinOn_iff.mp hmin (p₁,p₂) ⟨⟨hp₁,hp₂⟩,hd⟩
  · exact ⟨1,zero_lt_one,fun p₁ p₂ hp₁ hp₂ hd => (hne ⟨(p₁,p₂),⟨hp₁,hp₂⟩,hd⟩).elim⟩

/-- Positions strictly farther than r from the optimizer, using the
sum of the two Euclidean distances as in Lemma 2. -/
def badPositions {n : ℕ} (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ)
    (p₁ : Fin n → X₁ → ℝ) (p₂ : Fin n → X₂ → ℝ) (r : ℝ) : Finset (Fin n) :=
  univ.filter fun t => r < pmfL2Distance (p₁ t) s₁ + pmfL2Distance (p₂ t) s₂

/-- A single constant works for all blocklengths and all arrays of marginal
distributions. Every bad position costs at least the uniform positive gap. -/
theorem badPosition_count_le_deficit (W : Channel X₁ X₂ Y) (α : Set.Ioc (0:ℝ) 1)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs : IsUniqueProductMaximizer W α s₁ s₂)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (p₁ : Fin n → X₁ → ℝ) (p₂ : Fin n → X₂ → ℝ),
      (∀ t, IsPMF (p₁ t)) → (∀ t, IsPMF (p₂ t)) →
        ((badPositions s₁ s₂ p₁ p₂ r).card : ℝ) ≤
          K * ∑ t, (weightedCapacity W α - productObjective W α.1 (p₁ t) (p₂ t)) := by
  classical
  obtain ⟨γ,hγ,hgap⟩ := productDeficit_separated W α hs hr
  refine ⟨1/γ,by positivity,?_⟩
  intro n p₁ p₂ hp₁ hp₂
  let S := badPositions s₁ s₂ p₁ p₂ r
  let d (t : Fin n) := weightedCapacity W α - productObjective W α.1 (p₁ t) (p₂ t)
  have hsum : (S.card : ℝ) * γ ≤ ∑ t, d t := by
    calc
      _ = ∑ _t ∈ S, γ := by simp [nsmul_eq_mul]
      _ ≤ ∑ t ∈ S, d t := by
        apply sum_le_sum
        intro t ht
        exact hgap _ _ (hp₁ t) (hp₂ t) (mem_filter.mp ht).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun t _ _ =>
        sub_nonneg.mpr (productObjective_le_weightedCapacity W α (hp₁ t) (hp₂ t))
  change (S.card : ℝ) ≤ 1/γ * ∑ t, d t
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using (le_div_iff₀ hγ).2 hsum

end
end DMMAC
