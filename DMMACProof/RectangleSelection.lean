import DMMACProof.RectangleLaw

/-! Proposition 3 of v6.8: the combinatorial selection is Tan's Proposition
10(i); the comparison for bounded products and its MAC specialization are proved here. -/
namespace DMMAC

open InfoTheory Finset
open scoped BigOperators

noncomputable section

/-- Tan (78): every subrectangle has small centered mass when normalized by
the cardinality of the entire retained rectangle. -/
def rectDiscrepancyLE {I J : Type*} (s : I → J → ℝ) (A : Finset I) (B : Finset J) (η : ℝ) : Prop :=
  ∀ A' ⊆ A, ∀ B' ⊆ B,
    |(∑ i ∈ A', ∑ j ∈ B', (s i j - rectMean A B s)) / ((A.card : ℝ) * B.card)| ≤ η

/-- Tan, Proposition 10(i), (80), on an arbitrary finite table in [0,1].
No code, probability channel, or product-test estimate occurs in this input. -/
def TanDiscrepancySelection : Prop :=
  ∀ (M₁ M₂ : ℕ), 0 < M₁ → 0 < M₂ →
    ∀ s : Fin M₁ → Fin M₂ → ℝ, (∀ i j, 0 ≤ s i j ∧ s i j ≤ 1) →
    ∀ η : ℝ, 0 < η → η < 1 → ∃ (A : Finset (Fin M₁)) (B : Finset (Fin M₂)),
      A.Nonempty ∧ B.Nonempty ∧ rectMean univ univ s ≤ rectMean A B s ∧
      rectDiscrepancyLE s A B η ∧
      Real.log ((M₁ : ℝ) / A.card) ≤ rectLoss η ∧ Real.log ((M₂ : ℝ) / B.card) ≤ rectLoss η

/-- The positive and negative parts of a finite vector are two subset sums. -/
private theorem abs_test_sum_le {I : Type*} (A : Finset I) (v f : I → ℝ) {K : ℝ}
    (hsub : ∀ S ⊆ A, |∑ i ∈ S, v i| ≤ K) (hf : ∀ i ∈ A, |f i| ≤ 1) :
    |∑ i ∈ A, f i * v i| ≤ 2*K := by
  classical
  have hsplit :
      ∑ i ∈ A, |v i| =
        (∑ i ∈ A.filter (fun i => 0 ≤ v i), v i) -
          ∑ i ∈ A.filter (fun i => ¬ 0 ≤ v i), v i := by
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ v i
    · simp [hi, abs_of_nonneg hi]
    · simp [hi, abs_of_neg (lt_of_not_ge hi)]
  calc
    _ ≤ ∑ i ∈ A, |f i * v i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ A, |v i| := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hf i hi) (abs_nonneg (v i))
    _ ≤ 2*K := by
      rw [hsplit]
      have hpos := (abs_le.mp (hsub _ (filter_subset (fun i => 0 ≤ v i) A))).2
      have hneg := (abs_le.mp (hsub _ (filter_subset (fun i => ¬ 0 ≤ v i) A))).1
      linarith

/-- Testing the centered table once in each message index incurs a factor of four. -/
private theorem rect_product_cut {I J : Type*} (A : Finset I) (B : Finset J)
    (d : I → J → ℝ) (f : I → ℝ) (g : J → ℝ) {η : ℝ}
    (hcut : ∀ S ⊆ A, ∀ T ⊆ B, |∑ i ∈ S, ∑ j ∈ T, d i j| ≤ η)
    (hf : ∀ i ∈ A, |f i| ≤ 1) (hg : ∀ j ∈ B, |g j| ≤ 1) :
    |∑ i ∈ A, f i * ∑ j ∈ B, g j * d i j| ≤ 4*η := by
  have hcol (S : Finset I) (hS : S ⊆ A) :
      |∑ i ∈ S, ∑ j ∈ B, g j * d i j| ≤ 2*η := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    apply abs_test_sum_le _ _ _ _ hg
    intro T hT
    rw [sum_comm]
    exact hcut S hS T hT
  linarith only [abs_test_sum_le A (fun i => ∑ j ∈ B, g j*d i j) f hcol hf]

/-- Real-valued part of Tan's Proposition 10(ii), proved from the discrepancy
of the selected rectangle. Positive mean success is needed for conditioning. -/
theorem rect_product_given_success {I J : Type*} (s : I → J → ℝ) (A : Finset I)
    (B : Finset J) {η : ℝ} (hdisc : rectDiscrepancyLE s A B η) (hp : 0 < rectMean A B s)
    (f : I → ℝ) (g : J → ℝ) (hf : ∀ i ∈ A, |f i| ≤ 1) (hg : ∀ j ∈ B, |g j| ≤ 1) :
    |rectMean A B (fun i j => (f i * g j) * s i j) / rectMean A B s -
      rectMean A B (fun i j => f i * g j)| ≤ 4*η / rectMean A B s := by
  let p := rectMean A B s
  let d (i : I) (j : J) := (s i j - p) / ((A.card : ℝ)*B.card)
  have hcut (S : Finset I) (hS : S ⊆ A) (T : Finset J) (hT : T ⊆ B) :
      |∑ i ∈ S, ∑ j ∈ T, d i j| ≤ η := by
    simpa only [d, p, ← sum_div] using hdisc S hS T hT
  have heq : rectMean A B (fun i j => f i*g j*s i j) - rectMean A B (fun i j => f i*g j)*p =
      ∑ i ∈ A, f i * ∑ j ∈ B, g j * d i j := by
    simp only [rectMean, d, sum_div, sum_mul, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  change |rectMean A B (fun i j => f i * g j * s i j) / p - rectMean A B (fun i j => f i*g j)| ≤ _
  have hpn : p ≠ 0 := hp.ne'
  have hdvd (x y : ℝ) : x / p - y = (x - y*p) / p := by
    rw [sub_div, mul_div_cancel_right₀ _ hpn]
  rw [hdvd]
  rw [abs_div, abs_of_pos hp, heq]
  exact div_le_div_of_nonneg_right (rect_product_cut A B d f g hcut hf hg) hp.le

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

/-- The retained message sets and all three bounds in Proposition 3. -/
structure SelectedRectangle (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (ε η : ℝ) where
  first : Finset (Fin M₁)
  second : Finset (Fin M₂)
  first_nonempty : first.Nonempty
  second_nonempty : second.Nonempty
  success_ge : 1 - ε ≤ rectSuccess W c first second
  first_loss : Real.log M₁ - Real.log first.card ≤ rectLoss η
  second_loss : Real.log M₂ - Real.log second.card ≤ rectLoss η
  product_bound : rectProductTestBound W c first second η

/-- Tan's finite success-table selection yields the paper's rectangular subcode. -/
theorem rectangular_subcode_of_tan (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {ε η : ℝ} (hc : IsCode W ε c) (hη₀ : 0 < η) (hη₁ : η < 1)
    (source : TanDiscrepancySelection) : Nonempty (SelectedRectangle W c ε η) := by
  have htable (i : Fin M₁) (j : Fin M₂) :
      0 ≤ pairSuccess W c i j ∧ pairSuccess W c i j ≤ 1 := by
    rw [pairSuccess_eq_one_sub_error]
    constructor
    · exact sub_nonneg.mpr (c.condErrProb_le_one W.stochastic i j)
    · linarith [c.condErrProb_nonneg W.stochastic i j]
  obtain ⟨A,B,hA,hB,hbetter,hdisc,hsizeA,hsizeB⟩ :=
    source M₁ M₂ hc.first_size_pos hc.second_size_pos (pairSuccess W c) htable η hη₀ hη₁
  have hsuccess : 1-ε ≤ rectSuccess W c A B := by
    calc
      1-ε ≤ 1-c.avgErrProb W.transition := by linarith [hc.error_le]
      _ = rectSuccess W c univ univ := (rectSuccess_univ W c hc.first_size_pos hc.second_size_pos).symm
      _ ≤ _ := hbetter
  have hprob : 0 < rectMean A B (pairSuccess W c) := lt_of_lt_of_le (sub_pos.mpr hc.error_lt_one) hsuccess
  rw [Real.log_div (by exact_mod_cast hc.first_size_pos.ne') (by exact_mod_cast hA.card_pos.ne')] at hsizeA
  rw [Real.log_div (by exact_mod_cast hc.second_size_pos.ne') (by exact_mod_cast hB.card_pos.ne')] at hsizeB
  exact ⟨⟨A,B,hA,hB,hsuccess,hsizeA,hsizeB,
    rect_product_given_success _ A B hdisc hprob⟩⟩

end
end DMMAC
