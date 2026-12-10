import DMMACProof.RetainedObservation

/-! The two-constraint test for the retained code, Section III-C. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]

/-- The value of an event mass does not depend on how its predicate is decided. -/
theorem eventMass_predicate_congr {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    {E F : Ω → Prop} (dE : DecidablePred E) (dF : DecidablePred F)
    (h : ∀ z, E z ↔ F z) :
    @eventMass Ω _ p E dE = @eventMass Ω _ p F dF := by
  unfold eventMass
  congr 1
  funext x
  by_cases hx : E x
  · simp [hx, (h x).mp hx]
  · have hy : ¬ F x := fun hF => hx ((h x).mpr hF)
    simp [hx, hy]

private theorem disjoint_rows_mass_le_one {K : Type*} [Fintype K]
    {q : T → ℝ} (hq : IsPMF q) (decodes : K → T → Prop)
    (hdis : ∀ i j y, decodes i y → decodes j y → i = j) :
    (∑ i, ∑ y, if decodes i y then q y else 0) ≤ 1 := by
  rw [sum_comm, ← hq.sum_eq_one]
  apply sum_le_sum
  intro y _
  by_cases h : ∃ i, decodes i y
  · obtain ⟨i, hi⟩ := h
    have hs : (∑ j, if decodes j y then q y else 0) = q y := by
      rw [sum_eq_single i]
      · exact ite_eq_left hi
      · intro j _ hji
        exact ite_eq_right fun hj => hji (hdis j i y hj hi)
      · simp
    exact hs.le
  · have hn (i : K) : ¬ decodes i y := fun hi => h ⟨i, hi⟩
    simp [hn, hq.nonneg y]

private theorem small_likelihood_sum_le {K : Type*} [Fintype K]
    (p : K → T → ℝ) {q : T → ℝ} (hq : IsPMF q)
    (decodes : K → T → Prop) (hdis : ∀ i j y, decodes i y → decodes j y → i = j)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑ i, ∑ y, if decodes i y ∧ p i y ≤ τ*q y then p i y else 0) ≤ τ := by
  calc
    _ ≤ ∑ i, ∑ y, if decodes i y then τ*q y else 0 := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro y _
      by_cases hd : decodes i y
      · simp only [hd, true_and, ↓reduceIte]
        split_ifs with hl
        · exact hl
        · exact mul_nonneg hτ (hq.nonneg y)
      · simp [hd]
    _ = τ * (∑ i, ∑ y, if decodes i y then q y else 0) := by
      simp only [mul_sum, mul_ite, mul_zero]
    _ ≤ τ := (mul_le_mul_of_nonneg_left (disjoint_rows_mass_le_one hq decodes hdis) hτ).trans_eq
      (mul_one τ)

private theorem uniform_event_mass (W : I × J → T → ℝ)
    (E : ((I × J) × T) → Prop) [DecidablePred E] :
    eventMass (jointOf (prodDist (uniformPMF I) (uniformPMF J)) W) E =
      (∑ j, ∑ i, ∑ y, if E ((i,j), y) then W (i,j) y else 0) /
        ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) := by
  unfold eventMass expect jointOf prodDist uniformPMF
  simp only [Fintype.sum_prod_type]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro j _
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro y _
  by_cases h : E ((i,j), y)
  · simp [h, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  · simp [h]

/-- The likelihood-threshold form of Lemma 13. It allows zero mass in either reference
law and therefore does not require a convention for logarithms at those outputs. -/
theorem two_constraint_test_likelihood [Nonempty I] [Nonempty J]
    (W : I × J → T → ℝ) (hW : IsChannel W)
    (q₁ : J → T → ℝ) (hq₁ : IsChannel q₁) (qSum : T → ℝ) (hqSum : IsPMF qSum)
    (decodes : I × J → T → Prop)
    (hdis : ∀ i j y, decodes i y → decodes j y → i = j)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    let μ := jointOf (prodDist (uniformPMF I) (uniformPMF J)) W
    eventMass μ (fun z => decodes z.1 z.2) ≤
      eventMass μ (fun z =>
        (Fintype.card I : ℝ)*τ*q₁ z.1.2 z.2 < W z.1 z.2 ∧
        ((Fintype.card I : ℝ)*(Fintype.card J : ℝ))*τ*qSum z.2 < W z.1 z.2) + 2*τ := by
  intro μ
  let N₁ : ℝ := Fintype.card I
  let N₂ : ℝ := Fintype.card J
  have hN₁ : 0 < N₁ := by dsimp [N₁]; exact_mod_cast Fintype.card_pos (α := I)
  have hN₂ : 0 < N₂ := by dsimp [N₂]; exact_mod_cast Fintype.card_pos (α := J)
  let E (z : (I × J) × T) := decodes z.1 z.2
  let L₁ (z : (I × J) × T) := N₁*τ*q₁ z.1.2 z.2 < W z.1 z.2
  let LSum (z : (I × J) × T) := (N₁*N₂)*τ*qSum z.2 < W z.1 z.2
  have h₁ : eventMass μ (fun z => E z ∧ ¬ L₁ z) ≤ τ := by
    rw [show μ = jointOf (prodDist (uniformPMF I) (uniformPMF J)) W from rfl, uniform_event_mass W]
    apply (div_le_iff₀ (mul_pos hN₁ hN₂)).2
    calc _ ≤ ∑ _j : J, N₁*τ := by
            apply sum_le_sum
            intro j _
            simp only [E,L₁, not_lt]
            exact small_likelihood_sum_le (fun i => W (i,j)) (hq₁ j) (fun i => decodes (i,j))
              (fun i i' y hi hi' => congrArg Prod.fst (hdis (i,j) (i',j) y hi hi'))
              (mul_nonneg hN₁.le hτ)
         _ = _ := by simp [N₂, mul_assoc, mul_comm, mul_left_comm]
  have hSum : eventMass μ (fun z => E z ∧ ¬ LSum z) ≤ τ := by
    rw [show μ = jointOf (prodDist (uniformPMF I) (uniformPMF J)) W from rfl, uniform_event_mass W]
    apply (div_le_iff₀ (mul_pos hN₁ hN₂)).2
    simp only [E,LSum,not_lt]
    rw [sum_comm, ← Fintype.sum_prod_type (f := fun ij : I × J =>
      ∑ y, if decodes ij y ∧ W ij y ≤ (N₁*N₂)*τ*qSum y then W ij y else 0)]
    exact (small_likelihood_sum_le W hqSum decodes hdis
      (mul_nonneg (mul_nonneg hN₁.le hN₂.le) hτ)).trans_eq (mul_comm _ _)
  have hμ : IsPMF μ :=
    jointOf_isPMF (uniformPMF_isPMF.prodDist uniformPMF_isPMF) hW
  change eventMass μ E ≤ eventMass μ (fun z => L₁ z ∧ LSum z) + 2*τ
  calc
    _ ≤ eventMass μ (fun z => L₁ z ∧ LSum z) +
        (eventMass μ (fun z => E z ∧ ¬ L₁ z) + eventMass μ (fun z => E z ∧ ¬ LSum z)) := by
      unfold eventMass
      rw [← expect_add, ← expect_add]
      apply expect_mono hμ.nonneg
      intro z
      by_cases hb : E z <;> by_cases hL : L₁ z <;> by_cases hR : LSum z <;>
        simp [hb, hL, hR] <;> norm_num
    _ ≤ _ := by linarith only [h₁, hSum]

/-- Equivalence of the real logarithmic and likelihood tests on positive masses. -/
theorem log_likelihood_gt_iff {w q M κ : ℝ} (hw : 0 < w) (hq : 0 < q) (hM : 0 < M) :
    Real.log M - κ < Real.log (w/q) ↔ M*Real.exp (-κ)*q < w := by
  have he : Real.exp (Real.log M - κ) = M*Real.exp (-κ) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hM]
  rw [← Real.exp_lt_exp, he, Real.exp_log (div_pos hw hq), lt_div_iff₀ hq]

/-- Lemma 13 with ordinary real logarithms, for positive channel and reference masses.
The likelihood-threshold form above applies to arbitrary reference laws. -/
theorem two_constraint_test_log [Nonempty I] [Nonempty J]
    (W : I × J → T → ℝ) (hW : IsChannel W) (hWpos : ∀ i y, 0 < W i y)
    (q₁ : J → T → ℝ) (hq₁ : IsChannel q₁) (hq₁pos : ∀ j y, 0 < q₁ j y)
    (qSum : T → ℝ) (hqSum : IsPMF qSum) (hqSumpos : ∀ y, 0 < qSum y)
    (decodes : I × J → T → Prop)
    (hdis : ∀ i j y, decodes i y → decodes j y → i = j)
    (κ : ℝ) :
    let μ := jointOf (prodDist (uniformPMF I) (uniformPMF J)) W
    eventMass μ (fun z => decodes z.1 z.2) ≤
      eventMass μ (fun z =>
        Real.log (Fintype.card I) - κ < Real.log (W z.1 z.2 / q₁ z.1.2 z.2) ∧
        Real.log ((Fintype.card I : ℝ)*(Fintype.card J : ℝ)) - κ <
          Real.log (W z.1 z.2 / qSum z.2)) + 2*Real.exp (-κ) := by
  have hI : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hJ : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  simpa only [log_likelihood_gt_iff (hWpos _ _) (hq₁pos _ _) hI,
    log_likelihood_gt_iff (hWpos _ _) (hqSumpos _) (mul_pos hI hJ)] using
    (two_constraint_test_likelihood W hW q₁ hq₁ qSum hqSum decodes hdis
      (Real.exp (-κ)) (Real.exp_pos _).le)

end
end DMMAC
