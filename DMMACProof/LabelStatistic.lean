import DMMACProof.LabelQuadratic
import DMMACProof.DensityTransfer

/-! Application of the transfer lemma to the statistic T in Part A, Lemma 3. -/
namespace DMMAC
open InfoTheory Finset
open scoped BigOperators
noncomputable section

variable {Ω Γ Y : Type*} [Fintype Ω] [Fintype Γ] [Fintype Y] {n : ℕ}

/-- Apply a bounded-test comparison to T/6. -/
theorem labelStatistic_transfer_mean {μ : Ω → ℝ} (hμ : IsPMF μ) (S : Ω → Prop) [DecidablePred S]
    (L : Ω → Γ) (O : Ω → Fin n → Y) {Q : Fin n → Y → ℝ} (hQ : ∀ t, IsPMF (Q t)) (C : ℝ)
    (ht : ∀ F : Fin n → Γ → Y → ℝ, (∀ t l y, |F t l y| ≤ 1) →
      |eventMean μ S (fun z => ∑ t, F t (L z) (O z t)) -
        InfoTheory.expect μ (fun z => ∑ t, F t (L z) (O z t))| ≤ C) :
    labelEnergy μ L O Q ≤ eventMean μ S (labelStatistic μ L O Q) + 6*C := by
  let T := labelStatistic μ L O Q
  let g := fun t l y => labelTerm μ L O Q t l y / 6
  have hg (t l y) : |g t l y| ≤ 1 := by
    dsimp only [g]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<6), div_le_one (by norm_num)]
    exact labelTerm_abs hμ L O hQ t l y
  have h := ht g hg
  have heq : (fun z => ∑ t, g t (L z) (O z t)) = fun z => (6:ℝ)⁻¹ * T z := by
    funext z
    simp only [g, div_eq_inv_mul, T, labelStatistic, mul_sum]
  rw [heq, ← expect_eventLaw, expect_const_mul, expect_const_mul, expect_eventLaw, ←mul_sub, abs_mul] at h
  rw [abs_of_pos (by norm_num : 0 < (6:ℝ)⁻¹)] at h
  have hm : InfoTheory.expect μ T = labelEnergy μ L O Q := labelStatistic_mean hμ L O Q
  change labelEnergy μ L O Q ≤ eventMean μ S T + 6*C
  linarith only [hm, h, neg_le_abs (eventMean μ S T - InfoTheory.expect μ T)]

/-- The conditional mean of T is bounded by the posterior mean squared shift. -/
theorem eventMean_labelStatistic_le {μ : Ω → ℝ} (hμ : IsPMF μ) (S : Ω → Prop) [DecidablePred S]
    (hp : 0 < eventMass μ S) (L : Ω → Γ) (O : Ω → Fin n → Y) (Q : Fin n → Y → ℝ) :
    eventMean μ S (labelStatistic μ L O Q) ≤ labelEnergy (eventLaw μ S) L O Q := by
  rw [←expect_eventLaw]
  exact labelStatistic_mean_le μ (eventLaw_isPMF hμ S hp) L O Q

variable {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂] [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
variable {M₁ M₂ : ℕ}

/-- Lemma 3, T-transfer and the first inequality of its Pinsker display, for
a label of the first message. The constant does not depend on the label. -/
theorem first_labelEnergy_le (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) (hn : 3 ≤ n)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) (ht : rectProductTestBound W c A B (rectEta n)) (l : A → Γ) :
    let μ := retainedJoint W c A B
    let S := retainedSuccess c A B
    let Q := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
    let L := fun z : RectangleObservation A B Y n => l z.1.1
    labelEnergy μ L Prod.snd Q ≤ labelEnergy (eventLaw μ S) L Prod.snd Q +
      6*((4*(Fintype.card X₂:ℝ)+1)/rectSuccess W c A B*rectDelta n) := by
  intro μ S Q L
  have hm := retainedJoint_isPMF W c hA hB
  have hp' : 0 < eventMass μ S := (retainedJoint_eventMass W c A B).trans_gt hp
  have hQ (t) : IsPMF (Q t) := outputLaw_isPMF W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)
  refine (labelStatistic_transfer_mean hm S L Prod.snd hQ _ ?_).trans
    (add_le_add (eventMean_labelStatistic_le hm S hp' L Prod.snd Q) le_rfl)
  intro F hF
  exact transfer_first W c hn hA hB hp ht (fun t i _x y => F t (l i) y) (fun _t _i _x _y => hF _ _ _)

/-- The same comparison for an arbitrary label of the second message. -/
theorem second_labelEnergy_le (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) (hn : 3 ≤ n)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) (ht : rectProductTestBound W c A B (rectEta n)) (l : B → Γ) :
    let μ := retainedJoint W c A B
    let S := retainedSuccess c A B
    let Q := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
    let L := fun z : RectangleObservation A B Y n => l z.1.2
    labelEnergy μ L Prod.snd Q ≤ labelEnergy (eventLaw μ S) L Prod.snd Q +
      6*((4*(Fintype.card X₁:ℝ)+1)/rectSuccess W c A B*rectDelta n) := by
  intro μ S Q L
  have hm := retainedJoint_isPMF W c hA hB
  have hp' : 0 < eventMass μ S := (retainedJoint_eventMass W c A B).trans_gt hp
  have hQ (t) : IsPMF (Q t) := outputLaw_isPMF W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)
  refine (labelStatistic_transfer_mean hm S L Prod.snd hQ _ ?_).trans
    (add_le_add (eventMean_labelStatistic_le hm S hp' L Prod.snd Q) le_rfl)
  intro F hF
  exact transfer_second W c hn hA hB hp ht (fun t j _x y => F t (l j) y) (fun _t _j _x _y => hF _ _ _)

end
end DMMAC
