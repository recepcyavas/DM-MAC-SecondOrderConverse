import DMMACProof.InputShift
import DMMACProof.LabelEnergy

/-! Conversion of output shift energy to input shift energy in Lemma 3. -/
namespace DMMAC
open Finset InfoTheory
open scoped BigOperators
noncomputable section

private theorem energy_split {Ω Γ X Y : Type*} [Fintype Ω] [Fintype Γ] [Fintype X] [Fintype Y]
    {n : ℕ} (μ : Ω → ℝ) (hμ : IsPMF μ) (L : Ω → Γ) (input : Ω → Fin n → X)
    (output : Ω → Fin n → Y) (P : Fin n → X → ℝ) (hP : ∀ t, IsPMF (P t)) (Q : Fin n → Y → ℝ)
    (S : Finset (Fin n)) {C : ℝ} (hC : 0 ≤ C)
    (hgood : ∀ t ∉ S, ∀ l, 0 < InfoTheory.dist μ L l →
      shiftSq (fun a => condDist μ (fun z => input z t) L l a - P t a) ≤
      C * shiftSq (fun y => condDist μ (fun z => output z t) L l y - Q t y)) :
    labelEnergy μ L input P ≤ C * labelEnergy μ L output Q + 2 * S.card := by
  classical
  let w := InfoTheory.dist μ L
  let x (t : Fin n) (l : Γ) := shiftSq (fun a => condDist μ (fun z => input z t) L l a - P t a)
  let y (t : Fin n) (l : Γ) := shiftSq (fun b => condDist μ (fun z => output z t) L l b - Q t b)
  have hw : IsPMF w := hμ.dist L
  have hy (t : Fin n) (l : Γ) : 0 ≤ y t l := sum_nonneg fun _ _ => sq_nonneg _
  have each (t : Fin n) (l : Γ) :
      w l * x t l ≤ w l * (C * y t l + (if t ∈ S then 2 else 0)) := by
    by_cases hs : 0 < w l
    · apply mul_le_mul_of_nonneg_left _ hs.le
      by_cases ht : t ∈ S
      · rw [ite_eq_left ht]
        exact (pmfShiftSq_le_two (condDist_isPMF hμ _ L hs.ne') (hP t)).trans
          (by linarith [mul_nonneg hC (hy t l)])
      · simpa [ht] using hgood t ht l hs
    · have hz : w l = 0 := le_antisymm (le_of_not_gt hs) (hw.nonneg _)
      simp [hz]
  change (∑ t, ∑ l, w l * x t l) ≤ C * (∑ t, ∑ l, w l * y t l) + 2*S.card
  calc
    _ ≤ ∑ t, ∑ l, w l * (C * y t l + (if t ∈ S then 2 else 0)) :=
      sum_le_sum fun t _ => sum_le_sum fun l _ => each t l
    _ = ∑ t, (C * (∑ l, w l * y t l) + (if t ∈ S then 2 else 0)) := by
      apply sum_congr rfl
      intro t _
      simp only [mul_add,sum_add_distrib,← sum_mul,hw.sum_eq_one,one_mul]
      rw [mul_sum]
      congr 1
      exact sum_congr rfl fun l _ => by ring
    _ = _ := by simp [sum_add_distrib,← mul_sum,mul_comm]

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

theorem first_input_energy_le (W : Channel X₁ X₂ Y) {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ}
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (hrank : outputRankCondition W s₁ s₂) :
    ∃ r > 0, ∃ C > 0, ∀ {n M₁ M₂ : ℕ} (c : Code X₁ X₂ Y n M₁ M₂)
      (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (_ : A.Nonempty) (_ : B.Nonempty)
      (Γ : Type*) [Fintype Γ] (ℓ : A → Γ),
      let μ := retainedJoint W c A B
      let L := fun z : RectangleObservation A B Y n => ℓ z.1.1
      let Q := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
      labelEnergy μ L (fun z => c.enc₁ z.1.1.val) (rectInput₁ c A) ≤
        C * labelEnergy μ L Prod.snd Q + 2 * (badPositions s₁ s₂ (rectInput₁ c A) (rectInput₂ c B) r).card := by
  obtain ⟨r,hr,C,hC,hbound⟩ := first_row_left_inverse W hs₁ hs₂ hrank
  refine ⟨r,hr,C,hC,?_⟩
  intro n M₁ M₂ c A B hA hB Γ inst ℓ μ L Q
  apply energy_split μ (retainedJoint_isPMF W c hA hB) L _ Prod.snd _ (rectInput₁_isPMF c A hA) Q _ hC.le
  intro t ht l _
  have hdist : pmfL2Distance (rectInput₂ c B t) s₂ ≤ r := by
    simp only [badPositions, mem_filter, mem_univ, true_and, not_lt] at ht
    have nn : 0 ≤ pmfL2Distance (rectInput₁ c A t) s₁ := Real.sqrt_nonneg _
    linarith
  let u := fun a => condDist μ (fun z : RectangleObservation A B Y n => c.enc₁ z.1.1.val t) L l a -
    rectInput₁ c A t a
  have heq : (fun y => condDist μ (fun z : RectangleObservation A B Y n => z.2 t) L l y - Q t y) =
      rowShift (fun a b => W.transition (a,b)) (rectInput₂ c B t) u :=
    funext (first_output_shift W c A B hB ℓ l t)
  rw [heq]
  exact hbound _ _ hdist

theorem second_input_energy_le (W : Channel X₁ X₂ Y) {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ}
    (hs₁ : IsPMF s₁) (_hs₂ : IsPMF s₂) (hrank : outputRankCondition W s₁ s₂) :
    ∃ r > 0, ∃ C > 0, ∀ {n M₁ M₂ : ℕ} (c : Code X₁ X₂ Y n M₁ M₂)
      (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (_ : A.Nonempty) (_ : B.Nonempty)
      (Γ : Type*) [Fintype Γ] (ℓ : B → Γ),
      let μ := retainedJoint W c A B
      let L := fun z : RectangleObservation A B Y n => ℓ z.1.2
      let Q := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
      labelEnergy μ L (fun z => c.enc₂ z.1.2.val) (rectInput₂ c B) ≤
        C * labelEnergy μ L Prod.snd Q + 2 * (badPositions s₁ s₂ (rectInput₁ c A) (rectInput₂ c B) r).card := by
  obtain ⟨r,hr,C,hC,hbound⟩ := second_row_left_inverse W hs₁ hrank
  refine ⟨r,hr,C,hC,?_⟩
  intro n M₁ M₂ c A B hA hB Γ inst ℓ μ L Q
  apply energy_split μ (retainedJoint_isPMF W c hA hB) L _ Prod.snd _ (rectInput₂_isPMF c B hB) Q _ hC.le
  intro t ht l _
  have hdist : pmfL2Distance (rectInput₁ c A t) s₁ ≤ r := by
    simp only [badPositions,mem_filter,mem_univ,true_and,not_lt] at ht
    have nn : 0 ≤ pmfL2Distance (rectInput₂ c B t) s₂ := Real.sqrt_nonneg _
    linarith
  let u := fun b => condDist μ (fun z : RectangleObservation A B Y n => c.enc₂ z.1.2.val t) L l b -
    rectInput₂ c B t b
  have heq : (fun y => condDist μ (fun z : RectangleObservation A B Y n => z.2 t) L l y - Q t y) =
      rowShift (fun b a => W.transition (a,b)) (rectInput₁ c A t) u :=
    funext (second_output_shift W c A B hA ℓ l t)
  rw [heq]
  exact hbound _ _ hdist

end
end DMMAC
