import DMMACProof.LabelStatistic
import DMMACProof.OutputTensorization
import DMMACProof.RetainedLabelDivergence

/-! The output-shift bound used in Lemma 3 for each retained user label. -/
namespace DMMAC
open InfoTheory
open scoped BigOperators
noncomputable section
variable {X₁ X₂ Y Γ : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y] [Fintype Γ]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

/-- Pinsker, tensorization, and the conditional label-divergence identity,
with the original product output reference and original label entropy. -/
theorem success_labelEnergy_bound (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hW : ∀ x y, 0 < W.transition x y) (hp : 0 < rectSuccess W c A B) (lab : A × B → Γ) :
    let μ := retainedJoint W c A B
    let L := fun z : RectangleObservation A B Y n => lab z.1
    let Q := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
    labelEnergy (successPosterior W c A B) L Prod.snd Q ≤
      2 * (rectOutputDivergence W c A B + entropyRV μ L / rectSuccess W c A B) := by
  intro μ L Q
  have hn := successPosterior_isPMF W c hA hB hp
  have hm := retainedJoint_isPMF W c hA hB
  have hQ (t) : IsPMF (Q t) := outputLaw_isPMF W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)
  have hQpos (t y) : 0 < Q t y :=
    positive_outputLaw W hW (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t) y
  obtain ⟨hac, _, hbound⟩ := retained_label_divergence W c hA hB hW hp lab
  exact (labelEnergy_le_jointKL _ hn L Prod.snd (hm.dist L) Q hQ hQpos hac).trans
    (mul_le_mul_of_nonneg_left hbound (by norm_num))

/-- The first user's output shifts obey the finite divergence/entropy bound.
Only the label entropy varies with the chosen finite label. -/
theorem first_output_energy_bound (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) (hn : 3 ≤ n)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hW : ∀ x y, 0 < W.transition x y) (hp : 0 < rectSuccess W c A B)
    (ht : rectProductTestBound W c A B (rectEta n)) (l : A → Γ) :
    let μ := retainedJoint W c A B
    let L := fun z : RectangleObservation A B Y n => l z.1.1
    let Q := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
    labelEnergy μ L Prod.snd Q ≤
      2*(rectOutputDivergence W c A B + entropyRV μ L / rectSuccess W c A B) +
      6*((4*(Fintype.card X₂:ℝ)+1)/rectSuccess W c A B*rectDelta n) := by
  intro μ L Q
  exact (first_labelEnergy_le W c hn hA hB hp ht l).trans
    (add_le_add (success_labelEnergy_bound W c hA hB hW hp (fun z => l z.1)) le_rfl)

/-- The analogous bound for a label of the second user. -/
theorem second_output_energy_bound (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) (hn : 3 ≤ n)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hW : ∀ x y, 0 < W.transition x y) (hp : 0 < rectSuccess W c A B)
    (ht : rectProductTestBound W c A B (rectEta n)) (l : B → Γ) :
    let μ := retainedJoint W c A B
    let L := fun z : RectangleObservation A B Y n => l z.1.2
    let Q := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
    labelEnergy μ L Prod.snd Q ≤
      2*(rectOutputDivergence W c A B + entropyRV μ L / rectSuccess W c A B) +
      6*((4*(Fintype.card X₁:ℝ)+1)/rectSuccess W c A B*rectDelta n) := by
  intro μ L Q
  exact (second_labelEnergy_le W c hn hA hB hp ht l).trans
    (add_le_add (success_labelEnergy_bound W c hA hB hW hp (fun z => l z.2)) le_rfl)

end
end DMMAC
