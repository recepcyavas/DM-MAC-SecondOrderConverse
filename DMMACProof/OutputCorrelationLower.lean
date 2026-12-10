import DMMACProof.PartBOutputUpper

/-! The two evaluations of the output statistic, with explicit finite errors. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

/-- Finite form of the lower evaluation (102). -/
theorem outputGamma_lower (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ : ℝ}
    (h₁ : CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P)
    (h₂ : CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S)
    (hβ : 0 ≤ rectBeta n) (v : ℝ)
    (hv : ∀ l, variance (pairCellLaw W c A B P S l) (fun z => outputGamma W c A B P S l z.2) ≤ v) :
    let c₄ := 2*((Fintype.card X₁:ℝ)+Fintype.card X₂)
    let μ := retainedJoint W c A B
    let L := retainedPairTags P S (Y := Y) (n := n)
    let succ := retainedSuccess c A B
    let E := fun z => quadFrobSq (outputOffCov W c A B P S (L z))
    let G := fun z => outputGamma W c A B P S (L z) z.2
    let p := rectSuccess W c A B
    eventMean μ succ E -
        c₄*rectBeta n * ((Fintype.card Y:ℝ)*c₄*(KΦ*rectDelta n)/p) -
        Real.sqrt (v/p) ≤ eventMean μ succ G := by
  intro c₄ μ L succ E G p
  have hμ := retainedJoint_isPMF W c hA hB
  have hp' : eventMass μ succ = p := retainedJoint_eventMass W c A B
  let e := fun l => quadFrobSq (outputOffCov W c A B P S l)
  let g := fun l (z : RectangleObservation A B Y n) => outputGamma W c A B P S l z.2
  let s := fun l => ‖outputMeanShift W c A B P S l‖^2
  have hb : 0 ≤ c₄*rectBeta n := by dsimp [c₄]; positivity
  have hmean (l) : e l - c₄*rectBeta n*s l ≤ expect (pairCellLaw W c A B P S l) (g l) := by
    have hn := (outputOffCov_norms W c A B hA hB P S l hβ
      (h₁.covariance_bound _ l.1.property) (h₂.covariance_bound _ l.2.property)).1
    rw [show expect (pairCellLaw W c A B P S l) (g l) = _ from cellGamma_mean W c A B P S l]
    have ht := (abs_quadEval_le_opNorm (outputOffCov W c A B P S l)
      (outputMeanShift W c A B P S l)).trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
    change |quadEval _ _| ≤ c₄*rectBeta n*s l at ht
    linarith only [(abs_le.mp ht).1]
  have h := success_lower_of_cell_moments hμ succ (by rw [hp']; exact hp)
    L g e s hb (fun _ => sq_nonneg _) hmean hv
  rw [hp'] at h
  have he := outputMeanShift_energy W c hA hB P S h₁ h₂
  have he' : expect μ (fun x => s (L x)) ≤ (Fintype.card Y:ℝ)*c₄*(KΦ*rectDelta n) := by
    rw [show (Fintype.card Y:ℝ)*c₄ = 2*(Fintype.card Y:ℝ)*((Fintype.card X₁:ℝ)+Fintype.card X₂) by dsimp [c₄]; ring]
    exact he
  have hcomp := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he' hp.le) hb
  exact (sub_le_sub_right (sub_le_sub_left hcomp _) _).trans h

universe u

/-- Finite upper bound on the success-conditioned energy in Lemma 6. -/
theorem outputCorrelation_finite {Y : Type u} [Fintype Y] [Nonempty Y]
    (source : ScalarHansonWrightMGF.{u}) {X₁ X₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Nonempty X₁] [Nonempty X₂] :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ {n M₁ M₂ : ℕ} (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
      {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}, A.Nonempty → B.Nonempty →
      (∀ x y, 0 < W.transition x y) → 0 < rectSuccess W c A B → 0 < rectBeta n →
    ∀ (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
      {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ : ℝ},
      CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P →
      CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S →
    ∀ v : ℝ,
      (∀ l, variance (pairCellLaw W c A B P S l) (fun z => outputGamma W c A B P S l z.2) ≤ v) →
      let c₄ := 2*((Fintype.card X₁:ℝ)+Fintype.card X₂)
      let τ := a/(c₄*rectBeta n)
      let μ := retainedJoint W c A B
      let p := rectSuccess W c A B
      b*τ ≤ 1/2 →
      eventMean μ (retainedSuccess c A B) (fun z =>
        quadFrobSq (outputOffCov W c A B P S (retainedPairTags P S z))) ≤
        2*(rectOutputDivergence W c A B +
          (entropyRV μ (fun z => cellLabel P z.1.1)+entropyRV μ (fun z => cellLabel S z.1.2))/p)/τ +
          2*(c₄*rectBeta n*((Fintype.card Y:ℝ)*c₄*(KΦ*rectDelta n)/p)+ Real.sqrt (v/p)) := by
  obtain ⟨a,b,ha,hb,H⟩ := partB_output_upper (X₁ := X₁) (X₂ := X₂) (Y := Y) source
  refine ⟨a,b,ha,hb,?_⟩
  intro n M₁ M₂ W c A B hA hB hW hp hβ P S L₁ L₂ KH KΦ h₁ h₂ v hv c₄ τ μ p ht
  let E := fun z : RectangleObservation A B Y n =>
    quadFrobSq (outputOffCov W c A B P S (retainedPairTags P S z))
  let G := fun z : RectangleObservation A B Y n =>
    outputGamma W c A B P S (retainedPairTags P S z) z.2
  let succ := retainedSuccess c A B
  have hu := (H W c A B hA hB hW hp hβ P S h₁ h₂).2
  change eventMean μ succ (fun z => τ * G z - b*τ^2*E z) ≤ _ at hu
  simp only [← expect_eventLaw,expect_sub,expect_const_mul] at hu
  simp only [expect_eventLaw] at hu
  have hl := outputGamma_lower W c A B hA hB hp P S h₁ h₂ hβ.le v hv
  have hτ : 0 < τ := div_pos ha (by dsimp only [c₄]; positivity)
  have he : 0 ≤ eventMean μ succ E := by
    rw [← expect_eventLaw]
    have hevent : 0 < eventMass μ succ := (retainedJoint_eventMass W c A B).symm ▸ hp
    exact expect_nonneg (eventLaw_isPMF (retainedJoint_isPMF W c hA hB) succ hevent).nonneg
      (fun _ => quadFrobSq_nonneg _)
  apply output_energy_absorb hτ he ht hu
  convert hl using 1
  ring

end
end DMMAC
