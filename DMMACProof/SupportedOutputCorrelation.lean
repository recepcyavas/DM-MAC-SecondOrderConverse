import DMMACProof.OutputCorrelationLower
import DMMACProof.RetainedOutputSupport
import DMMACProof.OutputCovarianceBound

/-! The finite comparison of output correlations with support on the actual
output law. The statistics and operator bounds are those of Lemma 6. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section
universe u
variable {X₁ X₂ : Type*} {Y : Type u} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- One pair of constants works for every length, code, retained rectangle, and pair of
partitions. The parameter may have either sign, within the stated operator-norm range. -/
theorem outputGamma_transfer_supported (source : ScalarHansonWrightMGF.{u}) :
    ∃ c₂ c₃ : ℝ, 0 < c₂ ∧ 0 < c₃ ∧
    ∀ {n M₁ M₂ : ℕ} (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
      (A : Finset (Fin M₁)) (B : Finset (Fin M₂)), A.Nonempty → B.Nonempty →
      0 < rectSuccess W c A B →
    ∀ (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B)) (τ : ℝ),
      (∀ l, |τ| * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (outputOffCov W c A B P S l)‖ ≤ c₂) →
      let μ := retainedJoint W c A B
      let L := retainedPairTags P S (Y := Y) (n := n)
      let test := fun l y => τ * outputGamma W c A B P S l y -
        c₃ * τ^2 * quadFrobSq (outputOffCov W c A B P S l)
      expect (prodDist (InfoTheory.dist μ L) (rectOutputReference W c A B))
        (fun z => Real.exp (test z.1 z.2)) ≤ 1 ∧
      eventMean μ (retainedSuccess c A B) (fun z => test (L z) z.2) ≤
        rectOutputDivergence W c A B +
          (entropyRV μ (fun z => cellLabel P z.1.1) + entropyRV μ (fun z => cellLabel S z.1.2)) /
            rectSuccess W c A B := by
  obtain ⟨a,b,ha,hb,hm⟩ := independent_output_mgf Y source
  refine ⟨a,b,ha,hb,?_⟩
  intro n M₁ M₂ W c A B hA hB hp P S τ hτ μ L test
  let q := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
  have hq (t) : IsPMF (q t) :=
    outputLaw_isPMF W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)
  have hc (l) : expect (rectOutputReference W c A B)
        (fun y => Real.exp (τ * outputGamma W c A B P S l y)) ≤
      Real.exp (b * τ^2 * quadFrobSq (outputOffCov W c A B P S l)) := by
    have h := hm n q hq _ (outputOffCov_symm W c A B P S l)
      (fun t i j => offBlock_same _ t i j) τ (hτ l)
    unfold expect
    exact (sum_congr rfl (fun y _ => mul_comm _ _)).trans_le h
  have mgf := compensate_by_label ((retainedJoint_isPMF W c hA hB).dist L)
    (fun l y => τ * outputGamma W c A B P S l y)
    (fun l => b * τ^2 * quadFrobSq (outputOffCov W c A B P S l)) hc
  refine ⟨mgf, ?_⟩
  have hv := retained_exp_transfer_supported W c hA hB hp L test mgf
  have hμ := retainedJoint_isPMF W c hA hB
  have hH := entropyRV_pair_le_add hμ (fun z => cellLabel P z.1.1) (fun z => cellLabel S z.1.2)
  exact hv.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hH hp.le))


/-- Finite upper bound on the success-conditioned energy in Lemma 6. -/
theorem outputCorrelation_finite_supported (source : ScalarHansonWrightMGF.{u}) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ {n M₁ M₂ : ℕ} (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
      {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}, A.Nonempty → B.Nonempty →
      0 < rectSuccess W c A B → 0 < rectBeta n →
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
  obtain ⟨a,b,ha,hb,H⟩ := outputGamma_transfer_supported (X₁ := X₁) (X₂ := X₂) (Y := Y) source
  refine ⟨a,b,ha,hb,?_⟩
  intro n M₁ M₂ W c A B hA hB hp hβ P S L₁ L₂ KH KΦ h₁ h₂ v hv c₄ τ μ p ht
  let E := fun z : RectangleObservation A B Y n =>
    quadFrobSq (outputOffCov W c A B P S (retainedPairTags P S z))
  let G := fun z : RectangleObservation A B Y n =>
    outputGamma W c A B P S (retainedPairTags P S z) z.2
  let succ := retainedSuccess c A B
  have hnorm (l) : |τ| * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (outputOffCov W c A B P S l)‖ ≤ a := by
    have hpos : 0 < c₄*rectBeta n := mul_pos (by dsimp [c₄]; positivity) hβ
    have hs := (outputOffCov_norms W c A B hA hB P S l hβ.le
      (h₁.covariance_bound _ l.1.property) (h₂.covariance_bound _ l.2.property)).1
    have hτ : 0 < τ := div_pos ha hpos
    rw [abs_of_pos hτ]
    exact (mul_le_mul_of_nonneg_left hs hτ.le).trans_eq (div_mul_cancel₀ _ hpos.ne')
  have hu := (H W c A B hA hB hp P S τ hnorm).2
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
