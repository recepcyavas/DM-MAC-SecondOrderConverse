import DMMACProof.OutputCovarianceBound
import DMMACProof.OutputGammaTransfer
import DMMACProof.OutputMeanEnergy
import DMMACProof.OutputSuccessBounds

/-! The first comparison in Part B, for the partitions supplied by Lemma 4. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section
universe u
variable {X₁ X₂ : Type*} {Y : Type u} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- At the paper's choice (97), the actual cell covariance satisfies the admissibility
condition in (93). This proves (98) and (99) for the Part A partitions. -/
theorem partB_output_upper (source : ScalarHansonWrightMGF.{u}) :
    ∃ c₂ c₃ : ℝ, 0 < c₂ ∧ 0 < c₃ ∧
    ∀ {n M₁ M₂ : ℕ} (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
      (A : Finset (Fin M₁)) (B : Finset (Fin M₂)), A.Nonempty → B.Nonempty →
      (∀ x y, 0 < W.transition x y) → 0 < rectSuccess W c A B → 0 < rectBeta n →
    ∀ (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
      {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ : ℝ},
      CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P →
      CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S →
      let c₄ := 2*((Fintype.card X₁:ℝ)+Fintype.card X₂)
      let τ := c₂/(c₄*rectBeta n)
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
  obtain ⟨a,b,ha,hb,H⟩ := outputGamma_transfer (X₁ := X₁) (X₂ := X₂) (Y := Y) source
  refine ⟨a,b,ha,hb,?_⟩
  intro n M₁ M₂ W c A B hA hB hW hp hβ P S L₁ L₂ KH KΦ h₁ h₂ c₄ τ μ L test
  apply H W c A B hA hB hW hp P S τ
  have hpos : 0 < c₄ * rectBeta n := by dsimp only [c₄]; positivity
  have hτ : 0 < τ := div_pos ha hpos
  intro l
  have hspec := (outputOffCov_norms W c A B hA hB P S l hβ.le
    (h₁.covariance_bound _ l.1.property) (h₂.covariance_bound _ l.2.property)).1
  rw [abs_of_pos hτ]
  exact (mul_le_mul_of_nonneg_left hspec hτ.le).trans_eq (div_mul_cancel₀ _ hpos.ne')

end
end DMMAC
