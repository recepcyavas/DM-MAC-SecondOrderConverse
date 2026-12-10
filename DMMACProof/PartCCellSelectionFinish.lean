import DMMACProof.PartCCellSelectionMAC
import DMMACProof.PartCReferenceLemma

/-! Compose the Part A partition bounds, Lemma 11 and the cell selector. -/

namespace DMMAC
open InfoTheory MeasureTheory Filter
open Finset hiding expect
open scoped BigOperators RealInnerProductSpace InnerProductSpace Topology
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

/-- The interaction plus channel noise, with the normalization of (105)–(106). -/
def partCCellJN (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (z : RectangleObservation A B Y n) : ActiveDensitySpace :=
  WithLp.toLp 2 (fun k => (cellInteractionRaw W c l.1.val l.2.val z k +
    rectNoiseRaw W c z k)/Real.sqrt (n:ℝ))

private theorem partCCellJN_error_norm (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (z : RectangleObservation A B Y n) :
    ‖(WithLp.toLp 2 (cellZeta W c P S l z) : ActiveDensitySpace) -
      partCCellJN W c P S l z‖^2 = ∑ k : Fin 2, (cellReferenceError W c P S l z k)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq] <;> rfl

variable {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- Lemma 12 applied to the actual scores and partitions. The only asymptotic
input beyond the bounds proved in Part A is the characteristic-function
conclusion of Lemma 10 for the interaction and channel noise. -/
theorem exists_cell_pair_with_weak_limit (hW : ∀ x y, 0 < W.transition x y)
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    (KH KΦ : ℝ) (ν : ProbabilityMeasure ActiveDensitySpace)
    (hb : ∀ᶠ k in atTop,
      CodebookPartitionBounds (k+1) (fun i : (r k).first => (c.code k).enc₁ i.val)
        (rectInput₁ (c.code k) (r k).first) (codeScore₁ W (c.code k) (r k).first (r k).second)
        KH KΦ (P k) ∧
      CodebookPartitionBounds (k+1) (fun i : (r k).second => (c.code k).enc₂ i.val)
        (rectInput₂ (c.code k) (r k).second) (codeScore₂ W (c.code k) (r k).first (r k).second)
        KH KΦ (S k))
    (hcf : ∀ u, Tendsto (fun k =>
      expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
        (retainedPairTags (P k) (S k))) (fun l =>
        ‖expectComplex (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) l)
          (fun z => cf ⟪partCCellJN W (c.code k) (P k) (S k) l z,u⟫_ℝ) -
            charFun (ν : Measure ActiveDensitySpace) u‖)) atTop (𝓝 0)) :
    ∃ l : ∀ k, (P k).parts × (S k).parts,
      (∀ η > 0, ∀ᶠ k in atTop, 1-ε.1-η ≤
        eventMass (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) (l k))
          (retainedSuccess (c.code k) (r k).first (r k).second)) ∧
      Tendsto (fun k => partCCellSizeLoss (P k) (S k) (l k)/sqrtBlock k) atTop (𝓝 0) ∧
      Tendsto (fun k => partCCellZetaLaw W (c.code k) (r k).first_nonempty (r k).second_nonempty
        (P k) (S k) (l k)) atTop (𝓝 ν) := by
  apply select_retained_cells c r P S (fun k => partCCellJN W (c.code k) (P k) (S k)) ν _ _ hcf
  · apply normalized_partition_entropy_tendsto _ (2*KH)
    · intro k
      let : Nonempty (r k).first := (r k).first_nonempty.coe_sort
      let : Nonempty (r k).second := (r k).second_nonempty.coe_sort
      rw [← partition_entropy_uniform,← partition_entropy_uniform]
      exact add_nonneg (entropyRV_nonneg uniformPMF_isPMF _) (entropyRV_nonneg uniformPMF_isPMF _)
    · filter_upwards [hb] with k hk
      rw [← partition_entropy_uniform,← partition_entropy_uniform]
      linarith only [hk.1.entropy_le,hk.2.entropy_le]
  · obtain ⟨f,hf,hlarge⟩ := cell_reference_error_mean_square_vanishes W hW KH KΦ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hf.comp (tendsto_add_atTop_nat 1))
    · exact Eventually.of_forall (fun k =>
        expect_nonneg ((retainedJoint_isPMF W (c.code k) (r k).first_nonempty
          (r k).second_nonempty).dist _).nonneg (fun l =>
          expect_nonneg (pairCellLaw_isPMF W (c.code k) (r k).first (r k).second (r k).first_nonempty
            (r k).second_nonempty (P k) (S k) l).nonneg (fun _ => sq_nonneg _)))
    · filter_upwards [hb,(tendsto_add_atTop_nat 1).eventually hlarge] with k hk hbig
      let tag : RectangleObservation (r k).first (r k).second Y (k+1) →
          (P k).parts × (S k).parts := retainedPairTags (P k) (S k)
      let μ := retainedJoint W (c.code k) (r k).first (r k).second
      have hμ : IsPMF μ :=
        retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty
      let F := fun l z => ∑ j : Fin 2, (cellReferenceError W (c.code k) (P k) (S k) l z j)^2
      have h := expect_label_rows hμ tag id F
      simp only [id_eq] at h
      have h' : expect (InfoTheory.dist μ tag)
          (fun l => expect (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) l) (F l)) =
            expect μ (fun z => F (tag z) z) := by
        simpa only [expect,mul_comm,pairCellLaw] using h.symm
      simp_rw [partCCellJN_error_norm]
      rw [h']
      exact hbig (c.code k) (r k).first_nonempty (r k).second_nonempty (P k) (S k) hk.1 hk.2

end
end DMMAC
