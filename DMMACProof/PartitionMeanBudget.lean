import DMMACProof.PartitionLabels
import DMMACProof.ConverseOpening

/-! Lemma 3 on the uniform messages of each retained codebook. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section
universe u

variable {Ω X : Type*} [Fintype Ω] [Fintype X] {M : Type u} [Fintype M] [DecidableEq M]
variable {n : ℕ}

theorem partition_energy_from_label_bound [Nonempty M] (μ : Ω → ℝ) (hμ : IsPMF μ)
    (msg : Ω → M) (word : M → Fin n → X) (p : Fin n → X → ℝ) (K Δ : ℝ)
    (hu : InfoTheory.dist μ msg = uniformPMF M)
    (h3 : CodebookMeanBound.{u} μ msg (word ∘ msg) p K Δ)
    (P : Finpartition (univ : Finset M)) :
    partPhi P (centeredIndicatorStack word p) ≤ K*(Δ + partEntropy P) := by
  let f := cellLabel P
  have h := h3 P.parts f
  change expect μ (fun z => ‖conditionalCenteredStack μ (f ∘ msg) (word ∘ msg) p ((f ∘ msg) z)‖^2) ≤
    K*(Δ+entropyRV μ (f ∘ msg)) at h
  rw [expect_sq_conditionalCenteredStack hμ, labelEnergy_pullback μ msg f word p,hu] at h
  have hH : entropyRV μ (f ∘ msg) = partEntropy P := by
    change entropy (InfoTheory.dist μ (f ∘ msg)) = _
    rw [dist_comp_eq μ msg f,hu]
    exact partition_entropy_uniform P
  rw [hH] at h
  rw [partition_phi_uniform]
  exact h

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {M₁ M₂ : ℕ}

theorem firstRetainedMessage_uniform (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hB : B.Nonempty) :
    InfoTheory.dist (retainedJoint W c A B) (fun z => z.1.1) = uniformPMF A := by
  let : Nonempty B := hB.coe_sort
  have hbase : InfoTheory.dist (retainedJoint W c A B) Prod.fst =
      prodDist (uniformPMF A) (uniformPMF B) :=
    dist_jointOf_fst (fun m => W.blockLaw_isPMF (c.enc₁ m.1.val) (c.enc₂ m.2.val))
  calc _ = InfoTheory.dist (InfoTheory.dist (retainedJoint W c A B) Prod.fst) Prod.fst :=
          dist_comp_eq _ _ _
       _ = _ := by rw [hbase,dist_prodDist_fst uniformPMF_isPMF]

theorem secondRetainedMessage_uniform (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) :
    InfoTheory.dist (retainedJoint W c A B) (fun z => z.1.2) = uniformPMF B := by
  let : Nonempty A := hA.coe_sort
  have hbase : InfoTheory.dist (retainedJoint W c A B) Prod.fst =
      prodDist (uniformPMF A) (uniformPMF B) :=
    dist_jointOf_fst (fun m => W.blockLaw_isPMF (c.enc₁ m.1.val) (c.enc₂ m.2.val))
  calc _ = InfoTheory.dist (InfoTheory.dist (retainedJoint W c A B) Prod.fst) Prod.snd :=
          dist_comp_eq _ _ _
       _ = _ := by rw [hbase,dist_prodDist_snd uniformPMF_isPMF]

end
end DMMAC
