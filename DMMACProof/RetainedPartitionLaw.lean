import DMMACProof.PartitionMeanBudget

/-! A cell average is the conditional mean for the original retained
experiment, and the two separately constructed labels have a product law. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

private theorem expect_via_message {Ω M : Type*} [Fintype Ω] [Fintype M]
    (μ : Ω → ℝ) (m : Ω → M) (f : M → ℝ) :
    expect μ (f ∘ m) = expect (InfoTheory.dist μ m) f := by
  simpa only [expect,Function.comp_apply,mul_comm] using (sum_dist_mul μ m f).symm

/-- The distribution of a message may be realized as a coordinate of a
joint experiment. Conditioning on its label gives the uniform cell average. -/
theorem uniform_message_cell_expect {Ω M : Type*} [Fintype Ω] [Fintype M] [Nonempty M]
    [DecidableEq M] (μ : Ω → ℝ) (msg : Ω → M)
    (hu : InfoTheory.dist μ msg = uniformPMF M) (P : Finpartition (univ : Finset M))
    (J : P.parts) (f : M → ℝ) :
    eventMean μ (fun z => cellLabel P (msg z) = J) (f ∘ msg) = cellAvg J.val f := by
  have hweight : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard : (J.val.card:ℝ) ≠ 0 := by exact_mod_cast (P.nonempty_of_mem_parts J.property).card_pos.ne'
  have take (g : M → ℝ) :
      expect μ (fun z => if cellLabel P (msg z) = J then g (msg z) else 0) =
      (∑ x ∈ J.val, g x)/(Fintype.card M:ℝ) := by
    rw [show (fun z => if cellLabel P (msg z) = J then g (msg z) else 0) =
        (fun x => if cellLabel P x = J then g x else 0) ∘ msg from rfl,
      expect_via_message,hu]
    simp only [expect,uniformPMF,one_div,← sum_mul,cellLabel_eq_iff,← sum_filter]
    have he : univ.filter (fun i => i ∈ J.val) = J.val := by ext; simp
    rw [he,div_eq_mul_inv]
  unfold eventMean eventMass
  change expect μ (fun z => if cellLabel P (msg z) = J then f (msg z) else 0) / _ = _
  rw [take f,take (fun _ => 1)]
  simp [cellAvg,nsmul_eq_mul]
  field_simp

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

/-- Product law of separately labeled messages under the retained code. -/
theorem retained_separate_label_law (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    {Γ Δ : Type*} [Fintype Γ] [Fintype Δ] (f : A → Γ) (g : B → Δ) :
    let μ := retainedJoint W c A B
    InfoTheory.dist μ (fun z => (f z.1.1,g z.1.2)) =
      prodDist (InfoTheory.dist μ (fun z => f z.1.1)) (InfoTheory.dist μ (fun z => g z.1.2)) := by
  intro μ
  let m₁ := fun z : RectangleObservation A B Y n => z.1.1
  let m₂ := fun z : RectangleObservation A B Y n => z.1.2
  have hj : InfoTheory.dist μ Prod.fst = prodDist (uniformPMF A) (uniformPMF B) :=
    dist_jointOf_fst fun m => W.blockLaw_isPMF (c.enc₁ m.1.val) (c.enc₂ m.2.val)
  change InfoTheory.dist μ ((fun z : A × B => (f z.1,g z.2)) ∘ Prod.fst) =
    prodDist (InfoTheory.dist μ (f ∘ m₁)) (InfoTheory.dist μ (g ∘ m₂))
  rw [dist_comp_eq μ Prod.fst, hj,dist_comp_eq μ m₁ f,dist_comp_eq μ m₂ g,
    show InfoTheory.dist μ m₁ = uniformPMF A from firstRetainedMessage_uniform W c A B hB,
    show InfoTheory.dist μ m₂ = uniformPMF B from secondRetainedMessage_uniform W c A B hA]
  funext z
  exact dist_prodDist_pair (uniformPMF A) (uniformPMF B) f g z.1 z.2

end
end DMMAC
