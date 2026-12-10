import DMMACProof.RectangleLaw
import DMMACProof.MemorylessMoments
import DMMACProof.SuccessConditioning

/-! Joint law after restriction to a rectangle and before conditioning on success. -/
namespace DMMAC
open InfoTheory Finset
open scoped BigOperators
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

abbrev RectangleObservation (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (Y : Type*) (n : ℕ) :=
  (A × B) × (Fin n → Y)

/-- The retained messages are independently uniform, and each message pair
passes through its original encoders and channel. -/
def retainedJoint (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) : RectangleObservation A B Y n → ℝ :=
  jointOf (prodDist (uniformPMF A) (uniformPMF B))
    (fun m => W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val))

abbrev retainedSuccess (c : Code X₁ X₂ Y n M₁ M₂) (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (z : RectangleObservation A B Y n) : Prop :=
  c.dec z.2 = (z.1.1.val, z.1.2.val)

instance retainedSuccessDecidable (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) : DecidablePred (retainedSuccess c A B) :=
  fun _ => inferInstanceAs (Decidable (_ = _))

theorem retainedJoint_isPMF (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty) :
    IsPMF (retainedJoint W c A B) := by
  let _ : Nonempty A := hA.coe_sort
  let _ : Nonempty B := hB.coe_sort
  exact jointOf_isPMF (uniformPMF_isPMF.prodDist uniformPMF_isPMF)
    (fun m => W.blockLaw_isPMF (c.enc₁ m.1.val) (c.enc₂ m.2.val))

private theorem rectMessage_expect (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (f : Fin M₁ → Fin M₂ → ℝ) :
    InfoTheory.expect (prodDist (uniformPMF A) (uniformPMF B)) (fun z => f z.1.val z.2.val) =
      rectMean A B f := by
  rw [rectMean_subtype]
  simp only [InfoTheory.expect, prodDist, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem retainedJoint_expect_message (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (f : Fin M₁ → Fin M₂ → ℝ) :
    InfoTheory.expect (retainedJoint W c A B) (fun z => f z.1.1.val z.1.2.val) = rectMean A B f := by
  unfold retainedJoint
  rw [finite_joint_expect]
  simp_rw [expect_const (W.blockLaw_isPMF _ _)]
  exact rectMessage_expect A B f

theorem retainedJoint_expect_success_message (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (f : Fin M₁ → Fin M₂ → ℝ) :
    InfoTheory.expect (retainedJoint W c A B)
      (fun z => if retainedSuccess c A B z then f z.1.1.val z.1.2.val else 0) =
      rectMean A B (fun i j => f i j * pairSuccess W c i j) := by
  unfold retainedJoint
  rw [finite_joint_expect]
  have h (m : A × B) : InfoTheory.expect (W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val))
        (fun y => if retainedSuccess c A B (m,y) then f m.1.val m.2.val else 0) =
      f m.1.val m.2.val * pairSuccess W c m.1.val m.2.val := by
    simp only [InfoTheory.expect, pairSuccess, mul_sum, retainedSuccess]
    apply sum_congr rfl
    intro y _
    split_ifs <;> simp
  simp_rw [h]
  exact rectMessage_expect A B (fun i j => f i j * pairSuccess W c i j)

theorem retainedJoint_eventMass (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) :
    eventMass (retainedJoint W c A B) (retainedSuccess c A B) = rectSuccess W c A B := by
  simpa only [eventMass, rectSuccess, one_mul] using
    retainedJoint_expect_success_message W c A B (fun _ _ => 1)

theorem retainedSuccess_le_one (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty) :
    rectSuccess W c A B ≤ 1 := by
  have hμ := retainedJoint_isPMF W c hA hB
  rw [← retainedJoint_eventMass, eventMass]
  refine (expect_mono (g := fun _ => 1) hμ.nonneg ?_).trans_eq (expect_const hμ 1)
  intro z
  split_ifs <;> norm_num

private def extTest {I : Type*} (A : Finset I) (f : A → ℝ) (i : I) : ℝ := by
  classical
  exact if hi : i ∈ A then f ⟨i,hi⟩ else 0

private theorem extTest_val {I : Type*} (A : Finset I) (f : A → ℝ) (i : A) :
    extTest A f i.val = f i := dite_eq_left i.property

/-- The rectangle's message-product test bound is also the event-conditioned
expectation bound in the actual joint distribution of messages and output. -/
theorem retained_product_test (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} {η : ℝ} (ht : rectProductTestBound W c A B η)
    (f : A → ℝ) (g : B → ℝ) (hf : ∀ a, |f a| ≤ 1) (hg : ∀ b, |g b| ≤ 1) :
    |eventMean (retainedJoint W c A B) (retainedSuccess c A B) (fun z => f z.1.1 * g z.1.2) -
      InfoTheory.expect (retainedJoint W c A B) (fun z => f z.1.1 * g z.1.2)| ≤
      4 * η / rectSuccess W c A B := by
  classical
  have h := ht (extTest A f) (extTest B g)
    (fun i hi => by simpa [extTest, hi] using hf ⟨i,hi⟩)
    (fun j hj => by simpa [extTest, hj] using hg ⟨j,hj⟩)
  let F := fun i j => extTest A f i * extTest B g j
  have h' : |rectMean A B (fun i j => F i j * pairSuccess W c i j) / rectSuccess W c A B -
      rectMean A B F| ≤ 4 * η / rectSuccess W c A B := h
  rw [← retainedJoint_expect_success_message, ← retainedJoint_expect_message W c A B F] at h'
  unfold eventMean
  rw [retainedJoint_eventMass]
  simpa only [F, extTest_val] using h'

end
end DMMAC
