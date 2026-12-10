import DMMACProof.RetainedObservation
import DMMACProof.MemorylessEstimate
import DMMACProof.RectangleScales

/-! Lemma 1 of manuscript v6.8, Section III-A.1. -/
namespace DMMAC
open InfoTheory Finset
open scoped BigOperators
noncomputable section
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

/-- Both user orientations have the same factorization: for each time and
symbol label the conditional mean is the sum of a product of two tests. -/
private theorem transfer_factors {Z : Type*} [Fintype Z]
    (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) (hn : 3 ≤ n)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) (ht : rectProductTestBound W c A B (rectEta n))
    (f : A × B → Fin n → Y → ℝ) (hf : ∀ m t y, |f m t y| ≤ 1)
    (u : Fin n → Z → A → ℝ) (v : Fin n → Z → B → ℝ)
    (hu : ∀ t x i, |u t x i| ≤ 1) (hv : ∀ t x j, |v t x j| ≤ 1)
    (hfactor : ∀ (m : A × B) (t : Fin n),
      InfoTheory.expect (W.transition (c.enc₁ m.1.val t, c.enc₂ m.2.val t)) (f m t) =
        ∑ x, u t x m.1 * v t x m.2) :
    let μ := retainedJoint W c A B
    let F := fun z : RectangleObservation A B Y n => ∑ t, f z.1 t (z.2 t)
    |eventMean μ (retainedSuccess c A B) F - InfoTheory.expect μ F| ≤
      (4 * (Fintype.card Z : ℝ) + 1) / rectSuccess W c A B * rectDelta n := by
  intro μ F
  let _ : Nonempty A := hA.coe_sort
  let _ : Nonempty B := hB.coe_sort
  let q := prodDist (uniformPMF A) (uniformPMF B)
  let K := fun (m : A × B) (t : Fin n) => W.transition (c.enc₁ m.1.val t, c.enc₂ m.2.val t)
  have hμ : μ = jointOf q (fun m => prodPMF (K m)) := rfl
  have hp' : 0 < eventMass (jointOf q (fun m => prodPMF (K m))) (retainedSuccess c A B) := by
    rw [← hμ,retainedJoint_eventMass]; exact hp
  have h := transferWordEstimate q (uniformPMF_isPMF.prodDist uniformPMF_isPMF) K
    (fun m t => W.stochastic _) (retainedSuccess c A B) f hf
    (fun t x m => u t x m.1 * v t x m.2) (4 * rectEta n / rectSuccess W c A B)
    hfactor hp' (fun t x => retained_product_test W c ht (u t x) (v t x) (hu t x) (hv t x))
  change |eventMean μ (retainedSuccess c A B) F - InfoTheory.expect μ F| ≤
    n * (Fintype.card Z : ℝ) * (4 * rectEta n / rectSuccess W c A B) +
      Real.sqrt (n / eventMass μ (retainedSuccess c A B)) at h
  rw [retainedJoint_eventMass] at h
  refine h.trans ?_
  let p := rectSuccess W c A B
  have hnoise : Real.sqrt ((n:ℝ) / p) ≤ rectDelta n / p := by
    rw [Real.sqrt_div (by positivity : 0 ≤ (n:ℝ))]
    calc
      _ ≤ Real.sqrt (n:ℝ) / p := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hp
        (Real.le_sqrt_self_iff.mpr (retainedSuccess_le_one W c hA hB))
      _ ≤ _ := div_le_div_of_nonneg_right (sqrt_le_rectDelta hn) hp.le
  calc
    _ ≤ (n:ℝ) * Fintype.card Z * (4 * rectEta n / p) + rectDelta n / p :=
      add_le_add le_rfl hnoise
    _ = (4 * (Fintype.card Z : ℝ) + 1) / p * rectDelta n := by
      rw [← n_mul_rectEta]; ring

/-- Lemma 1, first orientation. The test can depend on all of the first
message, the second user's current symbol, and the current output. -/
theorem transfer_first (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) (hn : 3 ≤ n)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) (ht : rectProductTestBound W c A B (rectEta n))
    (ψ : Fin n → A → X₂ → Y → ℝ) (hψ : ∀ t i x y, |ψ t i x y| ≤ 1) :
    let μ := retainedJoint W c A B
    let F := fun z : RectangleObservation A B Y n => ∑ t, ψ t z.1.1 (c.enc₂ z.1.2.val t) (z.2 t)
    |eventMean μ (retainedSuccess c A B) F - InfoTheory.expect μ F| ≤
      (4 * (Fintype.card X₂ : ℝ) + 1) / rectSuccess W c A B * rectDelta n := by
  classical
  let f := fun (m : A × B) (t : Fin n) (y : Y) => ψ t m.1 (c.enc₂ m.2.val t) y
  let u := fun (t : Fin n) (x : X₂) (i : A) =>
    InfoTheory.expect (W.transition (c.enc₁ i.val t,x)) (ψ t i x)
  let v := fun (t : Fin n) (x : X₂) (j : B) => if c.enc₂ j.val t = x then (1:ℝ) else 0
  apply transfer_factors W c hn hA hB hp ht f (fun m t y => hψ _ _ _ _) u v
  · exact fun t x i => bounded_expect_abs (W.stochastic _) (hψ t i x)
  · intro t x j
    dsimp [v]
    split_ifs <;> norm_num
  · intro m t
    simp [u,v,f,mul_ite]

/-- Lemma 1 with the users exchanged. -/
theorem transfer_second (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) (hn : 3 ≤ n)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) (ht : rectProductTestBound W c A B (rectEta n))
    (ψ : Fin n → B → X₁ → Y → ℝ) (hψ : ∀ t j x y, |ψ t j x y| ≤ 1) :
    let μ := retainedJoint W c A B
    let F := fun z : RectangleObservation A B Y n => ∑ t, ψ t z.1.2 (c.enc₁ z.1.1.val t) (z.2 t)
    |eventMean μ (retainedSuccess c A B) F - InfoTheory.expect μ F| ≤
      (4 * (Fintype.card X₁ : ℝ) + 1) / rectSuccess W c A B * rectDelta n := by
  classical
  let f := fun (m : A × B) (t : Fin n) (y : Y) => ψ t m.2 (c.enc₁ m.1.val t) y
  let u := fun (t : Fin n) (x : X₁) (i : A) => if c.enc₁ i.val t = x then (1:ℝ) else 0
  let v := fun (t : Fin n) (x : X₁) (j : B) =>
    InfoTheory.expect (W.transition (x,c.enc₂ j.val t)) (ψ t j x)
  apply transfer_factors W c hn hA hB hp ht f (fun m t y => hψ _ _ _ _) u v
  · intro t x i
    dsimp [u]
    split_ifs <;> norm_num
  · exact fun t x j => bounded_expect_abs (W.stochastic _) (hψ t j x)
  · intro m t
    simp [u,v,f,ite_mul]

end
end DMMAC
