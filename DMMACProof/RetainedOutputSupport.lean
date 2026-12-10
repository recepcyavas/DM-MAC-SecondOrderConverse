import DMMACProof.OutputChangeOfLaw

/-! The retained output reference covers the actual law, even when the
channel has zero transitions. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect

noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

theorem rectOutputReference_pos_on_joint (W : Channel X₁ X₂ Y)
    (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (z : RectangleObservation A B Y n) (hz : 0 < retainedJoint W c A B z) :
    0 < rectOutputReference W c A B z.2 := by
  classical
  let : Nonempty A := hA.coe_sort
  let : Nonempty B := hB.coe_sort
  have hApos : 0 < uniformPMF A z.1.1 := by unfold uniformPMF; positivity
  have hBpos : 0 < uniformPMF B z.1.2 := by unfold uniformPMF; positivity
  let x₁ := c.enc₁ z.1.1.val
  let x₂ := c.enc₂ z.1.2.val
  change 0 < (uniformPMF A z.1.1 * uniformPMF B z.1.2) * W.blockLaw x₁ x₂ z.2 at hz
  have hblock : 0 < W.blockLaw x₁ x₂ z.2 := pos_of_mul_pos_right hz (mul_nonneg hApos.le hBpos.le)
  rw [Channel.blockLaw_eq_prod] at hblock
  unfold rectOutputReference prodPMF
  apply prod_pos
  intro t _
  have hw₀ := (W.stochastic (x₁ t,x₂ t)).nonneg (z.2 t)
  have hw : 0 < W.transition (x₁ t,x₂ t) (z.2 t) := by
    apply lt_of_le_of_ne hw₀
    intro ht
    exact hblock.ne' (prod_eq_zero (mem_univ t) ht.symm)
  have h₁ : 0 < rectInput₁ c A t (x₁ t) :=
    dist_pos (ω := z.1.1) uniformPMF_isPMF _ hApos
  have h₂ : 0 < rectInput₂ c B t (x₂ t) :=
    dist_pos (ω := z.1.2) uniformPMF_isPMF _ hBpos
  exact (infoDensity_support W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)
    ((x₁ t,x₂ t),z.2 t) (mul_pos (mul_pos h₁ h₂) hw)).2.2

/-- The success-output law is absolutely continuous with respect to the
product of the retained per-position output laws. -/
theorem retainedOutput_absCont_reference (W : Channel X₁ X₂ Y)
    (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty) :
    AbsCont (successOutputLaw W c A B) (rectOutputReference W c A B) := by
  classical
  intro y hy
  unfold successOutputLaw InfoTheory.dist
  apply sum_eq_zero
  intro z _
  by_cases hz : z.2 = y
  · have h₀ : retainedJoint W c A B z = 0 := by
      apply le_antisymm _ ((retainedJoint_isPMF W c hA hB).nonneg z)
      apply le_of_not_gt
      intro h
      exact (rectOutputReference_pos_on_joint W c hA hB z h).ne' (hz ▸ hy)
    by_cases hs : retainedSuccess c A B z <;> simp [hz,successPosterior,eventLaw,hs,h₀]
  · simp [hz]

/-- The label KL bound with only support on the actual success law. -/
theorem retained_label_divergence_supported {L : Type*} [Fintype L]
    (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) (label : RectangleObservation A B Y n → L) :
    let μ := retainedJoint W c A B
    let j := InfoTheory.dist (successPosterior W c A B) (pair label Prod.snd)
    let ref := prodDist (InfoTheory.dist μ label) (rectOutputReference W c A B)
    AbsCont j ref ∧ relEntropyReal j ref ≤
      rectOutputDivergence W c A B + entropyRV μ label / rectSuccess W c A B := by
  intro μ j ref
  have hμ := retainedJoint_isPMF W c hA hB
  have hp' : 0 < eventMass μ (retainedSuccess c A B) := by
    rw [retainedJoint_eventMass]
    exact hp
  obtain ⟨hac,_,hbound⟩ := event_label_divergence hμ (retainedSuccess c A B) hp' label Prod.snd
    (rectOutputReference_isPMF W c A B hA hB) (retainedOutput_absCont_reference W c hA hB)
  refine ⟨hac,?_⟩
  simpa only [retainedJoint_eventMass,rectOutputDivergence,successOutputLaw,successPosterior,μ,j,ref] using hbound

/-- Transfer a bounded-exponential-moment test to the successful law. The
test uses only the observed output and the retained partition label. -/
theorem retained_exp_transfer_supported {L : Type*} [Fintype L]
    (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) (label : RectangleObservation A B Y n → L)
    (test : L → (Fin n → Y) → ℝ) :
    let μ := retainedJoint W c A B
    expect (prodDist (InfoTheory.dist μ label) (rectOutputReference W c A B))
      (fun v => Real.exp (test v.1 v.2)) ≤ 1 →
    eventMean μ (retainedSuccess c A B) (fun z => test (label z) z.2) ≤
      rectOutputDivergence W c A B + entropyRV μ label / rectSuccess W c A B := by
  intro μ hm
  obtain ⟨hac,hKL⟩ := retained_label_divergence_supported W c hA hB hp label
  have hj := (successPosterior_isPMF W c hA hB hp).dist (pair label Prod.snd)
  have href := ((retainedJoint_isPMF W c hA hB).dist label).prodDist
    (rectOutputReference_isPMF W c A B hA hB)
  have ht := expect_le_kl_of_exp_le_one hj href hac (fun v => test v.1 v.2) hm
  have he : expect (InfoTheory.dist (successPosterior W c A B) (pair label Prod.snd))
      (fun v => test v.1 v.2) = eventMean μ (retainedSuccess c A B) (fun z => test (label z) z.2) := by
    rw [← expect_eventLaw]
    simpa only [InfoTheory.expect,mul_comm,pair,successPosterior] using
      sum_dist_mul (successPosterior W c A B) (pair label Prod.snd) (fun v => test v.1 v.2)
  exact (he ▸ ht).trans hKL

end
end DMMAC
