import DMMACProof.SmoothedRetainedReferences

/-! The two success-conditioned likelihood identities on their actual supports. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

/-- Expectations under success agree when the integrands agree wherever the
successful joint law has positive mass. -/
theorem successEventMean_congr_support (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (hp : 0 < rectSuccess W c A B)
    {f g : RectangleObservation A B Y n → ℝ}
    (h : ∀ z, 0 < successPosterior W c A B z → f z = g z) :
    eventMean (retainedJoint W c A B) (retainedSuccess c A B) f =
      eventMean (retainedJoint W c A B) (retainedSuccess c A B) g := by
  rw [← expect_eventLaw,← expect_eventLaw]
  change expect (successPosterior W c A B) f = expect (successPosterior W c A B) g
  unfold expect
  apply sum_congr rfl
  intro z _
  let m := successPosterior W c A B z
  change f z*m = g z*m
  by_cases hm : m = 0
  · simp [hm]
  · exact congrArg (fun x => x*m) (h z (lt_of_le_of_ne
      ((successPosterior_isPMF W c hA hB hp).nonneg z) (Ne.symm hm)))

/-- The likelihood identity needs reference positivity only on successful
outputs, since each remaining summand is multiplied by zero. -/
theorem success_log_identity_support {T : Type*} [Fintype T]
    (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (hp : 0 < rectSuccess W c A B)
    (v : RectangleObservation A B Y n → T) (hv : ∀ x z, v x = v z → x.2 = z.2)
    (Q : T → ℝ) (hQ : ∀ z, 0 < successPosterior W c A B z → 0 < Q (v z))
    {s : ℝ} (hs : 0 < s) :
    eventMean (retainedJoint W c A B) (retainedSuccess c A B)
      (fun z => Real.log (W.blockLaw (c.enc₁ z.1.1.val) (c.enc₂ z.1.2.val) z.2 / (s * Q (v z)))) =
    Real.log (((A.card : ℝ) * B.card * rectSuccess W c A B) / s) +
      relEntropyReal (InfoTheory.dist (successPosterior W c A B) v) Q := by
  let μ := successPosterior W c A B
  let R (t : T) := if 0 < Q t then Q t else 1
  have hR (t : T) : 0 < R t := by dsimp [R]; split_ifs with h; exact h; exact zero_lt_one
  have heq (z) (hz : 0 < μ z) : R (v z) = Q (v z) := if_pos (hQ z hz)
  have h := success_log_identity W c hA hB hp v hv R hR hs
  have hKL : relEntropyReal (InfoTheory.dist μ v) R = relEntropyReal (InfoTheory.dist μ v) Q := by
    unfold relEntropyReal
    rw [sum_dist_mul,sum_dist_mul]
    apply sum_congr rfl
    intro z _
    by_cases hz : μ z = 0
    · simp [hz]
    · rw [heq z (lt_of_le_of_ne ((successPosterior_isPMF W c hA hB hp).nonneg z) (Ne.symm hz))]
  rw [show InfoTheory.dist (successPosterior W c A B) v = InfoTheory.dist μ v from rfl,hKL] at h
  refine (successEventMean_congr_support W c hA hB hp (g := _) ?_).trans h
  intro z hz
  rw [heq z hz]

theorem successful_letter_positive (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (hp : 0 < rectSuccess W c A B)
    (z : RectangleObservation A B Y n) (hz : 0 < successPosterior W c A B z) (t : Fin n) :
    0 < W.transition (c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t) (z.2 t) := by
  have hS : retainedSuccess c A B z := by
    by_contra hb
    simp [successPosterior,eventLaw,hb] at hz
  have hA' : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hB' : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  rw [successPosterior_mass W c z hS] at hz
  have hw := (div_pos_iff_of_pos_right (mul_pos (mul_pos hA' hB') hp)).1 hz
  rw [W.blockLaw_eq_prod] at hw
  by_contra! h
  have hz0 := h.antisymm ((W.stochastic _).nonneg (z.2 t))
  exact (ne_of_gt hw) (prod_eq_zero (mem_univ t) hz0)

private theorem supported_log_word_ratio (W : Channel X₁ X₂ Y)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y : Fin n → Y) (Q : Fin n → Y → ℝ)
    (hW : ∀ t, 0 < W.transition (x₁ t,x₂ t) (y t)) (hQ : ∀ t, 0 < Q t (y t)) :
    Real.log (W.blockLaw x₁ x₂ y / prodPMF Q y) =
      ∑ t, Real.log (W.transition (x₁ t,x₂ t) (y t) / Q t (y t)) := by
  rw [W.blockLaw_eq_prod,prodPMF,← prod_div_distrib]
  exact Real.log_prod (fun t _ => div_ne_zero (hW t).ne' (hQ t).ne')

def smoothedRectDensity (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ)
    (t : Fin n) (z : RectangleObservation A B Y n) (j : Fin 2) : ℝ :=
  smoothInfoDensity W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂
    ((c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t),z.2 t) j

def smoothedRectDensitySum (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ)
    (j : Fin 2) (z : RectangleObservation A B Y n) : ℝ :=
  ∑ t, smoothedRectDensity W c A B s₁ s₂ t z j

private theorem absCont_dist_from_support {Ω T : Type*} [Fintype Ω] [Fintype T]
    {μ : Ω → ℝ} (hμ : IsPMF μ) (v : Ω → T) (Q : T → ℝ)
    (hQ : ∀ z, 0 < μ z → 0 < Q (v z)) : AbsCont (InfoTheory.dist μ v) Q := by
  intro t ht
  unfold InfoTheory.dist
  apply sum_eq_zero
  intro z _
  by_cases hz : v z = t
  · rw [if_pos hz]
    exact le_antisymm (le_of_not_gt (fun h => (hQ z h).ne' (hz.symm ▸ ht))) (hμ.nonneg z)
  · simp [hz]

private theorem positive_smoothed_sum_ref (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (hn : 0 < n) (hp : 0 < rectSuccess W c A B)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x)
    (z : RectangleObservation A B Y n) (hz : 0 < successPosterior W c A B z) (t : Fin n) :
    0 < smoothOutputLaw W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ (z.2 t) :=
  (mul_pos (smoothingWeight_pos hn) (mul_pos (mul_pos (hf₁ _) (hf₂ _))
    (successful_letter_positive W c hA hB hp z hz t))).trans_le
    (smoothOutputLaw_ge_transition W hn (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)
      hs₁ hs₂ _ _)

private theorem positive_smoothed_user_ref (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (hn : 0 < n) (hp : 0 < rectSuccess W c A B)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x)
    (z : RectangleObservation A B Y n) (hz : 0 < successPosterior W c A B z) (t : Fin n) :
    0 < smoothOutputGivenSecond W n (rectInput₁ c A t) s₁ (c.enc₂ z.1.2.val t) (z.2 t) :=
  (mul_pos (smoothingWeight_pos hn) (mul_pos (mul_pos (hf₁ _) (hf₂ _))
    (successful_letter_positive W c hA hB hp z hz t))).trans_le
    (smoothOutputGivenSecond_ge_transition W hn (rectInput₁_isPMF c A hA t) hs₁ hs₂ _ _)

theorem smoothedSuccess_sumDensity_identity (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (hn : 0 < n) (hp : 0 < rectSuccess W c A B)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) :
    eventMean (retainedJoint W c A B) (retainedSuccess c A B) (smoothedRectDensitySum W c A B s₁ s₂ 1) =
      Real.log ((A.card : ℝ)*B.card*rectSuccess W c A B) +
        smoothedRectOutputDivergence W c A B s₁ s₂ := by
  let Q := fun t => smoothOutputLaw W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂
  have hpos z hz t := positive_smoothed_sum_ref W c hA hB hn hp hs₁ hs₂ hf₁ hf₂ z hz t
  have h := success_log_identity_support W c hA hB hp Prod.snd (fun _ _ e => e)
    (prodPMF Q) (fun z hz => prod_pos (fun t _ => hpos z hz t)) (s := 1) zero_lt_one
  simp only [one_mul,div_one] at h
  refine (successEventMean_congr_support W c hA hB hp ?_).trans h
  intro z hz
  exact (supported_log_word_ratio W _ _ _ Q (successful_letter_positive W c hA hB hp z hz)
    (hpos z hz)).symm

theorem smoothedSuccess_userDensity_identity (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (hn : 0 < n) (hp : 0 < rectSuccess W c A B)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) :
    eventMean (retainedJoint W c A B) (retainedSuccess c A B) (smoothedRectDensitySum W c A B s₁ s₂ 0) =
      Real.log ((A.card : ℝ)*rectSuccess W c A B) + smoothedRectUserDivergence W c A B s₁ := by
  let v (z : RectangleObservation A B Y n) := (z.1.2,z.2)
  let Q (j : B) := fun t => smoothOutputGivenSecond W n (rectInput₁ c A t) s₁ (c.enc₂ j.val t)
  have hB' : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hpos z hz t := positive_smoothed_user_ref W c hA hB hn hp hs₁ hs₂ hf₁ hf₂ z hz t
  have hden (z : RectangleObservation A B Y n) :
      (B.card : ℝ)*smoothedRectUserReference W c A B s₁ (v z) = prodPMF (Q z.1.2) z.2 := by
    simp [smoothedRectUserReference,jointOf,uniformPMF,v,Q,hB'.ne']
  have hRef z (hz : 0 < successPosterior W c A B z) :
      0 < smoothedRectUserReference W c A B s₁ (v z) := by
    apply (mul_pos_iff_of_pos_left hB').1
    rw [hden]
    exact prod_pos fun t _ => hpos z hz t
  have h := success_log_identity_support W c hA hB hp v
    (fun _ _ e => congrArg (Prod.snd : B × (Fin n → Y) → Fin n → Y) e)
    (smoothedRectUserReference W c A B s₁) hRef hB'
  have hc : (A.card : ℝ)*B.card*rectSuccess W c A B/B.card =
      A.card*rectSuccess W c A B := by field_simp [hB'.ne']
  rw [hc] at h
  refine (successEventMean_congr_support W c hA hB hp ?_).trans h
  intro z hz
  rw [hden]
  exact (supported_log_word_ratio W _ _ _ (Q z.1.2) (successful_letter_positive W c hA hB hp z hz)
    (hpos z hz)).symm

theorem smoothedSuccess_userDivergence_nonneg (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (hn : 0 < n) (hp : 0 < rectSuccess W c A B)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) :
    0 ≤ smoothedRectUserDivergence W c A B s₁ := by
  let v (z : RectangleObservation A B Y n) := (z.1.2,z.2)
  let : Nonempty B := hB.coe_sort
  have hμ := successPosterior_isPMF W c hA hB hp
  have hB' : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hpos z hz t := positive_smoothed_user_ref W c hA hB hn hp hs₁ hs₂ hf₁ hf₂ z hz t
  apply relEntropyReal_nonneg (hμ.dist v)
    (jointOf_isPMF uniformPMF_isPMF (fun j => prodPMF_isPMF fun t =>
      smoothOutputGivenSecond_isPMF W hn (rectInput₁_isPMF c A hA t) hs₁ (c.enc₂ j.val t)))
  exact absCont_dist_from_support hμ v _ (fun z hz => mul_pos
    (by simpa [uniformPMF] using inv_pos.mpr hB')
    (prod_pos (fun t _ => hpos z hz t)))

end
end DMMAC

