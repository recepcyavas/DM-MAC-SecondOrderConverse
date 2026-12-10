import DMMACProof.SuccessFibers
import DMMACProof.RetainedLetters

/-! Divergence identities under correct decoding for the retained codebook. -/
namespace DMMAC
open InfoTheory Finset
open scoped BigOperators
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

def rectOutputReference (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) : (Fin n → Y) → ℝ :=
  prodPMF fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)

/-- Reference output distribution for the user-1 constraint. The retained
second message is uniform, and conditional on it the outputs are independent. -/
def rectUserReference (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) : B × (Fin n → Y) → ℝ :=
  jointOf (uniformPMF B) fun j => prodPMF fun t =>
    outputGivenSecond W (rectInput₁ c A t) (c.enc₂ j.val t)

theorem rectOutputReference_isPMF (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty) :
    IsPMF (rectOutputReference W c A B) :=
  prodPMF_isPMF fun t => outputLaw_isPMF W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)

theorem rectUserReference_isPMF (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty) :
    IsPMF (rectUserReference W c A B) := by
  let : Nonempty B := hB.coe_sort
  exact jointOf_isPMF uniformPMF_isPMF (fun j => prodPMF_isPMF
    (fun t => outputGivenSecond_isChannel W (rectInput₁_isPMF c A hA t) (c.enc₂ j.val t)))

theorem rectOutputReference_pos (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hW : ∀ x y, 0 < W.transition x y) (y : Fin n → Y) : 0 < rectOutputReference W c A B y := by
  unfold rectOutputReference prodPMF
  exact prod_pos fun t _ => positive_outputLaw W hW (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t) (y t)

private theorem userRef_pos (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hW : ∀ x y, 0 < W.transition x y) (z : B × (Fin n → Y)) : 0 < rectUserReference W c A B z := by
  have hB' : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  apply mul_pos
  · simpa [uniformPMF] using inv_pos.mpr hB'
  · exact prod_pos fun t _ => positive_outputGivenSecond W hW (rectInput₁_isPMF c A hA t) _ _

def rectOutputDivergence (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) : ℝ :=
  relEntropyReal (successOutputLaw W c A B) (rectOutputReference W c A B)

def rectUserDivergence (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) : ℝ :=
  relEntropyReal (successSecondOutputLaw W c A B) (rectUserReference W c A B)

theorem rectOutputDivergence_nonneg (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hW : ∀ x y, 0 < W.transition x y) (hp : 0 < rectSuccess W c A B) :
    0 ≤ rectOutputDivergence W c A B :=
  relEntropyReal_nonneg ((successPosterior_isPMF W c hA hB hp).dist Prod.snd)
    (rectOutputReference_isPMF W c A B hA hB)
    (fun y hy => ((rectOutputReference_pos W c A B hA hB hW y).ne' hy).elim)

theorem success_userDivergence_nonneg (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hW : ∀ x y, 0 < W.transition x y) (hp : 0 < rectSuccess W c A B) :
    0 ≤ rectUserDivergence W c A B :=
  relEntropyReal_nonneg ((successPosterior_isPMF W c hA hB hp).dist (fun z => (z.1.2,z.2)))
    (rectUserReference_isPMF W c A B hA hB)
    (fun y hy => ((userRef_pos W c A B hA hB hW y).ne' hy).elim)

/-- Strictly positive reference rows make the extended KL finite and equal
to the real-valued divergence used in the estimates. -/
theorem rectOutputDivergence_finite (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hW : ∀ x y, 0 < W.transition x y) :
    relEntropy (successOutputLaw W c A B) (rectOutputReference W c A B) =
      (rectOutputDivergence W c A B : EReal) :=
  relEntropy_of_absCont (fun y hy => ((rectOutputReference_pos W c A B hA hB hW y).ne' hy).elim)

theorem rectUserDivergence_finite (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hW : ∀ x y, 0 < W.transition x y) :
    relEntropy (successSecondOutputLaw W c A B) (rectUserReference W c A B) =
      (rectUserDivergence W c A B : EReal) :=
  relEntropy_of_absCont (fun y hy => ((userRef_pos W c A B hA hB hW y).ne' hy).elim)

private theorem log_word_ratio (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y : Fin n → Y) (Q : Fin n → Y → ℝ)
    (hQ : ∀ t, 0 < Q t (y t)) :
    Real.log (W.blockLaw x₁ x₂ y / prodPMF Q y) =
      ∑ t, Real.log (W.transition (x₁ t,x₂ t) (y t) / Q t (y t)) := by
  rw [W.blockLaw_eq_prod, prodPMF, ← prod_div_distrib]
  exact Real.log_prod fun t _ => div_ne_zero (hW _ _).ne' (hQ t).ne'

/-- On correctly decoded pairs, the conditional mean of the sum density equals
the logarithmic message-size term plus the divergence of the successful output. -/
theorem success_sumDensity_identity (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hW : ∀ x y, 0 < W.transition x y) (hp : 0 < rectSuccess W c A B) :
    eventMean (retainedJoint W c A B) (retainedSuccess c A B) (rectDensitySum W c A B 1) =
      Real.log ((A.card : ℝ) * B.card * rectSuccess W c A B) + rectOutputDivergence W c A B := by
  have h := success_log_identity W c hA hB hp Prod.snd (fun _ _ e => e)
    (rectOutputReference W c A B) (rectOutputReference_pos W c A B hA hB hW) (s := 1) zero_lt_one
  simp only [one_mul,div_one] at h
  have hg (z : RectangleObservation A B Y n) : Real.log
      (W.blockLaw (c.enc₁ z.1.1.val) (c.enc₂ z.1.2.val) z.2 / rectOutputReference W c A B z.2) =
      rectDensitySum W c A B 1 z :=
    log_word_ratio W hW _ _ _ _ (fun t => positive_outputLaw W hW
      (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t) _)
  simpa only [hg,rectOutputDivergence,successOutputLaw] using h

/-- The user-1 counterpart, with the second message included in the readout. -/
theorem success_userDensity_identity (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hW : ∀ x y, 0 < W.transition x y) (hp : 0 < rectSuccess W c A B) :
    eventMean (retainedJoint W c A B) (retainedSuccess c A B) (rectDensitySum W c A B 0) =
      Real.log ((A.card : ℝ) * rectSuccess W c A B) + rectUserDivergence W c A B := by
  let v (z : RectangleObservation A B Y n) := (z.1.2,z.2)
  have hB' : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have h := success_log_identity W c hA hB hp v (fun _ _ e => congrArg (fun s : B × (Fin n → Y) => s.2) e)
    (rectUserReference W c A B) (userRef_pos W c A B hA hB hW) hB'
  have hden (z : RectangleObservation A B Y n) :
      (B.card : ℝ) * rectUserReference W c A B (v z) =
      prodPMF (fun t => outputGivenSecond W (rectInput₁ c A t) (c.enc₂ z.1.2.val t)) z.2 := by
    simp [rectUserReference,jointOf,uniformPMF,v,hB'.ne']
  have hg (z : RectangleObservation A B Y n) : Real.log
      (W.blockLaw (c.enc₁ z.1.1.val) (c.enc₂ z.1.2.val) z.2 /
        ((B.card : ℝ) * rectUserReference W c A B (v z))) = rectDensitySum W c A B 0 z := by
    rw [hden]
    exact log_word_ratio W hW _ _ _ _ (fun t => positive_outputGivenSecond W hW
      (rectInput₁_isPMF c A hA t) _ _)
  have hc : (A.card : ℝ) * B.card * rectSuccess W c A B / B.card =
      A.card * rectSuccess W c A B := by field_simp [hB'.ne']
  simpa only [hg,hc,v,rectUserDivergence,successSecondOutputLaw] using h

end
end DMMAC
