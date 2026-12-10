import DMMACProof.RetainedObservation
import InfoTheoryLib.RelativeEntropy.InformationInequality

/-! The correctly decoded output determines the retained message pair. -/
namespace DMMAC

open InfoTheory Finset
open scoped BigOperators
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

def successPosterior (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) : RectangleObservation A B Y n → ℝ :=
  eventLaw (retainedJoint W c A B) (retainedSuccess c A B)

theorem successPosterior_isPMF (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) : IsPMF (successPosterior W c A B) :=
  eventLaw_isPMF (retainedJoint_isPMF W c hA hB) _ (by rwa [retainedJoint_eventMass])

/-- The mass of a successful triple of two messages and an output word. -/
theorem successPosterior_mass (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (z : RectangleObservation A B Y n)
    (hz : retainedSuccess c A B z) :
    successPosterior W c A B z = W.blockLaw (c.enc₁ z.1.1.val) (c.enc₂ z.1.2.val) z.2 /
      ((A.card : ℝ) * B.card * rectSuccess W c A B) := by
  unfold successPosterior eventLaw
  rw [ite_eq_left hz, retainedJoint_eventMass]
  simp [retainedJoint,jointOf,prodDist,uniformPMF,div_eq_mul_inv]
  ring

/-- A readout containing the output word has singleton fibers on the
successful triples. It may also contain the second retained message. -/
theorem successPosterior_readout {T : Type*} [Fintype T]
    (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
    (v : RectangleObservation A B Y n → T) (hv : ∀ x z, v x = v z → x.2 = z.2)
    (z : RectangleObservation A B Y n) (hz : retainedSuccess c A B z) :
    dist (successPosterior W c A B) v (v z) = successPosterior W c A B z := by
  classical
  unfold InfoTheory.dist
  rw [sum_eq_single z]
  · simp
  · intro x _ hne
    by_cases he : v x = v z
    · simp only [he, ↓reduceIte]
      have hx : ¬ retainedSuccess c A B x := by
        intro hs
        have hy := hv x z he
        have hm : (x.1.1.val,x.1.2.val) = (z.1.1.val,z.1.2.val) :=
          hs.symm.trans ((congrArg c.dec hy).trans hz)
        exact hne (Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hm))
          (Subtype.ext (congrArg Prod.snd hm))) hy)
      simp [successPosterior,eventLaw,hx]
    · simp [he]
  · simp

def successOutputLaw (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) : (Fin n → Y) → ℝ :=
  dist (successPosterior W c A B) Prod.snd

def successSecondOutputLaw (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) : B × (Fin n → Y) → ℝ :=
  dist (successPosterior W c A B) (fun z => (z.1.2,z.2))

/-- The output mass formula of Section III-A2 on a word decoded to this pair. -/
theorem successOutput_mass (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (z : RectangleObservation A B Y n)
    (hz : retainedSuccess c A B z) :
    successOutputLaw W c A B z.2 = W.blockLaw (c.enc₁ z.1.1.val) (c.enc₂ z.1.2.val) z.2 /
      ((A.card : ℝ) * B.card * rectSuccess W c A B) :=
  (successPosterior_readout W c Prod.snd (fun _ _ h => h) z hz).trans
    (successPosterior_mass W c z hz)

/-- Compute a log likelihood under success by projecting onto a readout that
retains the output word. The scale becomes the retained second-user size
for the reference on the second message and the output. -/
theorem success_log_identity {T : Type*} [Fintype T]
    (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hp : 0 < rectSuccess W c A B)
    (v : RectangleObservation A B Y n → T) (hv : ∀ x z, v x = v z → x.2 = z.2)
    (Q : T → ℝ) (hQ : ∀ t, 0 < Q t) {s : ℝ} (hs : 0 < s) :
    eventMean (retainedJoint W c A B) (retainedSuccess c A B)
      (fun z => Real.log (W.blockLaw (c.enc₁ z.1.1.val) (c.enc₂ z.1.2.val) z.2 / (s * Q (v z)))) =
    Real.log (((A.card : ℝ) * B.card * rectSuccess W c A B) / s) +
      relEntropyReal (dist (successPosterior W c A B) v) Q := by
  let μ := successPosterior W c A B
  let D : ℝ := (A.card : ℝ) * B.card * rectSuccess W c A B
  let g (z : RectangleObservation A B Y n) :=
    Real.log (W.blockLaw (c.enc₁ z.1.1.val) (c.enc₂ z.1.2.val) z.2 / (s * Q (v z)))
  have hpa : (0:ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hpb : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hD : 0 < D := mul_pos (mul_pos hpa hpb) hp
  have hμ : IsPMF μ := successPosterior_isPMF W c hA hB hp
  have he : relEntropyReal (dist μ v) Q = InfoTheory.expect μ (fun z => g z - Real.log (D / s)) := by
    unfold relEntropyReal
    rw [sum_dist_mul μ v (fun t => Real.log (dist μ v t / Q t))]
    unfold InfoTheory.expect
    apply sum_congr rfl
    intro z _
    by_cases hm : μ z = 0
    · simp [hm]
    have hz : retainedSuccess c A B z := by
      by_contra h
      apply hm
      simp [μ,successPosterior,eventLaw,h]
    have hmass := successPosterior_mass W c z hz
    have hpositive := lt_of_le_of_ne (hμ.nonneg z) (Ne.symm hm)
    change 0 < successPosterior W c A B z at hpositive
    rw [hmass] at hpositive
    have hW := (div_pos_iff_of_pos_right hD).mp hpositive
    have hproj : dist μ v (v z) = W.blockLaw (c.enc₁ z.1.1.val) (c.enc₂ z.1.2.val) z.2 / D :=
      (successPosterior_readout W c v hv z hz).trans hmass
    rw [hproj]
    dsimp only [g]
    rw [Real.log_div (div_pos hW hD).ne' (hQ _).ne', Real.log_div hW.ne' hD.ne',
      Real.log_div hW.ne' (mul_pos hs (hQ _)).ne', Real.log_mul hs.ne' (hQ _).ne',
      Real.log_div hD.ne' hs.ne']
    ring
  rw [expect_sub, expect_const hμ] at he
  rw [← expect_eventLaw]
  change InfoTheory.expect μ g = Real.log (D / s) + relEntropyReal (dist μ v) Q
  linarith

end
end DMMAC
