import DMMACProof.SmoothProductDivergence
import DMMACProof.MACSmoothedInformation
import DMMACProof.SuccessDivergence
import DMMACProof.DensityTransfer

/-! Smoothed product references for the actual retained code and successful output. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

def smoothedRectOutputReference (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) :
    (Fin n → Y) → ℝ :=
  prodPMF fun t => smoothOutputLaw W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂

def smoothedRectUserReference (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (s₁ : X₁ → ℝ) :
    B × (Fin n → Y) → ℝ :=
  jointOf (uniformPMF B) fun j => prodPMF fun t =>
    smoothOutputGivenSecond W n (rectInput₁ c A t) s₁ (c.enc₂ j.val t)

def smoothedRectOutputDivergence (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) : ℝ :=
  relEntropyReal (successOutputLaw W c A B) (smoothedRectOutputReference W c A B s₁ s₂)

def smoothedRectUserDivergence (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (s₁ : X₁ → ℝ) : ℝ :=
  relEntropyReal (successSecondOutputLaw W c A B) (smoothedRectUserReference W c A B s₁)

theorem successOutputLetter_dom (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) (t : Fin n) (y : Y) :
    InfoTheory.dist (successOutputLaw W c A B) (fun z => z t) y ≤
      outputLaw W (rectInput₁ c A t) (rectInput₂ c B t) y / rectSuccess W c A B := by
  let μ := retainedJoint W c A B
  let f (z : RectangleObservation A B Y n) := z.2 t
  let g (z : RectangleObservation A B Y n) := ((c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t),z.2 t)
  change InfoTheory.dist (InfoTheory.dist (successPosterior W c A B) Prod.snd) (fun z => z t) y ≤ _
  rw [← dist_comp_eq]
  have hq : outputLaw W (rectInput₁ c A t) (rectInput₂ c B t) y = InfoTheory.dist μ f y := by
    rw [outputLaw_eq_marginal,← retainedJoint_letter_dist W c A B t]
    exact (congrFun (dist_comp_eq μ g Prod.snd) y).symm
  rw [hq]
  change InfoTheory.dist (successPosterior W c A B) f y ≤ _
  unfold InfoTheory.dist
  rw [sum_div]
  have hμ := retainedJoint_isPMF W c hA hB
  apply sum_le_sum
  intro z _
  by_cases he : f z = y
  · rw [if_pos he,if_pos he]
    unfold successPosterior eventLaw
    rw [retainedJoint_eventMass]
    split_ifs
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (hμ.nonneg z) hp.le
  · simp [he]

theorem rectOutputReference_absCont (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) : AbsCont (successOutputLaw W c A B) (rectOutputReference W c A B) :=
  absCont_prodPMF_of_marginal_dom ((successPosterior_isPMF W c hA hB hp).dist Prod.snd) hp
    (successOutputLetter_dom W c A B hA hB hp)

theorem rectOutputDivergence_nonneg_support (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) : 0 ≤ rectOutputDivergence W c A B :=
  relEntropyReal_nonneg ((successPosterior_isPMF W c hA hB hp).dist Prod.snd)
    (rectOutputReference_isPMF W c A B hA hB) (rectOutputReference_absCont W c A B hA hB hp)

/-- Equation (Dn_smooth), including the justification for omitting null original
references. -/
theorem rectOutputDivergence_sub_smoothed_le (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hn : 2 ≤ n) (hp : 0 < rectSuccess W c A B)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) :
    rectOutputDivergence W c A B - smoothedRectOutputDivergence W c A B s₁ s₂ ≤
      1/(rectSuccess W c A B*(n:ℝ)) := by
  have h := relEntropyReal_prodPMF_smooth_sub_le
    ((successPosterior_isPMF W c hA hB hp).dist Prod.snd)
    (fun _ : Fin n => outputLaw_isPMF W hs₁ hs₂) hp (smoothingWeight_nonneg n)
    ((smoothingWeight_le_half hn).trans_lt (by norm_num)) (successOutputLetter_dom W c A B hA hB hp)
  change rectOutputDivergence W c A B - smoothedRectOutputDivergence W c A B s₁ s₂ ≤
    (Fintype.card (Fin n):ℝ)*smoothingWeight n/rectSuccess W c A B at h
  rw [Fintype.card_fin, mul_smoothingWeight (by omega : 0 < n)] at h
  exact h.trans_eq (by
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    field_simp [hp.ne',hn'.ne'] <;> ring)

end
end DMMAC

