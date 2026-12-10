import DMMACProof.SmoothedSuccessDensity
import DMMACProof.MACSmoothedMean
import DMMACProof.DivergenceBound

/-! Finite retained-code divergence budget after smoothing the references. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
  (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
  {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ}

def smoothedRectWeightedDensitySum (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) (α : ℝ) (z : RectangleObservation A B Y n) : ℝ :=
  ∑ t, ((1-α)*smoothedRectDensity W c A B s₁ s₂ t z 0 +
    α*smoothedRectDensity W c A B s₁ s₂ t z 1)

private theorem smoothed_density_letter_mean (t : Fin n) (j : Fin 2) :
    expect (retainedJoint W c A B) (fun z => smoothedRectDensity W c A B s₁ s₂ t z j) =
      ∑ xy, macJoint (rectInput₁ c A t) (rectInput₂ c B t) W.transition xy *
        smoothInfoDensity W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ xy j := by
  let μ := retainedJoint W c A B
  let obs (z : RectangleObservation A B Y n) :=
    ((c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t),z.2 t)
  let g xy := smoothInfoDensity W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ xy j
  calc
    _ = ∑ z, μ z*g (obs z) := sum_congr rfl (fun _ _ => mul_comm _ _)
    _ = ∑ xy, InfoTheory.dist μ obs xy*g xy := (sum_dist_mul μ obs g).symm
    _ = _ := by
      change ∑ xy, InfoTheory.dist (retainedJoint W c A B) _ xy*g xy = _
      rw [retainedJoint_letter_dist W c A B t]

theorem smoothedRectWeightedDensity_mean_le (α : Set.Ioc (0:ℝ) 1)
    (hA : A.Nonempty) (hB : B.Nonempty) (hn : 2 ≤ n)
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) :
    expect (retainedJoint W c A B) (smoothedRectWeightedDensitySum W c A B s₁ s₂ α.1) ≤
      (∑ t, productObjective W α.1 (rectInput₁ c A t) (rectInput₂ c B t)) + 2/(n:ℝ) := by
  let q := -Real.log (1-smoothingWeight n)
  have hq : q ≤ 2*smoothingWeight n :=
    neg_log_one_sub_le (smoothingWeight_nonneg n) (smoothingWeight_le_half hn)
  have hnq : (n:ℝ)*q ≤ 2/(n:ℝ) := by
    calc
      _ ≤ (n:ℝ)*(2*smoothingWeight n) := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
      _ = 2*((n:ℝ)*smoothingWeight n) := by ring
      _ = _ := by rw [mul_smoothingWeight (by omega : 0 < n),mul_one_div]
  let I (t : Fin n) := productObjective W α.1 (rectInput₁ c A t) (rectInput₂ c B t)
  unfold smoothedRectWeightedDensitySum
  rw [expect_sum]
  calc
    _ ≤ ∑ t, (I t+q) := by
      apply sum_le_sum
      intro t _
      let p₁ := rectInput₁ c A t
      let p₂ := rectInput₂ c B t
      rw [expect_add,expect_const_mul,expect_const_mul,smoothed_density_letter_mean,
        smoothed_density_letter_mean]
      have h₀ := (smoothInfoDensity_mean_bias W hn (rectInput₁_isPMF c A hA t)
        (rectInput₂_isPMF c B hB t) hs₁ hs₂ 0).2
      have h₁ := (smoothInfoDensity_mean_bias W hn (rectInput₁_isPMF c A hA t)
        (rectInput₂_isPMF c B hB t) hs₁ hs₂ 1).2
      change (∑ xy, macJoint p₁ p₂ W.transition xy * smoothInfoDensity W n p₁ s₁ p₂ s₂ xy 0) -
        macInfo₁ p₁ p₂ W.transition ≤ q at h₀
      change (∑ xy, macJoint p₁ p₂ W.transition xy * smoothInfoDensity W n p₁ s₁ p₂ s₂ xy 1) -
        macInfo₁₂ p₁ p₂ W.transition ≤ q at h₁
      have h := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr α.2.2))
        (mul_le_mul_of_nonneg_left h₁ α.2.1.le)
      dsimp [I,productObjective]
      linarith only [h]
    _ = (∑ t, I t)+(n:ℝ)*q := by
      simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := add_le_add le_rfl hnq

theorem smoothedRectDensityTransfer (α : Set.Ioc (0:ℝ) 1) (hn : 3 ≤ n)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) (ht : rectProductTestBound W c A B (rectEta n))
    {L : ℝ} (hL : 0 < L)
    (hbound : ∀ t (z : (X₁ × X₂) × Y) j,
      |smoothInfoDensity W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ z j| ≤ L) :
    |eventMean (retainedJoint W c A B) (retainedSuccess c A B)
        (smoothedRectWeightedDensitySum W c A B s₁ s₂ α.1) -
      expect (retainedJoint W c A B) (smoothedRectWeightedDensitySum W c A B s₁ s₂ α.1)| ≤
      L * ((4*(Fintype.card X₂:ℝ)+1)/rectSuccess W c A B*rectDelta n) := by
  let F (t : Fin n) (i : A) (x : X₂) (y : Y) :=
    let D := smoothInfoDensity W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ ((c.enc₁ i.val t,x),y)
    (1-α.1)*D 0 + α.1*D 1
  have hscaled (t : Fin n) (i : A) (x : X₂) (y : Y) : |F t i x y/L| ≤ 1 := by
    let D := smoothInfoDensity W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ ((c.enc₁ i.val t,x),y)
    have h₀ := hbound t ((c.enc₁ i.val t,x),y) 0
    have h₁ := hbound t ((c.enc₁ i.val t,x),y) 1
    rw [abs_div,abs_of_pos hL,div_le_one hL]
    calc
      |F t i x y| ≤ |(1-α.1)*D 0|+|α.1*D 1| := abs_add_le _ _
      _ ≤ (1-α.1)*L+α.1*L := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr α.2.2),abs_of_nonneg α.2.1.le]
        exact add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr α.2.2))
          (mul_le_mul_of_nonneg_left h₁ α.2.1.le)
      _ = L := by ring
  have h := transfer_first W c hn hA hB hp ht (fun t i x y => F t i x y/L) hscaled
  have heq : (fun z : RectangleObservation A B Y n => ∑ t, F t z.1.1 (c.enc₂ z.1.2.val t) (z.2 t)/L) =
      fun z => L⁻¹*smoothedRectWeightedDensitySum W c A B s₁ s₂ α.1 z := by
    funext z
    rw [← sum_div,div_eq_inv_mul]
    rfl
  dsimp only at h
  rw [heq,← expect_eventLaw,expect_const_mul,expect_const_mul,expect_eventLaw,← mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr hL),← div_eq_inv_mul,div_le_iff₀ hL] at h
  exact h.trans_eq (mul_comm _ _)

private theorem smoothedSuccess_weightedDensity_identity (α : ℝ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hn : 0 < n) (hp : 0 < rectSuccess W c A B)
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) :
    eventMean (retainedJoint W c A B) (retainedSuccess c A B)
      (smoothedRectWeightedDensitySum W c A B s₁ s₂ α) =
    weightedLogSize α A.card B.card + Real.log (rectSuccess W c A B) +
      α*smoothedRectOutputDivergence W c A B s₁ s₂ +
      (1-α)*smoothedRectUserDivergence W c A B s₁ := by
  have he : smoothedRectWeightedDensitySum W c A B s₁ s₂ α = fun z =>
      (1-α)*smoothedRectDensitySum W c A B s₁ s₂ 0 z +
        α*smoothedRectDensitySum W c A B s₁ s₂ 1 z := by
    funext z
    simp only [smoothedRectWeightedDensitySum,smoothedRectDensitySum,sum_add_distrib,mul_sum]
  rw [he,← expect_eventLaw,expect_add,expect_const_mul,expect_const_mul,expect_eventLaw,expect_eventLaw,
    smoothedSuccess_userDensity_identity W c hA hB hn hp hs₁ hs₂ hf₁ hf₂,
    smoothedSuccess_sumDensity_identity W c hA hB hn hp hs₁ hs₂ hf₁ hf₂]
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hb : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  rw [Real.log_mul ha hp.ne',Real.log_mul (mul_ne_zero ha hb) hp.ne',Real.log_mul ha hb]
  unfold weightedLogSize
  ring

/-- Lemma 2's finite budget with the smoothed densities. The divergence on
the left is still the one to the original, unsmoothed product output law. -/
theorem rect_smoothed_divergence_budget (α : Set.Ioc (0:ℝ) 1) (hn : 3 ≤ n)
    (hA : A.Nonempty) (hB : B.Nonempty) (hp : 0 < rectSuccess W c A B)
    (ht : rectProductTestBound W c A B (rectEta n))
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x)
    {L : ℝ} (hL : 0 < L)
    (hbound : ∀ t (z : (X₁ × X₂) × Y) j,
      |smoothInfoDensity W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ z j| ≤ L) :
    α.1*rectOutputDivergence W c A B + rectDeficit W α c A B ≤
      (n:ℝ)*weightedCapacity W α - weightedLogSize α.1 A.card B.card -
        Real.log (rectSuccess W c A B) +
        L*((4*(Fintype.card X₂:ℝ)+1)/rectSuccess W c A B*rectDelta n) +
        2/(n:ℝ) + α.1/(rectSuccess W c A B*(n:ℝ)) := by
  have h := (abs_le.mp (smoothedRectDensityTransfer W c α hn hA hB hp ht hL hbound)).2
  rw [smoothedSuccess_weightedDensity_identity W c α.1 hA hB (by omega) hp hs₁ hs₂ hf₁ hf₂] at h
  have hm := smoothedRectWeightedDensity_mean_le W c α hA hB (by omega) hs₁ hs₂
  have hq := mul_nonneg (sub_nonneg.mpr α.2.2) (smoothedSuccess_userDivergence_nonneg W c hA hB
    (by omega) hp hs₁ hs₂ hf₁ hf₂)
  have hd := mul_le_mul_of_nonneg_left (rectOutputDivergence_sub_smoothed_le W c A B hA hB
    (by omega) hp hs₁ hs₂) α.2.1.le
  rw [mul_sub,mul_one_div] at hd
  rw [rectDeficit,sum_sub_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [h,hm,hq,hd]

end
end DMMAC

