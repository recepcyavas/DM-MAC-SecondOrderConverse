import DMMACProof.SubmissionAdderSmoothing
import DMMACProof.SmoothedDivergenceBudget
import DMMACProof.GeneralizedAdderStructure
import DMMACProof.UniformRectangle
import DMMACProof.SubmissionCodingLiterature

/-! Section V of v9.0.4: fixed-floor densities and the actual retained
codebook. The one-letter and block comparisons allow zeros in the channel. -/
namespace DMMAC.Submission
open InfoTheory Real Filter Topology Asymptotics
open Finset hiding expect
noncomputable section
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

def floorOutput (W : Channel X₁ X₂ Y) (θ : ℝ) (p u : X₁ → ℝ) (q v : X₂ → ℝ) :=
  floorPMF θ (outputLaw W p q) (outputLaw W u v)

def floorConditional (W : Channel X₁ X₂ Y) (θ : ℝ) (p u : X₁ → ℝ) (b : X₂) :=
  floorPMF θ (outputGivenSecond W p b) (outputGivenSecond W u b)

def floorInfoDensity (W : Channel X₁ X₂ Y) (θ : ℝ) (p u : X₁ → ℝ) (q v : X₂ → ℝ)
    (z : (X₁ × X₂) × Y) : Fin 2 → ℝ :=
  ![log (W.transition z.1 z.2/floorConditional W θ p u z.1.2 z.2),
    log (W.transition z.1 z.2/floorOutput W θ p u q v z.2)]

/-- The single constant is independent of both input laws, the retained
messages, the coordinate t and the blocklength. Unsupported triples have
zero density because Real.log 0 = 0. -/
theorem floor_density_bounded (W : Channel X₁ X₂ Y) {θ : ℝ} (hθ : 0 < θ)
    {u : X₁ → ℝ} {v : X₂ → ℝ} (hu : IsPMF u) (hv : IsPMF v)
    (hu' : FullSupport u) (hv' : FullSupport v) :
    ∃ L : ℝ, 0 < L ∧ ∀ p q, IsPMF p → IsPMF q → ∀ z i, |floorInfoDensity W θ p u q v z i| ≤ L := by
  obtain ⟨w,hw,_,hwmin⟩ := channel_pos_lower W
  obtain ⟨a,ha,_,hmin⟩ := fullSupport_pos_lower hu' hu.le_one
  obtain ⟨b,hb,_,hmin'⟩ := fullSupport_pos_lower hv' hv.le_one
  let low := θ*(a*b*w)/(1+θ)
  have hlo : 0 < low := by dsimp [low]; positivity
  let L := 1+|log w|+|log low|
  have hL : 0<L := by dsimp [L]; positivity
  refine ⟨L,hL,?_⟩
  intro p q hp hq z i
  by_cases hn : 0<W.transition z.1 z.2
  · have href := (mul_le_mul_of_nonneg_right
        (mul_le_mul (hmin z.1.1) (hmin' z.1.2) hb.le (hu.nonneg _)) hw.le)
    have hm : a*b*w ≤ u z.1.1*v z.1.2*W.transition z.1 z.2 := href.trans
      (mul_le_mul_of_nonneg_left (hwmin _ _ hn) (mul_nonneg (hu.nonneg _) (hv.nonneg _)))
    have hbound {r s : Y → ℝ} (hr : IsPMF r) (hs : IsPMF s) (H : a*b*w ≤ s z.2) :
        |log (W.transition z.1 z.2/floorPMF θ r s z.2)| ≤ L := by
      have hqmin : low ≤ floorPMF θ r s z.2 := (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left H hθ.le) (by linarith)).trans (floorPMF_ge hθ.le hr hs _).2
      have hqpos := hlo.trans_le hqmin
      rw [log_div hn.ne' hqpos.ne']
      have h1 := log_le_log hw (hwmin _ _ hn)
      have h2 := log_le_log hlo hqmin
      have h3 := log_nonpos hn.le ((W.stochastic _).le_one z.2)
      have h4 := log_nonpos hqpos.le ((floorPMF_isPMF hθ.le hr hs).le_one z.2)
      dsimp [L]
      exact abs_le.mpr ⟨by linarith [neg_le_abs (log w),abs_nonneg (log low)],
        by linarith [neg_le_abs (log low),abs_nonneg (log w)]⟩
    fin_cases i
    · exact hbound (outputGivenSecond_isChannel W hp _) (outputGivenSecond_isChannel W hu _)
        ((hm.trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (hu.nonneg _) (hv.le_one _)) hn.le)).trans (referenceUser_ge_transition W hu _ _))
    · exact hbound (outputLaw_isPMF W hp hq) (outputLaw_isPMF W hu hv)
        (hm.trans (referenceOutput_ge_transition W hu hv _ _))
  · have hh := (le_of_not_gt hn).antisymm ((W.stochastic _).nonneg z.2)
    fin_cases i <;> simpa [floorInfoDensity,hh] using hL.le

/-- On a common input neighborhood all score coordinates coincide exactly
with the original information densities, for every permitted fixed floor. -/
theorem floor_density_near (W : Channel X₁ X₂ Y) {u : X₁ → ℝ} {v : X₂ → ℝ}
    (hu : IsPMF u) (hv : IsPMF v) (hu' : FullSupport u) (hv' : FullSupport v) :
    ∃ r : ℝ, 0 < r ∧ ∀ p q, IsPMF p → IsPMF q →
      pmfL2Distance p u+pmfL2Distance q v ≤ r → ∀ θ : ℝ, θ ≤ 1/2 →
      ∀ z, floorInfoDensity W θ p u q v z = infoDensity W p q z := by
  obtain ⟨r,hr,hnear⟩ := floorPMF_near W hu hv hu' hv'
  refine ⟨r,hr,?_⟩
  intro p q hp hq hd θ hθ z
  obtain ⟨h1,h0⟩ := hnear hp hq hd θ hθ
  simp only [floorInfoDensity,floorOutput,floorConditional,infoDensity,h1,h0]

private theorem floor_pos_of_original {T : Type*} [Fintype T] {r s : T → ℝ}
    (hr : IsPMF r) (hs : IsPMF s) {θ : ℝ} (hθ : 0 ≤ θ) {y : T} (h : 0 < r y) :
    0 < floorPMF θ r s y := (div_pos h (by linarith)).trans_le (floorPMF_ge hθ hr hs y).1

private theorem weighted_log_difference {m w q f : ℝ}
    (hm : 0 ≤ m) (h : 0 < m → 0 < w ∧ 0 < q ∧ 0 < f) :
    m*(log (w/f)-log (w/q)) = m*log (q/f) := by
  by_cases hz : m=0
  · simp [hz]
  · obtain ⟨hw,hq,hf⟩ := h (lt_of_le_of_ne hm (Ne.symm hz))
    rw [log_div hw.ne' hf.ne',log_div hw.ne' hq.ne',log_div hq.ne' hf.ne']
    ring


variable (W : Channel X₁ X₂ Y) {θ : ℝ} {p₁ s₁ : X₁ → ℝ} {p₂ s₂ : X₂ → ℝ}

private theorem user_log_bias_identity (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂) (hs₁ : IsPMF s₁)
    (hθ : 0 ≤ θ) :
    (∑ z, macJoint p₁ p₂ W.transition z * floorInfoDensity W θ p₁ s₁ p₂ s₂ z 0) -
      macInfo₁ p₁ p₂ W.transition =
      ∑ b, p₂ b * relEntropyReal (outputGivenSecond W p₁ b) (floorConditional W θ p₁ s₁ b) := by
  let μ := macJoint p₁ p₂ W.transition
  let Q := outputGivenSecond W p₁
  let S := floorConditional W θ p₁ s₁
  let g := fun b y => Real.log (Q b y/S b y)
  have hμ := macJoint_isPMF hp₁ hp₂ W.stochastic
  rw [← mean_infoDensity_zero W hp₁ hp₂,← sum_sub_distrib]
  calc
    _ = ∑ z : (X₁ × X₂) × Y, μ z*g z.1.2 z.2 := by
      apply sum_congr rfl
      intro z _
      rw [← mul_sub]
      apply weighted_log_difference (hμ.nonneg z)
      intro hz
      have h := infoDensity_support W hp₁ hp₂ z hz
      exact ⟨h.1,h.2.1,floor_pos_of_original (outputGivenSecond_isChannel W hp₁ _) (outputGivenSecond_isChannel W hs₁ _) hθ h.2.1⟩
    _ = ∑ b, ∑ y, ∑ a, μ ((a,b),y)*g b y := by
      simp only [Fintype.sum_prod_type]
      calc
        _ = ∑ b, ∑ a, ∑ y, μ ((a,b),y)*g b y := sum_comm
        _ = _ := sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      apply sum_congr rfl
      intro b _
      rw [relEntropyReal,mul_sum]
      apply sum_congr rfl
      intro y _
      rw [← sum_mul,show (∑ a, μ ((a,b),y)) = p₂ b*Q b y from outputGivenSecond_joint W p₁ p₂ b y]
      unfold g Q S
      ring

private theorem sum_log_bias_identity (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂)
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (hθ : 0 ≤ θ) :
    (∑ z, macJoint p₁ p₂ W.transition z * floorInfoDensity W θ p₁ s₁ p₂ s₂ z 1) -
      macInfo₁₂ p₁ p₂ W.transition =
      relEntropyReal (outputLaw W p₁ p₂) (floorOutput W θ p₁ s₁ p₂ s₂) := by
  let μ := macJoint p₁ p₂ W.transition
  let Q := outputLaw W p₁ p₂
  let S := floorOutput W θ p₁ s₁ p₂ s₂
  let g := fun y => Real.log (Q y/S y)
  have hμ := macJoint_isPMF hp₁ hp₂ W.stochastic
  rw [← mean_infoDensity_one W hp₁ hp₂,← sum_sub_distrib]
  calc
    _ = ∑ z : (X₁ × X₂) × Y, μ z*g z.2 := by
      apply sum_congr rfl
      intro z _
      rw [← mul_sub]
      apply weighted_log_difference (hμ.nonneg z)
      intro hz
      have h := infoDensity_support W hp₁ hp₂ z hz
      exact ⟨h.1,h.2.2,floor_pos_of_original (outputLaw_isPMF W hp₁ hp₂) (outputLaw_isPMF W hs₁ hs₂) hθ h.2.2⟩
    _ = ∑ y, InfoTheory.dist μ Prod.snd y * g y := (sum_dist_mul μ Prod.snd g).symm
    _ = _ := by
      rw [show InfoTheory.dist μ Prod.snd = Q from (outputLaw_eq_marginal W p₁ p₂).symm]
      rfl


/-- The fixed choice furnished by `exists_floor_half_deficit`. -/
def FloorHalfDeficit (α : Set.Ioc (0:ℝ) 1) (u : X₁ → ℝ) (v : X₂ → ℝ) (θ : ℝ) : Prop :=
  ∀ p q, IsPMF p → IsPMF q →
    let d := (weightedCapacity W α-productObjective W α.1 p q)/2
    relEntropyReal (outputLaw W p q) (floorOutput W θ p u q v) ≤ d ∧
    ∀ b, relEntropyReal (outputGivenSecond W p b) (floorConditional W θ p u b) ≤ d

theorem floor_weighted_mean_le (α : Set.Ioc (0:ℝ) 1) (hθ : 0 ≤ θ)
    (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂) (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hf : FloorHalfDeficit W α s₁ s₂ θ) :
    let m (j : Fin 2) := ∑ z, macJoint p₁ p₂ W.transition z * floorInfoDensity W θ p₁ s₁ p₂ s₂ z j
    (1-α.1)*m 0+α.1*m 1 ≤ weightedCapacity W α -
      (weightedCapacity W α-productObjective W α.1 p₁ p₂)/2 := by
  dsimp only
  let d := (weightedCapacity W α-productObjective W α.1 p₁ p₂)/2
  obtain ⟨h1,h0⟩ := hf p₁ p₂ hp₁ hp₂
  have hi := user_log_bias_identity W (s₂ := s₂) hp₁ hp₂ hs₁ hθ
  have hj := sum_log_bias_identity W hp₁ hp₂ hs₁ hs₂ hθ
  have hu : (∑ b, p₂ b * relEntropyReal (outputGivenSecond W p₁ b) (floorConditional W θ p₁ s₁ b)) ≤ d := by
    calc
      _ ≤ ∑ b, p₂ b*d := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h0 b) (hp₂.nonneg b)
      _ = _ := by rw [← sum_mul,hp₂.sum_eq_one,one_mul]
  have h := add_le_add (mul_le_mul_of_nonneg_left (hi.le.trans hu) (sub_nonneg.mpr α.2.2))
    (mul_le_mul_of_nonneg_left (hj.le.trans h1) α.2.1.le)
  dsimp only [d,productObjective] at h ⊢
  linarith only [h]

variable {n M₁ M₂ : ℕ} (c : Code X₁ X₂ Y n M₁ M₂)
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
def floorRectOutputReference (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) (θ : ℝ)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) :
    (Fin n → Y) → ℝ :=
  prodPMF fun t => floorOutput W θ (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂

def floorRectUserReference (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) (θ : ℝ)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (s₁ : X₁ → ℝ) :
    B × (Fin n → Y) → ℝ :=
  jointOf (uniformPMF B) fun j => prodPMF fun t =>
    floorConditional W θ (rectInput₁ c A t) s₁ (c.enc₂ j.val t)

def floorRectOutputDivergence (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) (θ : ℝ)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) : ℝ :=
  relEntropyReal (successOutputLaw W c A B) (floorRectOutputReference W c θ A B s₁ s₂)

def floorRectUserDivergence (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) (θ : ℝ)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (s₁ : X₁ → ℝ) : ℝ :=
  relEntropyReal (successSecondOutputLaw W c A B) (floorRectUserReference W c θ A B s₁)

def floorRectDensity (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) (θ : ℝ)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ)
    (t : Fin n) (z : RectangleObservation A B Y n) (j : Fin 2) : ℝ :=
  floorInfoDensity W θ (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂
    ((c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t),z.2 t) j

def floorRectDensitySum (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂) (θ : ℝ)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ)
    (j : Fin 2) (z : RectangleObservation A B Y n) : ℝ :=
  ∑ t, floorRectDensity W c θ A B s₁ s₂ t z j

def floorRectWeightedDensitySum (θ : ℝ) (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) (α : ℝ) (z : RectangleObservation A B Y n) : ℝ :=
  ∑ t, ((1-α)*floorRectDensity W c θ A B s₁ s₂ t z 0 +
    α*floorRectDensity W c θ A B s₁ s₂ t z 1)

private theorem floor_density_letter_mean (t : Fin n) (j : Fin 2) :
    expect (retainedJoint W c A B) (fun z => floorRectDensity W c θ A B s₁ s₂ t z j) =
      ∑ xy, macJoint (rectInput₁ c A t) (rectInput₂ c B t) W.transition xy *
        floorInfoDensity W θ (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ xy j := by
  let μ := retainedJoint W c A B
  let obs (z : RectangleObservation A B Y n) :=
    ((c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t),z.2 t)
  let g xy := floorInfoDensity W θ (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ xy j
  calc
    _ = ∑ z, μ z*g (obs z) := sum_congr rfl (fun _ _ => mul_comm _ _)
    _ = ∑ xy, InfoTheory.dist μ obs xy*g xy := (sum_dist_mul μ obs g).symm
    _ = _ := by
      change ∑ xy, InfoTheory.dist (retainedJoint W c A B) _ xy*g xy = _
      rw [retainedJoint_letter_dist W c A B t]


/-- The retained product-message law has the advertised half-deficit
margin after the floor is applied to both references. -/
theorem floor_retained_mean (α : Set.Ioc (0:ℝ) 1) (hθ : 0 ≤ θ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hf : FloorHalfDeficit W α s₁ s₂ θ) :
    expect (retainedJoint W c A B) (floorRectWeightedDensitySum W c θ A B s₁ s₂ α.1) ≤
      (n:ℝ)*weightedCapacity W α-rectDeficit W α c A B/2 := by
  unfold floorRectWeightedDensitySum
  rw [expect_sum]
  calc
    _ ≤ ∑ t : Fin n, (weightedCapacity W α-
          (weightedCapacity W α-productObjective W α.1 (rectInput₁ c A t) (rectInput₂ c B t))/2) := by
      apply sum_le_sum
      intro t _
      rw [expect_add,expect_const_mul,expect_const_mul,floor_density_letter_mean,floor_density_letter_mean]
      exact floor_weighted_mean_le W α hθ (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t) hs₁ hs₂ hf
    _ = _ := by simp only [rectDeficit,sum_sub_distrib,← sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem floorRectDensityTransfer (α : Set.Ioc (0:ℝ) 1) (hn : 3 ≤ n)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) (ht : rectProductTestBound W c A B (rectEta n))
    {L : ℝ} (hL : 0 < L)
    (hbound : ∀ t (z : (X₁ × X₂) × Y) j,
      |floorInfoDensity W θ (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ z j| ≤ L) :
    |eventMean (retainedJoint W c A B) (retainedSuccess c A B)
        (floorRectWeightedDensitySum W c θ A B s₁ s₂ α.1) -
      expect (retainedJoint W c A B) (floorRectWeightedDensitySum W c θ A B s₁ s₂ α.1)| ≤
      L * ((4*(Fintype.card X₂:ℝ)+1)/rectSuccess W c A B*rectDelta n) := by
  let F (t : Fin n) (i : A) (x : X₂) (y : Y) :=
    let D := floorInfoDensity W θ (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ ((c.enc₁ i.val t,x),y)
    (1-α.1)*D 0 + α.1*D 1
  have hscaled (t : Fin n) (i : A) (x : X₂) (y : Y) : |F t i x y/L| ≤ 1 := by
    let D := floorInfoDensity W θ (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ ((c.enc₁ i.val t,x),y)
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
      fun z => L⁻¹*floorRectWeightedDensitySum W c θ A B s₁ s₂ α.1 z := by
    funext z
    rw [← sum_div,div_eq_inv_mul]
    rfl
  dsimp only at h
  rw [heq,← expect_eventLaw,expect_const_mul,expect_const_mul,expect_eventLaw,← mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr hL),← div_eq_inv_mul,div_le_iff₀ hL] at h
  exact h.trans_eq (mul_comm _ _)


private theorem supported_log_word_ratio (W : Channel X₁ X₂ Y)
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y : Fin n → Y) (Q : Fin n → Y → ℝ)
    (hW : ∀ t, 0 < W.transition (x₁ t,x₂ t) (y t)) (hQ : ∀ t, 0 < Q t (y t)) :
    Real.log (W.blockLaw x₁ x₂ y / prodPMF Q y) =
      ∑ t, Real.log (W.transition (x₁ t,x₂ t) (y t) / Q t (y t)) := by
  rw [W.blockLaw_eq_prod,prodPMF,← prod_div_distrib]
  exact Real.log_prod (fun t _ => div_ne_zero (hW t).ne' (hQ t).ne')

private theorem absCont_dist_from_support {Ω T : Type*} [Fintype Ω] [Fintype T]
    {μ : Ω → ℝ} (hμ : IsPMF μ) (v : Ω → T) (Q : T → ℝ)
    (hQ : ∀ z, 0 < μ z → 0 < Q (v z)) : AbsCont (InfoTheory.dist μ v) Q := by
  intro t ht
  unfold InfoTheory.dist
  apply sum_eq_zero
  intro z _
  by_cases hz : v z = t
  · rw [ite_eq_left hz]
    exact le_antisymm (le_of_not_gt (fun h => (hQ z h).ne' (hz.symm ▸ ht))) (hμ.nonneg z)
  · simp [hz]


private theorem floor_success_output_pos (hA : A.Nonempty) (hB : B.Nonempty)
    (hθ : 0 < θ) (hp : 0 < rectSuccess W c A B)
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x)
    (z : RectangleObservation A B Y n) (hz : 0 < successPosterior W c A B z) (t : Fin n) :
    0 < floorOutput W θ (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ (z.2 t) := by
  let x := (c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t)
  have hs := (mul_pos (mul_pos (hf₁ x.1) (hf₂ x.2)) (successful_letter_positive W c hA hB hp z hz t)).trans_le
    (referenceOutput_ge_transition W hs₁ hs₂ x (z.2 t))
  exact (div_pos (mul_pos hθ hs) (by linarith)).trans_le (floorPMF_ge hθ.le
    (outputLaw_isPMF W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)) (outputLaw_isPMF W hs₁ hs₂) _).2

private theorem floor_success_user_pos (hA : A.Nonempty) (hθ : 0 < θ)
    (hB : B.Nonempty) (hp : 0 < rectSuccess W c A B)
    (hs₁ : IsPMF s₁) (hf₁ : ∀ x, 0 < s₁ x)
    (z : RectangleObservation A B Y n) (hz : 0 < successPosterior W c A B z) (t : Fin n) :
    0 < floorConditional W θ (rectInput₁ c A t) s₁ (c.enc₂ z.1.2.val t) (z.2 t) := by
  let x := (c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t)
  have hs := (mul_pos (hf₁ x.1) (successful_letter_positive W c hA hB hp z hz t)).trans_le
    (referenceUser_ge_transition W hs₁ x (z.2 t))
  exact (div_pos (mul_pos hθ hs) (by linarith)).trans_le (floorPMF_ge hθ.le
    (outputGivenSecond_isChannel W (rectInput₁_isPMF c A hA t) _) (outputGivenSecond_isChannel W hs₁ _) _).2
theorem floorSuccess_sumDensity_identity (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (hθ : 0 < θ) (hp : 0 < rectSuccess W c A B)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) :
    eventMean (retainedJoint W c A B) (retainedSuccess c A B) (floorRectDensitySum W c θ A B s₁ s₂ 1) =
      Real.log ((A.card : ℝ)*B.card*rectSuccess W c A B) +
        floorRectOutputDivergence W c θ A B s₁ s₂ := by
  let Q := fun t => floorOutput W θ (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂
  have hpos z hz t := floor_success_output_pos W c hA hB hθ hp hs₁ hs₂ hf₁ hf₂ z hz t
  have h := success_log_identity_support W c hA hB hp Prod.snd (fun _ _ e => e)
    (prodPMF Q) (fun z hz => prod_pos (fun t _ => hpos z hz t)) (s := 1) zero_lt_one
  simp only [one_mul,div_one] at h
  refine (successEventMean_congr_support W c hA hB hp ?_).trans h
  intro z hz
  exact (supported_log_word_ratio W _ _ _ Q (successful_letter_positive W c hA hB hp z hz)
    (hpos z hz)).symm

theorem floorSuccess_userDensity_identity (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (hθ : 0 < θ) (hp : 0 < rectSuccess W c A B)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs₁ : IsPMF s₁)
    (hf₁ : ∀ x, 0 < s₁ x) :
    eventMean (retainedJoint W c A B) (retainedSuccess c A B) (floorRectDensitySum W c θ A B s₁ s₂ 0) =
      Real.log ((A.card : ℝ)*rectSuccess W c A B) + floorRectUserDivergence W c θ A B s₁ := by
  let v (z : RectangleObservation A B Y n) := (z.1.2,z.2)
  let Q (j : B) := fun t => floorConditional W θ (rectInput₁ c A t) s₁ (c.enc₂ j.val t)
  have hB' : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hpos z hz t := floor_success_user_pos W c hA hθ hB hp hs₁ hf₁ z hz t
  have hden (z : RectangleObservation A B Y n) :
      (B.card : ℝ)*floorRectUserReference W c θ A B s₁ (v z) = prodPMF (Q z.1.2) z.2 := by
    simp [floorRectUserReference,jointOf,uniformPMF,v,Q,hB'.ne']
  have hRef z (hz : 0 < successPosterior W c A B z) :
      0 < floorRectUserReference W c θ A B s₁ (v z) := by
    apply (mul_pos_iff_of_pos_left hB').1
    rw [hden]
    exact prod_pos fun t _ => hpos z hz t
  have h := success_log_identity_support W c hA hB hp v
    (fun _ _ e => congrArg (Prod.snd : B × (Fin n → Y) → Fin n → Y) e)
    (floorRectUserReference W c θ A B s₁) hRef hB'
  have hc : (A.card : ℝ)*B.card*rectSuccess W c A B/B.card =
      A.card*rectSuccess W c A B := by field_simp [hB'.ne']
  rw [hc] at h
  refine (successEventMean_congr_support W c hA hB hp ?_).trans h
  intro z hz
  rw [hden]
  exact (supported_log_word_ratio W _ _ _ (Q z.1.2) (successful_letter_positive W c hA hB hp z hz)
    (hpos z hz)).symm

theorem floorSuccess_userDivergence_nonneg (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (hθ : 0 < θ) (hp : 0 < rectSuccess W c A B)
    {s₁ : X₁ → ℝ} (hs₁ : IsPMF s₁)
    (hf₁ : ∀ x, 0 < s₁ x) :
    0 ≤ floorRectUserDivergence W c θ A B s₁ := by
  let v (z : RectangleObservation A B Y n) := (z.1.2,z.2)
  let : Nonempty B := hB.coe_sort
  have hμ := successPosterior_isPMF W c hA hB hp
  have hB' : (0:ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hpos z hz t := floor_success_user_pos W c hA hθ hB hp hs₁ hf₁ z hz t
  apply relEntropyReal_nonneg (hμ.dist v)
    (jointOf_isPMF uniformPMF_isPMF (fun j => prodPMF_isPMF fun t =>
      floorPMF_isPMF hθ.le (outputGivenSecond_isChannel W (rectInput₁_isPMF c A hA t) _) (outputGivenSecond_isChannel W hs₁ _)))
  exact absCont_dist_from_support hμ v _ (fun z hz => mul_pos
    (by simpa [uniformPMF] using inv_pos.mpr hB')
    (prod_pos (fun t _ => hpos z hz t)))
private theorem floorSuccess_weightedDensity_identity (α : ℝ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hθ : 0 < θ) (hp : 0 < rectSuccess W c A B)
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) :
    eventMean (retainedJoint W c A B) (retainedSuccess c A B)
      (floorRectWeightedDensitySum W c θ A B s₁ s₂ α) =
    weightedLogSize α A.card B.card + Real.log (rectSuccess W c A B) +
      α*floorRectOutputDivergence W c θ A B s₁ s₂ +
      (1-α)*floorRectUserDivergence W c θ A B s₁ := by
  have he : floorRectWeightedDensitySum W c θ A B s₁ s₂ α = fun z =>
      (1-α)*floorRectDensitySum W c θ A B s₁ s₂ 0 z +
        α*floorRectDensitySum W c θ A B s₁ s₂ 1 z := by
    funext z
    simp only [floorRectWeightedDensitySum,floorRectDensitySum,sum_add_distrib,mul_sum]
  rw [he,← expect_eventLaw,expect_add,expect_const_mul,expect_const_mul,expect_eventLaw,expect_eventLaw,
    floorSuccess_userDensity_identity W c (s₂ := s₂) hA hB hθ hp hs₁ hf₁,
    floorSuccess_sumDensity_identity W c hA hB hθ hp hs₁ hs₂ hf₁ hf₂]
  have ha : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hb : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  rw [Real.log_mul ha hp.ne',Real.log_mul (mul_ne_zero ha hb) hp.ne',Real.log_mul ha hb]
  unfold weightedLogSize
  ring


/-- Finite retained-code budget corresponding to (Dn_check). The testing
references are the product of the normalized maxima at the actual retained
letter marginals. The transfer contribution has a blocklength-independent multiplier. -/
theorem floor_retained_divergence_budget (α : Set.Ioc (0:ℝ) 1) (hn : 3 ≤ n)
    (hA : A.Nonempty) (hB : B.Nonempty) (hp : 0 < rectSuccess W c A B)
    (ht : rectProductTestBound W c A B (rectEta n)) (hθ : 0 < θ)
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (hf₁ : FullSupport s₁) (hf₂ : FullSupport s₂)
    (hf : FloorHalfDeficit W α s₁ s₂ θ) {L : ℝ} (hL : 0 < L)
    (hb : ∀ t (z : (X₁ × X₂) × Y) j,
      |floorInfoDensity W θ (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ z j| ≤ L) :
    α.1*floorRectOutputDivergence W c θ A B s₁ s₂ + rectDeficit W α c A B/2 ≤
      (n:ℝ)*weightedCapacity W α - weightedLogSize α.1 A.card B.card -
        Real.log (rectSuccess W c A B) + L*((4*(Fintype.card X₂:ℝ)+1)/rectSuccess W c A B*rectDelta n) := by
  have h := (abs_le.mp (floorRectDensityTransfer W c α hn hA hB hp ht hL hb)).2
  rw [floorSuccess_weightedDensity_identity W c α.1 hA hB hθ hp hs₁ hs₂ hf₁ hf₂] at h
  have hm := floor_retained_mean W c α hθ.le hA hB hs₁ hs₂ hf
  have hq := mul_nonneg (sub_nonneg.mpr α.2.2) (floorSuccess_userDivergence_nonneg W c hA hB hθ hp hs₁ hf₁)
  linarith only [h,hm,hq]

omit [Nonempty Y] in
private theorem product_cross_entropy {I : Type*} [Fintype I] [DecidableEq I]
    {μ : (I → Y) → ℝ} (hμ : IsPMF μ) {q : I → Y → ℝ}
    (hs : ∀ z, 0 < μ z → ∀ t, 0 < q t (z t)) :
    -entropy μ-relEntropyReal μ (prodPMF q) =
      ∑ t, ∑ y, InfoTheory.dist μ (fun z => z t) y * log (q t y) := by
  have hac : AbsCont μ (prodPMF q) := by
    intro z hz
    by_contra hn
    exact (prod_pos fun t _ => hs z (lt_of_le_of_ne (hμ.nonneg z) (Ne.symm hn)) t).ne' hz
  rw [neg_entropy_sub_relEntropyReal hac]
  have he (z : I → Y) : μ z*log (prodPMF q z) = ∑ t, μ z*log (q t (z t)) := by
    by_cases hz : μ z=0
    · simp [hz]
    · rw [← mul_sum,prodPMF,log_prod (fun t _ => (hs z (lt_of_le_of_ne (hμ.nonneg z) (Ne.symm hz)) t).ne')]
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl (fun t _ => (sum_dist_mul μ (fun z => z t) (fun y => log (q t y))).symm)

omit [Nonempty Y] in
private theorem dominated_KL {ν q : Y → ℝ} (hν : IsPMF ν) {s : ℝ} (hs : 0 < s)
    (h : ∀ y, ν y ≤ q y/s) : relEntropyReal ν q ≤ log (1/s) := by
  unfold relEntropyReal
  calc
    _ ≤ ∑ y, ν y*log (1/s) := by
      apply sum_le_sum
      intro y _
      by_cases hy : ν y=0
      · simp [hy]
      have hy' := lt_of_le_of_ne (hν.nonneg y) (Ne.symm hy)
      have hq := (div_pos_iff_of_pos_right hs).1 (hy'.trans_le (h y))
      apply mul_le_mul_of_nonneg_left _ hy'.le
      apply log_le_log (div_pos hy' hq)
      apply (div_le_div_iff₀ hq hs).mpr
      simpa only [one_mul] using (le_div_iff₀ hs).mp (h y)
    _ = _ := by rw [← sum_mul,hν.sum_eq_one,one_mul]

omit [Nonempty Y] in
/-- Changing only the references at bad positions costs at most log(1/p)
per bad position under the successful word law. The argument allows a
correlated word and simultaneous zeros in both references. -/
private theorem product_reference_recovery {I : Type*} [Fintype I] [DecidableEq I]
    {μ : (I → Y) → ℝ} (hμ : IsPMF μ) {q Q : I → Y → ℝ} (hQ : ∀ t, IsPMF (Q t))
    {p : ℝ} (hp : 0 < p) (hdom : ∀ t y, InfoTheory.dist μ (fun z => z t) y ≤ q t y/p)
    (hs : ∀ t y, 0 < q t y → 0 < Q t y) (bad : Finset I) (he : ∀ t, t∉bad → Q t=q t) :
    relEntropyReal μ (prodPMF q) ≤ relEntropyReal μ (prodPMF Q) + bad.card*log (1/p) := by
  let ν (t : I) := InfoTheory.dist μ (fun z => z t)
  have hv (t : I) : IsPMF (ν t) := hμ.dist _
  have hpos {t y} (h : 0 < ν t y) : 0 < q t y := (div_pos_iff_of_pos_right hp).mp (h.trans_le (hdom t y))
  have hpq z (hz : 0 < μ z) t : 0 < q t (z t) := hpos (dist_pos hμ (fun z => z t) hz)
  have e₁ := product_cross_entropy hμ hpq
  have e₂ := product_cross_entropy hμ (fun z hz t => hs t (z t) (hpq z hz t))
  have ek (t : I) :
      (∑ y, ν t y*log (Q t y))-(∑ y, ν t y*log (q t y)) =
        relEntropyReal (ν t) (q t)-relEntropyReal (ν t) (Q t) := by
    have hac {r : Y → ℝ} (hr : ∀ y, 0 < ν t y → 0 < r y) : AbsCont (ν t) r := by
      intro y hy
      by_contra h
      exact (hr y (lt_of_le_of_ne ((hv t).nonneg y) (Ne.symm h))).ne' hy
    linarith only [neg_entropy_sub_relEntropyReal (hac fun y h => hpos h),
      neg_entropy_sub_relEntropyReal (hac fun y h => hs t y (hpos h))]
  have hdiff : relEntropyReal μ (prodPMF q)-relEntropyReal μ (prodPMF Q) =
      ∑ t, (relEntropyReal (ν t) (q t)-relEntropyReal (ν t) (Q t)) := by
    simp_rw [← ek]
    rw [sum_sub_distrib]
    dsimp only [ν]
    linarith only [e₁,e₂]
  have ht (t : I) : relEntropyReal (ν t) (q t)-relEntropyReal (ν t) (Q t) ≤
      if t∈bad then log (1/p) else 0 := by
    by_cases hb : t∈bad
    · rw [ite_eq_left hb]
      have hn := relEntropyReal_nonneg (hv t) (hQ t) (fun y hz => by
        by_contra h
        exact (hs t y (hpos (lt_of_le_of_ne ((hv t).nonneg y) (Ne.symm h)))).ne' hz)
      linarith only [hn, dominated_KL (hv t) hp (hdom t)]
    · rw [ite_eq_right hb,he t hb,sub_self]
  have hbound := sum_le_sum (s := univ) (fun t _ => ht t)
  have hh : (∑ t : I, if t∈bad then log (1/p) else 0) = bad.card*log (1/p) := by simp [nsmul_eq_mul]
  rw [hh,← hdiff] at hbound
  linarith only [hbound]

/-- The exact restoration step for the original retained-product output
reference, using the manuscript's fixed neighborhood of the optimizer. -/
theorem floor_restore_retained_divergence (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hf₁ : FullSupport s₁) (hf₂ : FullSupport s₂) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n M₁ M₂ : ℕ} (c : Code X₁ X₂ Y n M₁ M₂) (θ : ℝ), 0 < θ → θ ≤ 1/2 →
      ∀ (A : Finset (Fin M₁)) (B : Finset (Fin M₂)), A.Nonempty → B.Nonempty →
      0 < rectSuccess W c A B →
      rectOutputDivergence W c A B ≤ floorRectOutputDivergence W c θ A B s₁ s₂ +
        ((badPositions s₁ s₂ (rectInput₁ c A) (rectInput₂ c B) r).card : ℝ)*log (1/rectSuccess W c A B) := by
  obtain ⟨r,hr,hnear⟩ := floorPMF_near W hs₁ hs₂ hf₁ hf₂
  refine ⟨r,hr,?_⟩
  intro n M₁ M₂ c θ hθ hhalf A B hA hB hp
  let p₁ := rectInput₁ c A
  let p₂ := rectInput₂ c B
  let q := fun t => outputLaw W (p₁ t) (p₂ t)
  let Q := fun t => floorOutput W θ (p₁ t) s₁ (p₂ t) s₂
  have hq t := outputLaw_isPMF W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)
  have hs := outputLaw_isPMF W hs₁ hs₂
  apply product_reference_recovery ((successPosterior_isPMF W c hA hB hp).dist Prod.snd)
    (q := q) (Q := Q) (fun t => floorPMF_isPMF hθ.le (hq t) hs) hp
    (successOutputLetter_dom W c A B hA hB hp) (fun t y hy => floor_pos_of_original (hq t) hs hθ.le hy)
  intro t ht
  have hd : pmfL2Distance (p₁ t) s₁ + pmfL2Distance (p₂ t) s₂ ≤ r := by
    simpa [badPositions,p₁,p₂] using ht
  exact (hnear (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t) hd θ hhalf).1

private theorem floor_retained_KL_nonneg (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) (hθ : 0 ≤ θ) (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) :
    0 ≤ floorRectOutputDivergence W c θ A B s₁ s₂ := by
  let μ := successOutputLaw W c A B
  have hμ := (successPosterior_isPMF W c hA hB hp).dist Prod.snd
  have hq t := outputLaw_isPMF W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)
  have hs := outputLaw_isPMF W hs₁ hs₂
  apply relEntropyReal_nonneg hμ (prodPMF_isPMF (fun t => floorPMF_isPMF hθ (hq t) hs))
  intro z hzero
  by_contra hn
  have hm : 0 < μ z := lt_of_le_of_ne (hμ.nonneg z) (Ne.symm hn)
  apply (ne_of_gt (prod_pos (fun t _ => floor_pos_of_original (hq t) hs hθ
    ((div_pos_iff_of_pos_right hp).1 ((dist_pos hμ (fun z => z t) hm).trans_le
      (successOutputLetter_dom W c A B hA hB hp t (z t))))))) hzero

/-- The fixed floor and a single constant give the Part A divergence bounds
on all sufficiently long retained rectangles. The original and floored
divergences both have scale Δ_n, with the actual capacity deficit included. -/
theorem fixedFloor_rectangle_estimates (α : Set.Ioc (0:ℝ) 1) (ε : Set.Ioo (0:ℝ) 1)
    (hs : IsUniqueProductMaximizer W α s₁ s₂) (hg : positiveGap W s₁ s₂)
    (hf₁ : FullSupport s₁) (hf₂ : FullSupport s₂) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop,
      ∀ (seq : OptimalCodeSequence W ε α) (r : RectangleSequence seq),
      let A := (r k).first
      let B := (r k).second
      let S := rectDeficit W α (seq.code k) A B
      floorRectOutputDivergence W (seq.code k) θ A B s₁ s₂ + S ≤ K*rectDelta (k+1) ∧
      rectOutputDivergence W (seq.code k) A B + S ≤ K*rectDelta (k+1) := by
  obtain ⟨θ,hθ,hhalf,hbias⟩ := exists_floor_half_deficit W α hs hf₁ hf₂
  obtain ⟨L,hL,hbound⟩ := floor_density_bounded W hθ hs.first_pmf hs.second_pmf hf₁ hf₂
  obtain ⟨ρ,hρ,hrestore⟩ := floor_restore_retained_divergence W hs.first_pmf hs.second_pmf hf₁ hf₂
  obtain ⟨J,hJ,hcount⟩ := badPosition_count_le_deficit W α hs hρ
  let p₀ := 1-ε.1
  have hp₀ : 0 < p₀ := sub_pos.mpr ε.2.2
  let F := 4*(Fintype.card X₂:ℝ)+1
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let P := fun (e : RectangleExperiment W ε α) (k : ℕ) (K : ℝ) =>
    let A := (e.2 k).first
    let B := (e.2 k).second
    let S := rectDeficit W α (e.1.code k) A B
    floorRectOutputDivergence W (e.1.code k) θ A B s₁ s₂+S ≤ K*rectDelta (k+1) ∧
      rectOutputDivergence W (e.1.code k) A B+S ≤ K*rectDelta (k+1)
  refine ⟨θ,hθ,hhalf,?_⟩
  refine uniform_rectangle_bound P ?_ (fun _ _ _ => Iff.rfl) ?_
  · intro e k a b hab h
    have hδ : 0 ≤ rectDelta (k+1) := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hab hδ),h.2.trans (mul_le_mul_of_nonneg_right hab hδ)⟩
  intro e
  obtain ⟨K,hK,hlo⟩ := rectangle_weighted_lower e.1 e.2 hs hg (Literature.scarlettLocal W ε)
  let C := K+|log p₀|+L*(F/p₀)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hα := α.2.1
  let U := C/α.1+2*C
  let J' := 2*J*C*|log p₀|
  have hJ' : 0 ≤ J' := by dsimp [J']; positivity
  refine ⟨U+J',add_nonneg (by dsimp [U]; positivity) hJ',?_⟩
  filter_upwards [hlo,selectionParam_eventually,eventually_ge_atTop 2] with k hk hη hlen
  let A := (e.2 k).first
  let B := (e.2 k).second
  let code := e.1.code k
  let D := floorRectOutputDivergence W code θ A B s₁ s₂
  let S := rectDeficit W α code A B
  let p := rectSuccess W code A B
  let δ := rectDelta (k+1)
  have hA : A.Nonempty := (e.2 k).first_nonempty
  have hB : B.Nonempty := (e.2 k).second_nonempty
  have hpmin : p₀ ≤ p := (e.2 k).success_ge
  have hp := hp₀.trans_le hpmin
  have htest := (congrArg (fun η => rectProductTestBound W code A B η) hη).mp (e.2 k).product_bound
  have hn : 3 ≤ k+1 := by omega
  have hδ : sqrtBlock k ≤ δ := sqrt_le_rectDelta hn
  have hδ₁ : (1:ℝ) ≤ δ := (Real.le_sqrt_of_sq_le (by change (1:ℝ)^2 ≤ (k+1:ℕ); norm_cast; omega)).trans hδ
  have hD : 0 ≤ D := floor_retained_KL_nonneg W code hA hB hp hθ.le hs.first_pmf hs.second_pmf
  have hS : 0 ≤ S := rectDeficit_nonneg code hA hB
  have hb := floor_retained_divergence_budget W code α hn hA hB hp htest hθ hs.first_pmf hs.second_pmf hf₁ hf₂
    hbias hL (fun t => hbound _ _ (rectInput₁_isPMF code A hA t) (rectInput₂_isPMF code B hB t))
  change α.1*D+S/2 ≤ blockLengthReal k*weightedCapacity W α-weightedLogSize α.1 A.card B.card-
    log p+L*(F/p*δ) at hb
  have h1 := mul_le_mul_of_nonneg_left hδ hK
  have h2 : -log p ≤ |log p₀| * δ :=
    (neg_le_neg (log_le_log hp₀ hpmin)).trans ((neg_le_abs _).trans
      (le_mul_of_one_le_right (abs_nonneg _) hδ₁))
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hF hp₀ hpmin) (zero_le_one.trans hδ₁)) hL.le
  have hcap : α.1*D + S/2 ≤ C*δ := by dsimp only [C]; linarith only [hb,hk,h1,h2,h3]
  have hd : D ≤ C/α.1*δ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ α.2.1]; linarith only [hcap,hS]
  have hsd : S ≤ 2*C*δ := by linarith only [hcap,mul_nonneg α.2.1.le hD]
  have hboth : D+S ≤ U*δ := by dsimp only [U]; linarith only [hd,hsd]
  let N : ℝ := (badPositions s₁ s₂ (rectInput₁ code A) (rectInput₂ code B) ρ).card
  have hN₀ : 0 ≤ N := Nat.cast_nonneg _
  have hN : N ≤ J*S := hcount _ _ _ (rectInput₁_isPMF code A hA) (rectInput₂_isPMF code B hB)
  have hlog : log (1/p) ≤ |log p₀| := by
    rw [one_div,log_inv]; exact (neg_le_neg (log_le_log hp₀ hpmin)).trans (neg_le_abs _)
  have hnd : N*log (1/p) ≤ J'*δ := by
    calc
      _ ≤ N*|log p₀| := mul_le_mul_of_nonneg_left hlog hN₀
      _ ≤ (J*(2*C*δ))*|log p₀| := mul_le_mul_of_nonneg_right
        (hN.trans (mul_le_mul_of_nonneg_left hsd hJ)) (abs_nonneg _)
      _ = _ := by dsimp [J']; ring
  have hraw : rectOutputDivergence W code A B ≤ D+N*log (1/p) := hrestore code θ hθ hhalf A B hA hB hp
  change D+S ≤ (U+J')*δ ∧ rectOutputDivergence W code A B+S ≤ (U+J')*δ
  constructor
  · linarith only [hboth,mul_nonneg hJ' (zero_le_one.trans hδ₁)]
  · linarith only [hraw,hnd,hboth]

/-- The hypotheses of Theorem 3 discharge the positive-gap premise in
the uniform floor-reference estimate. -/
theorem generalizedAdder_fixedFloor_bounds (T : Fin 3 → Y → ℝ) (hT : IsChannel T)
    (hRank : AdderRowRank T) (α : Set.Ioc (0:ℝ) 1) (ε : Set.Ioo (0:ℝ) 1)
    {u v : Bool → ℝ} (hs : IsUniqueProductMaximizer (adderMAC T hT) α u v)
    (hu : FullSupport u) (hv : FullSupport v) :
    let W := adderMAC T hT
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop,
      ∀ (seq : OptimalCodeSequence W ε α) (r : RectangleSequence seq),
      let A := (r k).first
      let B := (r k).second
      let S := rectDeficit W α (seq.code k) A B
      floorRectOutputDivergence W (seq.code k) θ A B u v + S ≤ K*rectDelta (k+1) ∧
      rectOutputDivergence W (seq.code k) A B + S ≤ K*rectDelta (k+1) :=
  fixedFloor_rectangle_estimates _ α ε hs
    (adder_positiveGap hT hRank hs.first_pmf hs.second_pmf hu hv) hu hv

end
end DMMAC.Submission
