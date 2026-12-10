import DMMACProof.SmoothedPartitionRates
import DMMACProof.RetainedPartitionLaw

/-! Part A partitions formed from the actual smoothed one-user scores. -/
namespace DMMAC
open InfoTheory Filter Topology
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

private theorem averaging_log_bound {T : Type*} [Fintype T] {p : T → ℝ} (hp : IsPMF p)
    (f : T → ℝ) {D : ℝ} (h : ∀ t, |f t| ≤ D) : |expect p f| ≤ D := by
  apply abs_le.2
  constructor
  · rw [← expect_const hp (-D)]
    exact expect_mono hp.nonneg fun t => (abs_le.mp (h t)).1
  · rw [← expect_const hp D]
    exact expect_mono hp.nonneg fun t => (abs_le.mp (h t)).2

/-- One constant bounds both smoothed density coordinates by a logarithm. -/
theorem uniform_smoothInfoDensity_log_bound (W : Channel X₁ X₂ Y)
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n : ℕ}, 3 ≤ n → ∀ {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ},
      IsPMF p₁ → IsPMF p₂ → ∀ z i, |smoothInfoDensity W n p₁ s₁ p₂ s₂ z i| ≤ D*Real.log n := by
  obtain ⟨w,hw,hw',hW⟩ := channel_pos_lower W
  obtain ⟨m₁,hm₁,hm₁',h₁⟩ := fullSupport_pos_lower hf₁ hs₁.le_one
  obtain ⟨m₂,hm₂,hm₂',h₂⟩ := fullSupport_pos_lower hf₂ hs₂.le_one
  let G := Real.log (1/(w*m₁*m₂))
  have hG : 0 ≤ G := by
    apply Real.log_nonneg
    apply (one_le_div (by positivity : 0 < w*m₁*m₂)).2
    exact (mul_le_of_le_one_right (mul_nonneg hw.le hm₁.le) hm₂').trans
      ((mul_le_of_le_one_right hw.le hm₁').trans hw')
  refine ⟨2+G,by positivity,?_⟩
  intro n hn p₁ p₂ hp₁ hp₂ z i
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ Real.log (n:ℝ) := (Real.le_log_iff_exp_le (by linarith)).2
    (Real.exp_one_lt_three.le.trans hn')
  apply (smoothInfoDensity_abs_le W (by omega : 0 < n) hp₁ hp₂ hs₁ hs₂ hw hw' hW
    hm₁ hm₁' h₁ hm₂ hm₂' h₂ z i).trans
  change 2*Real.log n+G ≤ (2+G)*Real.log n
  nlinarith only [mul_nonneg hG (sub_nonneg.mpr hl)]

section Finite
variable {n M₁ M₂ : ℕ} (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)

def smoothedCodeScore₁ (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) (m : A) (i : Fin 2) : ℝ :=
  ∑ t, meanGivenFirst W (rectInput₂ c B t)
    (fun z => smoothInfoDensity W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ z i)
    (c.enc₁ m.val t)

def smoothedCodeScore₂ (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) (m : B) (i : Fin 2) : ℝ :=
  ∑ t, meanGivenSecond W (rectInput₁ c A t)
    (fun z => smoothInfoDensity W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ z i)
    (c.enc₂ m.val t)

private theorem smoothedCodeScore₁_abs_le {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hB : B.Nonempty) {L : ℝ}
    (h : ∀ t z i, |smoothInfoDensity W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ z i| ≤ L)
    (m : A) (i : Fin 2) : |smoothedCodeScore₁ W c A B s₁ s₂ m i| ≤ (n:ℝ)*L := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _t : Fin n, L := by
      apply sum_le_sum
      intro t _
      apply averaging_log_bound (rectInput₂_isPMF c B hB t)
      intro b
      exact averaging_log_bound (W.stochastic _) _ (fun y => h t ((c.enc₁ m.val t,b),y) i)
    _ = _ := by simp

private theorem smoothedCodeScore₂_abs_le {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hA : A.Nonempty) {L : ℝ}
    (h : ∀ t z i, |smoothInfoDensity W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ z i| ≤ L)
    (m : B) (i : Fin 2) : |smoothedCodeScore₂ W c A B s₁ s₂ m i| ≤ (n:ℝ)*L := by
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _t : Fin n, L := by
      apply sum_le_sum
      intro t _
      apply averaging_log_bound (rectInput₁_isPMF c A hA t)
      intro a
      exact averaging_log_bound (W.stochastic _) _ (fun y => h t ((a,c.enc₂ m.val t),y) i)
    _ = _ := by simp

/-- The same two entropy/energy rates, score oscillations, and independence
properties as Part A, evaluated on the smoothed scores. -/
def SmoothedRetainedPartitionPair (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) (KH KΦ : ℝ) : Prop :=
  ∃ (P₁ : Finpartition (univ : Finset A)) (P₂ : Finpartition (univ : Finset B)),
    CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A)
      (smoothedCodeScore₁ W c A B s₁ s₂) (KH*Real.log n) (KΦ*Real.log n) P₁ ∧
    CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B)
      (smoothedCodeScore₂ W c A B s₁ s₂) (KH*Real.log n) (KΦ*Real.log n) P₂ ∧
    let μ := retainedJoint W c A B
    InfoTheory.dist μ (fun z => (cellLabel P₁ z.1.1, cellLabel P₂ z.1.2)) =
      prodDist (InfoTheory.dist μ (fun z => cellLabel P₁ z.1.1))
        (InfoTheory.dist μ (fun z => cellLabel P₂ z.1.2))

end Finite

variable {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- Form the two actual good partitions once the label mean bound has been
proved with the smoothed divergence scale. -/
theorem smoothed_codebook_partitions_of_mean_bounds
    {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ} (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x)
    (source : VershyninSubgaussian.{0})
    (mean : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop, ∀ (c : OptimalCodeSequence W ε α) (r : RectangleSequence c),
      let A := (r k).first
      let B := (r k).second
      let μ := retainedJoint W (c.code k) A B
      CodebookMeanBound.{0} μ (fun z => z.1.1) (fun z => (c.code k).enc₁ z.1.1.val)
        (rectInput₁ (c.code k) A) K (smoothedRectScale (k+1)) ∧
      CodebookMeanBound.{0} μ (fun z => z.1.2) (fun z => (c.code k).enc₂ z.1.2.val)
        (rectInput₂ (c.code k) B) K (smoothedRectScale (k+1))) :
    ∃ KH KΦ : ℝ, 0 ≤ KH ∧ 0 ≤ KΦ ∧ ∀ᶠ k in atTop,
      ∀ (c : OptimalCodeSequence W ε α) (r : RectangleSequence c),
        SmoothedRetainedPartitionPair W (c.code k) (r k).first (r k).second s₁ s₂ KH KΦ := by
  obtain ⟨K,hK,hmean⟩ := mean
  obtain ⟨D,hD,hden⟩ := uniform_smoothInfoDensity_log_bound W hs₁ hs₂ hf₁ hf₂
  obtain ⟨h₁,b₁,hh₁,hb₁,hfirst⟩ := good_codebook_partitions_smoothed X₁ source hD hK
  obtain ⟨h₂,b₂,hh₂,hb₂,hsecond⟩ := good_codebook_partitions_smoothed X₂ source hD hK
  refine ⟨max h₁ h₂,max b₁ b₂,hh₁.trans (le_max_left ..),hb₁.trans (le_max_left ..),?_⟩
  filter_upwards [hmean,(tendsto_add_atTop_nat 1).eventually hfirst,
    (tendsto_add_atTop_nat 1).eventually hsecond,eventually_ge_atTop 2] with k hmk hfk hsk hk
  intro c r
  let code := c.code k
  let A := (r k).first
  let B := (r k).second
  let μ := retainedJoint W code A B
  let m₁ := fun z : RectangleObservation A B Y (k+1) => z.1.1
  let m₂ := fun z : RectangleObservation A B Y (k+1) => z.1.2
  let w₁ := fun i : A => code.enc₁ i.val
  let w₂ := fun j : B => code.enc₂ j.val
  let Δ := smoothedRectScale (k+1)
  have hA : A.Nonempty := (r k).first_nonempty
  have hB : B.Nonempty := (r k).second_nonempty
  let : Nonempty A := hA.coe_sort
  let : Nonempty B := hB.coe_sort
  have hμ : IsPMF μ := retainedJoint_isPMF W code hA hB
  have h := hmk c r
  have hlog := Real.log_natCast_nonneg (k+1)
  have hd (t : Fin (k+1)) z i :
      |smoothInfoDensity W (k+1) (rectInput₁ code A t) s₁ (rectInput₂ code B t) s₂ z i| ≤
        D*Real.log (k+1:ℕ) := hden (by omega) (rectInput₁_isPMF _ _ hA t) (rectInput₂_isPMF _ _ hB t) z i
  obtain ⟨P₁,hP₁⟩ := hfk A w₁ (rectInput₁ code A) (smoothedCodeScore₁ W code A B s₁ s₂)
    (rectInput₁_isPMF code A hA) (fun i j => (smoothedCodeScore₁_abs_le W code hB hd i j).trans_eq (by ring))
    (partition_energy_from_label_bound μ hμ m₁ w₁ (rectInput₁ code A) K Δ
      (firstRetainedMessage_uniform W code A B hB) h.1)
  obtain ⟨P₂,hP₂⟩ := hsk B w₂ (rectInput₂ code B) (smoothedCodeScore₂ W code A B s₁ s₂)
    (rectInput₂_isPMF code B hB) (fun i j => (smoothedCodeScore₂_abs_le W code hA hd i j).trans_eq (by ring))
    (partition_energy_from_label_bound μ hμ m₂ w₂ (rectInput₂ code B) K Δ
      (secondRetainedMessage_uniform W code A B hA) h.2)
  exact ⟨P₁,P₂,hP₁.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hlog)
    (mul_le_mul_of_nonneg_right (le_max_left ..) hlog) (Nat.succ_pos k),
    hP₂.mono (mul_le_mul_of_nonneg_right (le_max_right ..) hlog)
      (mul_le_mul_of_nonneg_right (le_max_right ..) hlog) (Nat.succ_pos k),
    retained_separate_label_law W code A B hA hB (cellLabel P₁) (cellLabel P₂)⟩

end
end DMMAC

