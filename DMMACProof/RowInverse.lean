import DMMACProof.ConverseChannel
import DMMACProof.BadPositions

/-! Uniform recovery of a one-user input change from its output change,
under the rank condition of Theorem 2. -/
namespace DMMAC
open InfoTheory Finset Filter Set Topology Metric
open scoped BigOperators
noncomputable section

variable {X Z Y : Type*} [Fintype X] [Fintype Z] [Fintype Y] [Nonempty X]

/-- Apply a channel, averaged over the other user's marginal, to a signed increment. -/
def rowShift (K : X → Z → Y → ℝ) (p : Z → ℝ) (u : X → ℝ) (y : Y) : ℝ :=
  ∑ a, u a * (∑ b, p b * K a b y)

/-- Squared Euclidean norm, expressed in the coordinates of the paper. -/
def shiftSq {T : Type*} [Fintype T] (u : T → ℝ) : ℝ := ∑ a, (u a)^2

private theorem normSq {T : Type*} [Fintype T] (u : T → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ T)‖ ^ 2 = shiftSq u := by
  rw [EuclideanSpace.norm_eq]
  simp [shiftSq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]

/-- Injection at one marginal gives a common lower singular-value bound
throughout a neighborhood of that marginal. -/
theorem uniformRowInverse (K : X → Z → Y → ℝ) (s : Z → ℝ)
    (hinj : ∀ u, rowShift K s u = 0 → u = 0) :
    ∃ r > 0, ∃ C > 0, ∀ p u, pmfL2Distance p s ≤ r →
      shiftSq u ≤ C * shiftSq (rowShift K p u) := by
  let V := EuclideanSpace ℝ X
  let S := EuclideanSpace ℝ Z
  let Y' := EuclideanSpace ℝ Y
  let f (p : S) (u : V) : Y' := WithLp.toLp 2 (rowShift K p.ofLp u.ofLp)
  let s' : S := WithLp.toLp 2 s
  have hcont : Continuous (fun z : S × V => ‖f z.1 z.2‖) := by
    apply Continuous.norm
    unfold f
    apply (PiLp.continuous_toLp 2 (fun _ : Y => ℝ)).comp
    exact continuous_pi (fun y => continuous_finsetSum _ (fun a _ =>
      (by fun_prop : Continuous (fun z : EuclideanSpace ℝ Z × EuclideanSpace ℝ X => z.2 a)).mul
        (continuous_finsetSum _ (fun b _ => (by fun_prop : Continuous (fun z : EuclideanSpace ℝ Z × EuclideanSpace ℝ X => z.1 b)).mul continuous_const))))
  let T : Set V := sphere 0 1
  have hcpt : IsCompact T := isCompact_sphere 0 1
  have hne : T.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hnonzero {u : V} (hu : u ∈ T) : f s' u ≠ 0 := by
    intro he
    have hzu : u.ofLp = 0 := hinj u.ofLp (congrArg WithLp.ofLp he)
    have hzu' : u = 0 := congrArg (WithLp.toLp 2) hzu
    simp [T, hzu'] at hu
  obtain ⟨u₀, hu₀, hmin⟩ := hcpt.exists_isMinOn hne
    ((hcont.comp (continuous_const.prodMk continuous_id)).continuousOn :
      ContinuousOn (fun u : V => ‖f s' u‖) T)
  let b := ‖f s' u₀‖ / 2
  have hb : 0 < b := half_pos (norm_pos_iff.mpr (hnonzero hu₀))
  have hUniform : ∀ᶠ p in 𝓝 s', ∀ u ∈ T, b < ‖f p u‖ :=
    hcpt.eventually_forall_of_forall_eventually fun u hu =>
      hcont.continuousAt.eventually (lt_mem_nhds ((half_lt_self (norm_pos_iff.mpr (hnonzero hu₀))).trans_le
        (isMinOn_iff.mp hmin u hu)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hUniform
  refine ⟨r/2, half_pos hr,(1/b)^2, sq_pos_of_pos (one_div_pos.mpr hb), ?_⟩
  intro p u hp
  let p' : S := WithLp.toLp 2 p
  let u' : V := WithLp.toLp 2 u
  have hp' : p' ∈ ball s' r := by
    change Dist.dist (WithLp.toLp 2 p : EuclideanSpace ℝ Z) (WithLp.toLp 2 s) < r
    rw [← pmfL2Distance_eq_dist]
    exact hp.trans_lt (half_lt_self hr)
  by_cases hzero : u' = 0
  · have eqn : u = 0 := congrArg WithLp.ofLp hzero
    simp [eqn, shiftSq,rowShift]
  have hn : 0 < ‖u'‖ := norm_pos_iff.mpr hzero
  have hU : ‖u'‖⁻¹ • u' ∈ T := by
    simp [T, norm_smul, hn.ne']
  have hlin : f p' (‖u'‖⁻¹ • u') = ‖u'‖⁻¹ • f p' u' := by
    ext y
    change (∑ a, (‖u'‖⁻¹ * u a) * (∑ b, p b * K a b y)) = ‖u'‖⁻¹ * ∑ a, u a * (∑ b, p b * K a b y)
    simp [mul_sum,mul_assoc]
  have hout := hball hp' _ hU
  rw [hlin,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)] at hout
  have hle : ‖u'‖ ≤ 1/b * ‖f p' u'‖ := by
    have hb' : b < ‖f p' u'‖ / ‖u'‖ := by simpa [div_eq_mul_inv,mul_comm] using hout
    have hmul := (lt_div_iff₀ hn).mp hb'
    rw [one_div,← div_eq_inv_mul, le_div_iff₀ hb]
    linarith
  rw [← normSq u, ← normSq (rowShift K p u), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

variable {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂] [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

theorem first_rows_injective (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) (hr : outputRankCondition W p₁ p₂)
    (u : X₁ → ℝ) (hz : rowShift (fun a b => W.transition (a,b)) p₂ u = 0) : u = 0 := by
  have hrows (y : Y) : ∑ a, u a * outputGivenFirst W p₂ a y = 0 := congrFun hz y
  have hsum : ∑ a, u a = 0 := by
    calc ∑ a, u a = ∑ a, ∑ y, u a * outputGivenFirst W p₂ a y := by
           simp only [← mul_sum,(outputGivenFirst_isChannel W h₂ _).sum_eq_one,mul_one]
         _ = ∑ y, ∑ a, u a * outputGivenFirst W p₂ a y := sum_comm
         _ = 0 := by simp [hrows]
  exact (outputRank_tangent_injective W h₁ hr u 0 hsum
    (funext fun y => by rw [stackedOutput_apply]; simp [hrows])).1

theorem second_rows_injective (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (hr : outputRankCondition W p₁ p₂)
    (v : X₂ → ℝ) (hz : rowShift (fun b a => W.transition (a,b)) p₁ v = 0) : v = 0 := by
  have hrows (y : Y) : ∑ b, v b * outputGivenSecond W p₁ b y = 0 := congrFun hz y
  exact (outputRank_tangent_injective W h₁ hr 0 v (by simp)
    (funext fun y => by rw [stackedOutput_apply]; simp [hrows])).2

theorem first_row_left_inverse (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) (hr : outputRankCondition W p₁ p₂) :
    ∃ r > 0, ∃ C > 0, ∀ p u, pmfL2Distance p p₂ ≤ r →
      shiftSq u ≤ C * shiftSq (rowShift (fun a b => W.transition (a,b)) p u) :=
  uniformRowInverse _ _ (first_rows_injective W h₁ h₂ hr)

theorem second_row_left_inverse (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (hr : outputRankCondition W p₁ p₂) :
    ∃ r > 0, ∃ C > 0, ∀ p u, pmfL2Distance p p₁ ≤ r →
      shiftSq u ≤ C * shiftSq (rowShift (fun b a => W.transition (a,b)) p u) :=
  uniformRowInverse _ _ (second_rows_injective W h₁ hr)

/-- Every pair of finite distributions differs by squared Euclidean norm at most two. -/
theorem pmfShiftSq_le_two {T : Type*} [Fintype T] {p q : T → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    shiftSq (fun x => p x - q x) ≤ 2 := by
  calc ∑ x, (p x - q x)^2 ≤ ∑ x, (p x + q x) := by
         apply sum_le_sum
         intro x _
         have h1 := mul_nonneg (hp.nonneg x) (sub_nonneg.mpr (hp.le_one x))
         have h2 := mul_nonneg (hq.nonneg x) (sub_nonneg.mpr (hq.le_one x))
         have h3 := mul_nonneg (hp.nonneg x) (hq.nonneg x)
         nlinarith
       _ = 2 := by rw [sum_add_distrib, hp.sum_eq_one, hq.sum_eq_one]; norm_num

end
end DMMAC
