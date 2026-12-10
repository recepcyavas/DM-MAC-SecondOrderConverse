import DMMACProof.MaximalErrorComparison

/-! The compactness step after (12) of Wei and Kosut. The variance is weighted
by a wrung joint input law, but its likelihood ratios use the original output law. -/

namespace DMMAC

open InfoTheory Finset Set
open scoped BigOperators
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The conditional noise variance for arbitrary input-pair weights j and a
reference output induced by a possibly different product distribution. -/
def wkMixedVariance (W : Channel X₁ X₂ Y) (j : X₁ × X₂ → ℝ)
    (q₁ : X₁ → ℝ) (q₂ : X₂ → ℝ) : ℝ :=
  ∑ a, ∑ b, j (a,b) * (∑ y, W.transition (a,b) y *
    (infoDensity W q₁ q₂ ((a,b),y) 1 -
      ∑ z, W.transition (a,b) z * infoDensity W q₁ q₂ ((a,b),z) 1)^2)

theorem wkMixedVariance_same (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    wkMixedVariance W (prodDist p₁ p₂) p₁ p₂ = noiseSumVariance W p₁ p₂ := rfl

private theorem pmf_has_pos {T : Type*} [Fintype T] {p : T → ℝ} (hp : IsPMF p) :
    ∃ t, 0 < p t := by
  by_contra! h
  have hh : ∑ i, p i ≤ 0 := sum_nonpos fun i _ => h i
  linarith [hp.sum_eq_one]

private theorem wk_output_pos (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y)
    {q₁ : X₁ → ℝ} {q₂ : X₂ → ℝ} (h₁ : IsPMF q₁) (h₂ : IsPMF q₂) (y : Y) :
    0 < outputLaw W q₁ q₂ y := by
  obtain ⟨x,hx⟩ := pmf_has_pos (h₁.prodDist h₂)
  exact (mul_pos hx (hW x y)).trans_le
    (single_le_sum (fun a _ => mul_nonneg ((h₁.prodDist h₂).nonneg a) (W.stochastic a |>.nonneg y))
      (mem_univ x))

private abbrev ProductLaws (X₁ X₂ : Type*) [Fintype X₁] [Fintype X₂] :=
  {p : (X₁ → ℝ) × (X₂ → ℝ) // IsPMF p.1 ∧ IsPMF p.2}
private abbrev JointLaws (X₁ X₂ : Type*) [Fintype X₁] [Fintype X₂] :=
  {j : X₁ × X₂ → ℝ // IsPMF j}

private theorem continuous_wkMixed (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y) :
    Continuous (fun z : JointLaws X₁ X₂ × ProductLaws X₁ X₂ =>
      wkMixedVariance W z.1.1 z.2.1.1 z.2.1.2) := by
  have hq₁ (a : X₁) : Continuous (fun z : JointLaws X₁ X₂ × ProductLaws X₁ X₂ => z.2.1.1 a) :=
    (continuous_apply a).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have hq₂ (b : X₂) : Continuous (fun z : JointLaws X₁ X₂ × ProductLaws X₁ X₂ => z.2.1.2 b) :=
    (continuous_apply b).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have hden (y : Y) : Continuous (fun z : JointLaws X₁ X₂ × ProductLaws X₁ X₂ =>
      outputLaw W z.2.1.1 z.2.1.2 y) := by
    simp_rw [outputLaw_eq_sum]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((hq₁ a).mul (hq₂ b)).mul continuous_const
  have hi (a : X₁) (b : X₂) (y : Y) : Continuous (fun z : JointLaws X₁ X₂ × ProductLaws X₁ X₂ =>
      infoDensity W z.2.1.1 z.2.1.2 ((a,b),y) 1) := by
    change Continuous (fun z : JointLaws X₁ X₂ × ProductLaws X₁ X₂ =>
      Real.log (W.transition (a,b) y / outputLaw W z.2.1.1 z.2.1.2 y))
    exact (continuous_const.div (hden y) (fun z => (wk_output_pos W hW z.2.2.1 z.2.2.2 y).ne')).log
      (fun z => div_ne_zero (hW (a,b) y).ne' (wk_output_pos W hW z.2.2.1 z.2.2.2 y).ne')
  unfold wkMixedVariance
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro b _
  apply Continuous.mul
  · exact (continuous_apply (a,b)).comp (continuous_subtype_val.comp continuous_fst)
  · apply continuous_finsetSum
    intro y _
    apply continuous_const.mul
    exact ((hi a b y).sub (continuous_finsetSum _ fun t _ => continuous_const.mul (hi a b t))).pow 2

/-- A compactness estimate for averaging: points on which a continuous
nonnegative deficit vanishes give an upper bound V for f. A small positive slack
extends the comparison to all points at the cost of a multiple of the deficit. -/
private theorem compact_deficit_penalty {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (f d : T → ℝ) (hf : Continuous f) (hd : Continuous d) (hd0 : ∀ z, 0 ≤ d z)
    {V η : ℝ} (hV : ∀ z, d z = 0 → f z ≤ V) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, f z ≤ V + η + K * d z := by
  let S : Set T := {z | V + η ≤ f z}
  by_cases hs : S.Nonempty
  · have hcomp : IsCompact S := (isClosed_le continuous_const hf).isCompact
    obtain ⟨a,ha,hmin⟩ := hcomp.exists_isMinOn hs hd.continuousOn
    have hda : 0 < d a := lt_of_le_of_ne (hd0 a) (fun e =>
      (not_le_of_gt (lt_add_of_pos_right V hη)) (le_trans (show V+η ≤ f a from ha) (hV a e.symm)))
    obtain ⟨b,_,hmax⟩ := isCompact_univ.exists_isMaxOn (show (univ : Set T).Nonempty from ⟨a, mem_univ a⟩) hf.continuousOn
    let K := max 0 (f b - V) / d a
    have hK : 0 ≤ K := div_nonneg (le_max_left 0 _) hda.le
    refine ⟨K,hK,fun z => ?_⟩
    by_cases hz : z ∈ S
    · have hm : K * d a ≤ K * d z := mul_le_mul_of_nonneg_left (isMinOn_iff.mp hmin _ hz) hK
      have hc : K * d a = max 0 (f b-V) := div_mul_cancel₀ _ hda.ne'
      linarith [isMaxOn_iff.mp hmax z (mem_univ z), le_max_right 0 (f b-V)]
    · exact (le_of_not_ge hz).trans (le_add_of_nonneg_right (mul_nonneg hK (hd0 z)))
  · refine ⟨0,le_rfl,fun z => ?_⟩
    have hz : z ∉ S := fun h => hs ⟨z,h⟩
    simpa using (le_of_not_ge hz : f z ≤ V+η)

/-- The weight for the sum-rate comparison. -/
def wkUnitWeight : Ioc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩

/-- In (9), j is the wrung joint input law, p is its product approximation, and q
is the original product input law used for the auxiliary output. Wringing controls
their L¹ discrepancy term. The two mutual-information deficits measure closeness
to sum-rate capacity for p and q separately. -/
def wkVarianceDeficit (W : Channel X₁ X₂ Y) (j : X₁ × X₂ → ℝ)
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) (q₁ : X₁ → ℝ) (q₂ : X₂ → ℝ) : ℝ :=
  (weightedCapacity W wkUnitWeight - macInfo₁₂ p₁ p₂ W.transition) +
  (weightedCapacity W wkUnitWeight - macInfo₁₂ q₁ q₂ W.transition) +
  ∑ x, |j x - prodDist p₁ p₂ x|

set_option maxHeartbeats 350000 in
/-- Uniform variance comparison from positive channel rows and uniqueness
of the capacity-achieving product law; the penalty is independent of the code,
the channel-use index, and the five input distributions. -/
theorem wk_mixedVariance_le_of_deficit (W : Channel X₁ X₂ Y)
    (hW : ∀ x y, 0 < W.transition x y) {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ}
    (hs : IsUniqueProductMaximizer W wkUnitWeight s₁ s₂) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : X₁ × X₂ → ℝ) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
      (q₁ : X₁ → ℝ) (q₂ : X₂ → ℝ), IsPMF j → IsPMF p₁ → IsPMF p₂ → IsPMF q₁ → IsPMF q₂ →
      wkMixedVariance W j q₁ q₂ ≤ noiseSumVariance W s₁ s₂ + η +
        K * wkVarianceDeficit W j p₁ p₂ q₁ q₂ := by
  let P := ProductLaws X₁ X₂
  let J := JointLaws X₁ X₂
  let T := (J × P) × P
  let : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_setOf_isPMF.prod isCompact_setOf_isPMF)
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_setOf_isPMF
  let C := weightedCapacity W wkUnitWeight
  let I (p : P) := macInfo₁₂ p.1.1 p.1.2 W.transition
  let D (z : T) := wkVarianceDeficit W z.1.1.1 z.1.2.1.1 z.1.2.1.2 z.2.1.1 z.2.1.2
  let F (z : T) := wkMixedVariance W z.1.1.1 z.2.1.1 z.2.1.2
  have hI : Continuous I := continuousOn_iff_continuous_domRestrict.mp (continuousOn_macInfo₁₂ W.stochastic)
  have hIle (p : P) : I p ≤ C := by
    simpa [I,C,wkUnitWeight,productObjective] using
      (productObjective_le_weightedCapacity W wkUnitWeight p.2.1 p.2.2)
  have hproj : Continuous (fun z : T => ((z.1.1,z.2) : J × P)) := by fun_prop
  have hfRaw := (continuous_wkMixed W hW).comp hproj
  have hf : Continuous F := hfRaw
  have cj (x : X₁ × X₂) : Continuous (fun z : T => z.1.1.1 x) :=
    (continuous_apply x).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
  have cp (x : X₁ × X₂) : Continuous (fun z : T => prodDist z.1.2.1.1 z.1.2.1.2 x) := by
    have hbase : Continuous (fun z : T => z.1.2) := continuous_snd.comp continuous_fst
    have hval := (continuous_subtype_val : Continuous (Subtype.val : ProductLaws X₁ X₂ →
      (X₁ → ℝ) × (X₂ → ℝ))).comp hbase
    have ha := (continuous_apply x.1).comp (continuous_fst.comp hval)
    have hb := (continuous_apply x.2).comp (continuous_snd.comp hval)
    exact ha.mul hb
  have hP : Continuous (fun z : T => z.1.2) := continuous_snd.comp continuous_fst
  have hQ : Continuous (fun z : T => z.2) := continuous_snd
  have hC : Continuous (fun _ : T => C) := continuous_const
  have hdRaw := ((hC.sub (hI.comp hP)).add (hC.sub (hI.comp hQ))).add
    (continuous_finsetSum univ fun x _ => ((cj x).sub (cp x)).abs)
  have hd : Continuous D := hdRaw
  have hd0 (z : T) : 0 ≤ D z :=
    add_nonneg (add_nonneg (sub_nonneg.mpr (hIle z.1.2)) (sub_nonneg.mpr (hIle z.2)))
      (sum_nonneg fun _ _ => abs_nonneg _)
  have hu (p : P) (he : I p = C) : p.1.1 = s₁ ∧ p.1.2 = s₂ :=
    hs.unique p.2.1 p.2.2 (by simpa [C,I,wkUnitWeight,productObjective] using he)
  have hz (z : T) (he : D z = 0) : F z ≤ noiseSumVariance W s₁ s₂ := by
    let tv := ∑ x, |z.1.1.1 x - prodDist z.1.2.1.1 z.1.2.1.2 x|
    change (C-I z.1.2) + (C-I z.2) + tv = 0 at he
    have ht : 0 ≤ tv := sum_nonneg fun _ _ => abs_nonneg _
    obtain ⟨hp₁,hp₂⟩ := hu z.1.2 (by linarith [hIle z.1.2,hIle z.2])
    obtain ⟨hq₁,hq₂⟩ := hu z.2 (by linarith [hIle z.1.2,hIle z.2])
    have htv : tv = 0 := by linarith [hIle z.1.2,hIle z.2]
    have hj : z.1.1.1 = prodDist z.1.2.1.1 z.1.2.1.2 := by
      funext x
      apply sub_eq_zero.mp
      exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).1 htv x (mem_univ _))
    dsimp only [F]
    rw [hj,hp₁,hp₂,hq₁,hq₂,wkMixedVariance_same]
  obtain ⟨K,hK,hbound⟩ := compact_deficit_penalty F D hf hd hd0 hz hη
  exact ⟨K,hK, fun j p₁ p₂ q₁ q₂ hj ha hb hc hd =>
    hbound ((⟨j,hj⟩,⟨(p₁,p₂),ha,hb⟩),⟨(q₁,q₂),hc,hd⟩)⟩

/-- The upper half of the variance squeeze, for an arbitrary finite mixture of
channel uses, including uniform time weights. If the three averaged deficits
vanish, this bound gives the required upper limit after letting η decrease to zero. -/
theorem wk_averageVariance_upper (W : Channel X₁ X₂ Y)
    (hW : ∀ x y, 0 < W.transition x y) {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ}
    (hs : IsUniqueProductMaximizer W wkUnitWeight s₁ s₂) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (w : Fin n → ℝ) (j : Fin n → X₁ × X₂ → ℝ)
      (p₁ q₁ : Fin n → X₁ → ℝ) (p₂ q₂ : Fin n → X₂ → ℝ),
      IsPMF w → (∀ i, IsPMF (j i)) → (∀ i, IsPMF (p₁ i)) → (∀ i, IsPMF (p₂ i)) →
      (∀ i, IsPMF (q₁ i)) → (∀ i, IsPMF (q₂ i)) →
      ∑ i, w i * wkMixedVariance W (j i) (q₁ i) (q₂ i) ≤ noiseSumVariance W s₁ s₂ + η +
        K * ∑ i, w i * wkVarianceDeficit W (j i) (p₁ i) (p₂ i) (q₁ i) (q₂ i) := by
  obtain ⟨K,hK,h⟩ := wk_mixedVariance_le_of_deficit W hW hs hη
  refine ⟨K,hK,?_⟩
  intro n w j p₁ q₁ p₂ q₂ hw hj hp₁ hp₂ hq₁ hq₂
  calc
    _ ≤ ∑ i, w i * (noiseSumVariance W s₁ s₂ + η +
        K * wkVarianceDeficit W (j i) (p₁ i) (p₂ i) (q₁ i) (q₂ i)) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (h _ _ _ _ _ (hj i) (hp₁ i) (hp₂ i) (hq₁ i) (hq₂ i)) (hw.nonneg i)
    _ = (∑ i, w i * (noiseSumVariance W s₁ s₂ + η)) +
        ∑ i, K * (w i * wkVarianceDeficit W (j i) (p₁ i) (p₂ i) (q₁ i) (q₂ i)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [← sum_mul,hw.sum_eq_one,one_mul,← mul_sum]

/-- The one-sided perturbation in Wei–Kosut (10) on positive joint atoms
controls the full L¹ error. Zero-mass atoms require no bound of their own. -/
theorem wk_wringing_l1 {T : Type*} [Fintype T] {j p : T → ℝ} (hj : IsPMF j) (hp : IsPMF p)
    {δ : ℝ} (hδ : 0 ≤ δ) (hclose : ∀ x, 0 < j x → j x - p x ≤ δ) :
    ∑ x, |j x - p x| ≤ (Fintype.card T : ℝ) * (2 * δ) := by
  have hcell (x : T) : j x - p x ≤ δ := by
    by_cases h : 0 < j x
    · exact hclose x h
    · linarith [hp.nonneg x, le_of_not_gt h]
  calc
    _ ≤ ∑ x, (2*δ - (j x - p x)) := sum_le_sum fun x _ =>
      abs_le.mpr ⟨by linarith [hcell x], by linarith [hcell x]⟩
    _ = _ := by simp [sum_sub_distrib, hj.sum_eq_one, hp.sum_eq_one, nsmul_eq_mul]

open Filter Topology

/-- Quantified upper-limit version of the high-error variance bound, applied
to a triangular array of uses. The required small quantities refer only to
first-order mutual informations and the joint-versus-product discrepancy. -/
theorem wk_averageVariance_eventually_le (W : Channel X₁ X₂ Y)
    (hW : ∀ x y, 0 < W.transition x y) {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ}
    (hs : IsUniqueProductMaximizer W wkUnitWeight s₁ s₂)
    {k : ℕ → ℕ} (w : ∀ n, Fin (k n) → ℝ) (j : ∀ n, Fin (k n) → X₁ × X₂ → ℝ)
    (p₁ q₁ : ∀ n, Fin (k n) → X₁ → ℝ) (p₂ q₂ : ∀ n, Fin (k n) → X₂ → ℝ)
    (hw : ∀ n, IsPMF (w n)) (hj : ∀ n i, IsPMF (j n i))
    (hp₁ : ∀ n i, IsPMF (p₁ n i)) (hp₂ : ∀ n i, IsPMF (p₂ n i))
    (hq₁ : ∀ n i, IsPMF (q₁ n i)) (hq₂ : ∀ n i, IsPMF (q₂ n i))
    (hsmall : Tendsto (fun n => ∑ i, w n i *
      wkVarianceDeficit W (j n i) (p₁ n i) (p₂ n i) (q₁ n i) (q₂ n i)) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∑ i, w n i * wkMixedVariance W (j n i) (q₁ n i) (q₂ n i) ≤
      noiseSumVariance W s₁ s₂ + η := by
  obtain ⟨K,_,h⟩ := wk_averageVariance_upper W hW hs (half_pos hη)
  have ht := hsmall.const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hη))] with n hn
  have hbound := h (w n) (j n) (p₁ n) (q₁ n) (p₂ n) (q₂ n)
    (hw n) (hj n) (hp₁ n) (hp₂ n) (hq₁ n) (hq₂ n)
  linarith

/-- Strict positivity of W gives a uniform bound for the variances in (9)
over every wrung law and every original auxiliary product law. -/
theorem wk_mixedVariance_bounded (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (j : X₁ × X₂ → ℝ) (q₁ : X₁ → ℝ) (q₂ : X₂ → ℝ),
      IsPMF j → IsPMF q₁ → IsPMF q₂ → wkMixedVariance W j q₁ q₂ ≤ L := by
  let P := ProductLaws X₁ X₂
  let J := JointLaws X₁ X₂
  let : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_setOf_isPMF.prod isCompact_setOf_isPMF)
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_setOf_isPMF
  let t : J × P := (⟨uniformPMF _,uniformPMF_isPMF⟩,
    ⟨(uniformPMF _,uniformPMF _),uniformPMF_isPMF,uniformPMF_isPMF⟩)
  have hn : (univ : Set (J × P)).Nonempty := ⟨t,mem_univ t⟩
  obtain ⟨z,_,hm⟩ := isCompact_univ.exists_isMaxOn hn (continuous_wkMixed W hW).continuousOn
  refine ⟨max 0 (wkMixedVariance W z.1.1 z.2.1.1 z.2.1.2), le_max_left _ _,?_⟩
  intro j q₁ q₂ hj h₁ h₂
  exact (isMaxOn_iff.mp hm (⟨j,hj⟩,⟨(q₁,q₂),h₁,h₂⟩) (mem_univ _)).trans (le_max_right _ _)

/-- The large-error two-regime step with both variance estimates discharged.
The inputs from the coding proof are its finite-rate bound (8) and a bound
on the first-order deficits and wringing error in the small-deficit regime. -/
theorem wk_largeError_variance_repair (W : Channel X₁ X₂ Y) (ε : Ioo (0 : ℝ) 1)
    (hε : 1/2 ≤ ε.1) (hW : ∀ x y, 0 < W.transition x y) {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ}
    (hs : IsUniqueProductMaximizer W wkUnitWeight s₁ s₂) {η : ℝ} (hη : 0 < η) :
    ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ ∀ {n : ℕ} (w : Fin n → ℝ) (j : Fin n → X₁ × X₂ → ℝ)
      (p₁ q₁ : Fin n → X₁ → ℝ) (p₂ q₂ : Fin n → X₂ → ℝ),
      IsPMF w → (∀ i, IsPMF (j i)) → (∀ i, IsPMF (p₁ i)) → (∀ i, IsPMF (p₂ i)) →
      (∀ i, IsPMF (q₁ i)) → (∀ i, IsPMF (q₂ i)) →
      ∀ x d r τ : ℝ, 0 ≤ d →
        x ≤ -d + (-Real.sqrt (∑ i, w i * wkMixedVariance W (j i) (q₁ i) (q₂ i)) *
          normalTailInv ε) + r →
        (d < -Real.sqrt L * normalTailInv ε →
          ∑ i, w i * wkVarianceDeficit W (j i) (p₁ i) (p₂ i) (q₁ i) (q₂ i) ≤ τ) →
        x ≤ -Real.sqrt (noiseSumVariance W s₁ s₂ + η + K * τ) * normalTailInv ε + r := by
  obtain ⟨L,hL,hbound⟩ := wk_mixedVariance_bounded W hW
  obtain ⟨K,hK,hclose⟩ := wk_averageVariance_upper W hW hs hη
  refine ⟨L,K,hL,hK,?_⟩
  intro n w j p₁ q₁ p₂ q₂ hw hj hp₁ hp₂ hq₁ hq₂ x d r τ hd hcode hnear
  apply wk_largeError_reduction ε hε hd (L := L) _ hcode
  · intro hcase
    exact (hclose w j p₁ q₁ p₂ q₂ hw hj hp₁ hp₂ hq₁ hq₂).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hnear hcase) hK))
  · calc
      _ ≤ ∑ i, w i * L := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (hbound _ _ _ (hj i) (hq₁ i) (hq₂ i)) (hw.nonneg i)
      _ = L := by rw [← sum_mul,hw.sum_eq_one,one_mul]

end
end DMMAC
