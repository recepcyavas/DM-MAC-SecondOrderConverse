import DMMACProof.SmoothedCellTesting
import DMMACProof.PartCTestingCompletion
import DMMACProof.OutputCorrelationRates

/-! The weighted converse after the selected smoothed cell laws converge. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open Finset hiding expect
open scoped RealInnerProductSpace InnerProductSpace
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
  {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

private theorem blockLength_tendsto : Tendsto blockLengthReal atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)

private theorem testing_slack_tendsto :
    Tendsto (fun k => (2:ℝ)/blockLengthReal k) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
    (tendsto_inv_atTop_zero.comp blockLength_tendsto).const_mul (2:ℝ)

private theorem normalized_log_slack_tendsto :
    Tendsto (fun k => Real.log (blockLengthReal k)/sqrtBlock k) atTop (𝓝 0) := by
  simpa only [Function.comp_def,blockLengthReal,sqrtBlock,pow_one,← Real.sqrt_eq_rpow] using
    (log_pow_over_rpow_tendsto 1 (r := 1/2) (by norm_num)).comp (tendsto_add_atTop_nat 1)

theorem smoothCellMeanBias_normalized_tendsto :
    Tendsto (fun k => blockLengthReal k*smoothCellMeanBias (k+1)/sqrtBlock k) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds testing_slack_tendsto
  · exact Eventually.of_forall fun k =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (smoothCellMeanBias_nonneg (Nat.succ_pos k)))
        (sqrtBlock_pos k).le
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    let n := k+1
    have hn : 2 ≤ n := Nat.succ_le_succ hk
    have hn₀ : 0 < n := Nat.succ_pos k
    have hS : 1 ≤ sqrtBlock k := by
      change 1 ≤ Real.sqrt (n:ℝ)
      have hreal : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      simpa using Real.sqrt_le_sqrt hreal
    have h : (n:ℝ) * smoothCellMeanBias n ≤ 2/(n:ℝ) := by
      calc
        _ ≤ (n:ℝ) * (2*smoothingWeight n) := mul_le_mul_of_nonneg_left
          (neg_log_one_sub_le (smoothingWeight_nonneg n) (smoothingWeight_le_half hn))
          (Nat.cast_nonneg _)
        _ = _ := by rw [mul_left_comm,mul_smoothingWeight hn₀]; ring
    change ((n:ℝ)*smoothCellMeanBias n)/sqrtBlock k ≤ 2/(n:ℝ)
    exact (div_le_div_of_nonneg_right h (sqrtBlock_pos k).le).trans
      (div_le_self (by positivity) hS)

private theorem rectangle_log_loss_normalized
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c) :
    Tendsto (fun k => ((Real.log (c.m₁ k) - Real.log (r k).first.card) +
      (Real.log (c.m₂ k) - Real.log (r k).second.card))/sqrtBlock k) atTop (𝓝 0) := by
  have hscale : (fun k => sqrtBlock k / Real.log (blockLengthReal k)) =o[atTop] sqrtBlock :=
    root_div_log_littleO.comp_tendsto (tendsto_add_atTop_nat 1)
  have hloss := rectangle_size_losses c r
  have h := (hloss.1.trans_isLittleO hscale).add (hloss.2.trans_isLittleO hscale)
  exact (isLittleO_iff_tendsto (fun k h => ((sqrtBlock_pos k).ne' h).elim)).1 h

private theorem weighted_smoothed_cell_size_loss
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c) (k : ℕ)
    (P : Finpartition (univ : Finset (r k).first))
    (S : Finpartition (univ : Finset (r k).second)) (l : P.parts × S.parts) :
    weightedLogSize α.1 (c.m₁ k) (c.m₂ k) - weightedLogSize α.1 l.1.val.card l.2.val.card ≤
      (Real.log (c.m₁ k) - Real.log (r k).first.card) +
      (Real.log (c.m₂ k) - Real.log (r k).second.card) + partCCellSizeLoss P S l := by
  rw [partCCellSizeLoss_eq_logDiff]
  have h₂ : 0 < (l.2.val.card:ℝ) := by
    exact_mod_cast (S.nonempty_of_mem_parts l.2.property).card_pos
  have hcard : l.2.val.card ≤ c.m₂ k :=
    (by simpa using l.2.val.card_le_univ : l.2.val.card ≤ (r k).second.card).trans
      (by simpa using (r k).second.card_le_univ)
  have hlog := Real.log_le_log h₂ (show (l.2.val.card:ℝ) ≤ c.m₂ k by exact_mod_cast hcard)
  have hα := mul_le_of_le_one_left (sub_nonneg.mpr hlog) α.2.2
  unfold weightedLogSize
  linarith only [hα]

/-- The weak limit of the selected smoothed cell laws gives the desired
upper expansion. It uses the actual finite optimum and the same Gaussian
coefficient as the positive-channel argument. -/
theorem converseUpper_of_smoothed_selected_cells
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂)
    (hp₁pos : ∀ a, 0 < p₁ a) (hp₂pos : ∀ b, 0 < p₂ b)
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    (l : ∀ k, (P k).parts × (S k).parts)
    (hweak : Tendsto (fun k => smoothCellZetaLaw W p₁ p₂ (c.code k) (r k).first_nonempty
      (r k).second_nonempty (P k) (S k) (l k)) atTop
        (𝓝 ⟨multivariateGaussian 0 (dispersion W p₁ p₂),inferInstance⟩))
    (hsuccess : ∀ η > 0, ∀ᶠ k in atTop, 1-ε.1-η ≤
      eventMass (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) (l k))
        (retainedSuccess (c.code k) (r k).first (r k).second))
    (hsize : Tendsto (fun k => partCCellSizeLoss (P k) (S k) (l k)/sqrtBlock k) atTop (𝓝 0)) :
    converseUpper W ε α p₁ p₂ := by
  let b (k : ℕ) := smoothCellTestThreshold W p₁ p₂ (c.code k) (P k) (S k) (l k)
  let law (k : ℕ) := smoothCellZetaLaw W p₁ p₂ (c.code k) (r k).first_nonempty
    (r k).second_nonempty (P k) (S k) (l k)
  have hprob (η : ℝ) (hη : 0 < η) : ∀ᶠ k in atTop, 1-ε.1-η ≤
      (law k : Measure (EuclideanSpace ℝ (Fin 2))).real (thresholdOrthant (b k)) := by
    filter_upwards [hsuccess (η/2) (half_pos hη),
      testing_slack_tendsto.eventually (gt_mem_nhds (half_pos hη))] with k hk hE
    have ht := smoothCell_success_le_threshold W p₁ p₂ hp₁ hp₂ hp₁pos hp₂pos (c.code k)
      (r k).first_nonempty (r k).second_nonempty (P k) (S k) (l k) (Nat.succ_pos k)
    dsimp only at ht
    have hm := finiteVectorLaw_real_event
      (pairCellLaw_isPMF W (c.code k) (r k).first (r k).second
        (r k).first_nonempty (r k).second_nonempty (P k) (S k) (l k))
      (fun z => WithLp.toLp 2 (smoothCellZeta W p₁ p₂ (c.code k) (P k) (S k) (l k) z)
        : RectangleObservation (r k).first (r k).second Y (k+1) → EuclideanSpace ℝ (Fin 2))
      (isClosed_thresholdOrthant (b k)).measurableSet
    have he : (law k : Measure (EuclideanSpace ℝ (Fin 2))).real (thresholdOrthant (b k)) =
        eventMass (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) (l k))
          (fun z => smoothCellTestThreshold W p₁ p₂ (c.code k) (P k) (S k) (l k) 0 ≤
            smoothCellZeta W p₁ p₂ (c.code k) (P k) (S k) (l k) z 0 ∧
          smoothCellTestThreshold W p₁ p₂ (c.code k) (P k) (S k) (l k) 1 ≤
            smoothCellZeta W p₁ p₂ (c.code k) (P k) (S k) (l k) z 1) :=
      hm.trans (@eventMass_predicate_congr _ _ _ _ _ _ _ (fun _ => Iff.rfl))
    rw [he]
    change (2:ℝ)/((k+1 : ℕ):ℝ) < η/2 at hE
    linarith only [hk,ht,hE]
  have hb := weak_threshold_eventually_le (dispersion W p₁ p₂) ε α law hweak b hprob
  let err (k : ℕ) := ((Real.log (c.m₁ k) - Real.log (r k).first.card) +
      (Real.log (c.m₂ k) - Real.log (r k).second.card))/sqrtBlock k +
    partCCellSizeLoss (P k) (S k) (l k)/sqrtBlock k +
    Real.log (blockLengthReal k)/sqrtBlock k +
    blockLengthReal k*smoothCellMeanBias (k+1)/sqrtBlock k
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err,add_zero] using (((rectangle_log_loss_normalized c r).add hsize).add
      normalized_log_slack_tendsto).add smoothCellMeanBias_normalized_tendsto
  have hcomp : ∀ᶠ k in atTop,
      (cStar W ⟨k+1,Nat.succ_pos k⟩ ε α - blockLengthReal k*weightedCapacity W α)/sqrtBlock k ≤
        thresholdObjective α.1 (b k) + err k := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    have hth := smoothCell_threshold_weighted_ge W p₁ p₂ hp₁ hp₂ (c.code k)
      (r k).first_nonempty (r k).second_nonempty (P k) (S k) (l k) α (Nat.succ_le_succ hk)
    have hsz := div_le_div_of_nonneg_right (weighted_smoothed_cell_size_loss c r k (P k) (S k) (l k))
      (sqrtBlock_pos k).le
    unfold err b
    rw [← c.attains k]
    change (weightedLogSize α.1 (l k).1.val.card (l k).2.val.card -
      blockLengthReal k*weightedCapacity W α - Real.log (blockLengthReal k) -
        blockLengthReal k*smoothCellMeanBias (k+1))/sqrtBlock k ≤ _ at hth
    simp only [sub_div,add_div] at hth hsz ⊢
    linarith only [hth,hsz]
  let B := gaussianCoefficient (dispersion W p₁ p₂) ε α
  have htests : ∀ t > B, ∀ᶠ k in atTop,
      (cStar W ⟨k+1,Nat.succ_pos k⟩ ε α - blockLengthReal k*weightedCapacity W α)/sqrtBlock k ≤ t := by
    intro t ht
    let s := (t+B)/2
    filter_upwards [hcomp,hb s (by change B < s; dsimp [s]; linarith),
      herr.eventually (gt_mem_nhds (show 0 < t-s by dsimp [s]; linarith))] with k hcompₖ hk hE
    exact hcompₖ.trans (by linarith only [hk,hE])
  have hlower : ∀ t < -B, ∀ᶠ k in atTop,
      blockLengthReal k*(-weightedCapacity W α)+sqrtBlock k*t ≤
        -cStar W ⟨k+1,Nat.succ_pos k⟩ ε α := by
    intro t ht
    filter_upwards [htests (-t) (by linarith)] with k hk
    have h := (div_le_iff₀ (sqrtBlock_pos k)).1 hk
    linarith only [h]
  obtain ⟨s,hs,hs₀⟩ := lowerExpansion_of_eventually hlower
  refine ⟨fun k => -s k,hs.neg_left,?_⟩
  filter_upwards [hs₀] with k hk
  change _ ≤ blockLengthReal k*weightedCapacity W α + sqrtBlock k*B - s k
  linarith only [hk]

/-- Select the pairs of cells directly from an averaged characteristic-function
limit for the actual smoothed statistic. -/
theorem converseUpper_of_smoothed_cell_charFun
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂)
    (hp₁pos : ∀ a, 0 < p₁ a) (hp₂pos : ∀ b, 0 < p₂ b)
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    (hentropy : Tendsto (fun k => (partEntropy (P k)+partEntropy (S k))/sqrtBlock k) atTop (𝓝 0))
    (hcf : ∀ u : ActiveDensitySpace, Tendsto (fun k =>
      expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
          (retainedPairTags (P k) (S k))) (fun l =>
        ‖expectComplex (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) l)
            (fun z => cf ⟪(WithLp.toLp 2 (smoothCellZeta W p₁ p₂ (c.code k) (P k) (S k) l z)
              : ActiveDensitySpace),u⟫_ℝ) - charFun (multivariateGaussian 0 (dispersion W p₁ p₂)) u‖))
      atTop (𝓝 0)) :
    converseUpper W ε α p₁ p₂ := by
  let p (k : ℕ) := InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
    (retainedPairTags (P k) (S k))
  let q (k : ℕ) := pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k)
  let law (k : ℕ) := smoothCellZetaLaw W p₁ p₂ (c.code k) (r k).first_nonempty
    (r k).second_nonempty (P k) (S k)
  let loss (k : ℕ) (l : (P k).parts × (S k).parts) := partCCellSizeLoss (P k) (S k) l/sqrtBlock k
  let err (k : ℕ) (l : (P k).parts × (S k).parts) :=
    1-eventMass (q k l) (retainedSuccess (c.code k) (r k).first (r k).second)
  let ν : ProbabilityMeasure ActiveDensitySpace := ⟨multivariateGaussian 0 (dispersion W p₁ p₂),inferInstance⟩
  have hp (k : ℕ) : IsPMF (p k) :=
    (retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty).dist _
  have hq (k : ℕ) (l : (P k).parts × (S k).parts) : IsPMF (q k l) :=
    pairCellLaw_isPMF W (c.code k) (r k).first (r k).second (r k).first_nonempty (r k).second_nonempty
      (P k) (S k) l
  have hloss (k : ℕ) (l : (P k).parts × (S k).parts) : 0 ≤ loss k l :=
    div_nonneg (partCCellSizeLoss_nonneg (P k) (S k) l) (sqrtBlock_pos k).le
  have herr (k : ℕ) (l : (P k).parts × (S k).parts) : 0 ≤ err k l := by
    apply sub_nonneg.mpr
    unfold eventMass
    exact (expect_mono (g := fun _ => 1) (hq k l).nonneg
      (fun _ => by split_ifs <;> norm_num)).trans_eq (expect_const (hq k l) 1)
  have havge (k : ℕ) : expect (p k) (err k) ≤ ε.1 := by
    let μ := retainedJoint W (c.code k) (r k).first (r k).second
    let L := retainedPairTags (Y := Y) (n := k+1) (P k) (S k)
    let E := retainedSuccess (c.code k) (r k).first (r k).second
    have hμ := retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty
    have he : expect (p k) (fun l => eventMass (q k l) E) =
        eventMass μ E := by
      unfold eventMass
      have h := expect_label_rows hμ L id (fun _ z => if E z then (1:ℝ) else 0)
      simpa only [expect,mul_comm,pairCellLaw,id_eq,L,μ,p,q] using h.symm
    unfold err
    rw [expect_sub,expect_const (hp k),he]
    have hh := retainedJoint_eventMass W (c.code k) (r k).first (r k).second
    change eventMass μ E = _ at hh
    rw [hh]
    linarith only [(r k).success_ge]
  have hl : Tendsto (fun k => expect (p k) (loss k)) atTop (𝓝 0) := by
    refine hentropy.congr (fun k => ?_)
    have h := partCCellSizeLoss_expect W (c.code k) (r k).first_nonempty
      (r k).second_nonempty (P k) (S k)
    change expect (p k) (partCCellSizeLoss (P k) (S k)) = _ at h
    simp [loss,div_eq_inv_mul,expect_const_mul,h]
  have hc : ∀ u, Tendsto (fun k => expect (p k) (fun l =>
      ‖charFun (law k l : Measure ActiveDensitySpace) u-charFun (ν : Measure ActiveDensitySpace) u‖))
      atTop (𝓝 0) := by
    intro u
    unfold law smoothCellZetaLaw
    simp_rw [finiteVectorLaw_charFun]
    exact hcf u
  obtain ⟨l,_,hs,hsz,hw⟩ := select_cells_weak_limit p hp law ν loss err hloss herr
    ε.2.1.le ε.2.2.le havge hl hc
  refine converseUpper_of_smoothed_selected_cells p₁ p₂ hp₁ hp₂ hp₁pos hp₂pos c r P S l hw ?_ hsz
  intro η hη
  filter_upwards [hs η hη] with k hk
  dsimp [err] at hk
  linarith only [hk]

end
end DMMAC
