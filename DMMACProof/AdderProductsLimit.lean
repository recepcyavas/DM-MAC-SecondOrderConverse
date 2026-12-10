import DMMACProof.AdderCubicFiniteBound
import DMMACProof.AdderCellPairEnergy
import DMMACProof.AdderCubicEnvelope
import DMMACProof.AdderOutputCorrelation
import DMMACProof.AdderConverseReduction

/-! The correlation-products estimate on the retained adder cells. -/
namespace DMMAC
open InfoTheory Filter Topology
open Finset hiding expect
open Classical
noncomputable section

universe u

variable {Y : Type u} [Fintype Y] [Nonempty Y] {W : Channel Bool Bool Y}
  {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

private theorem entropy_scale_le_delta {n : ℕ} (hn : 3 ≤ n) :
    partitionEntropyScale n ≤ rectDelta n := by
  have hlog : 1 ≤ Real.log (n:ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < n by omega))).2
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast hn))
  unfold partitionEntropyScale
  exact (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hlog)).trans (sqrt_le_rectDelta hn)

set_option maxHeartbeats 2000000 in
/-- Lemma 14 for the smoothed retained partitions. -/
theorem adder_products_limit (rd : BinaryAdderReadouts W) (source : ScalarHansonWrightMGF.{u})
    {p q : Bool → ℝ} (hs : IsUniqueProductMaximizer W α p q)
    (hg : positiveGap W p q) (hp : FullSupport p) (hq : FullSupport q)
    (inner : ScarlettLocalInnerBound W ε) (c : OptimalCodeSequence W ε α)
    (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    {KH KΦ : ℝ} (hKH : 0 ≤ KH) (hKΦ : 0 ≤ KΦ)
    (hb : AdderPartitionsGood p q c r P S KH KΦ) :
    Tendsto (fun k => expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
      (retainedPairTags (P k) (S k))) (fun l => ∑ i, ∑ j,
        |adderCellRows₁ (c.code k) l.1.val i j*adderCellRows₂ (c.code k) l.2.val i j|)/(k+1:ℝ))
      atTop (𝓝 0) := by
  let p₀ := 1-ε.val
  have hp₀ : 0 < p₀ := sub_pos.mpr ε.property.2
  obtain ⟨KD,hKD,hbudget⟩ := rectangle_smoothed_divergence_and_deficit_le c r hs hg hp hq inner
  obtain ⟨CF,DF,hCF,hDF,hout⟩ := adder_outputCorrelation_bound (X₁ := Bool) (X₂ := Bool) (Y := Y)
    source hp₀ hKD hKH hKΦ
  let C := 1+∑ y : Y, (|rd.productReadout y|+|rd.sumReadout y|)
  have hC : 1 ≤ C :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hRead (y : Y) : |rd.productReadout y| ≤ C ∧ |rd.sumReadout y| ≤ C := by
    have hsum := single_le_sum (f := fun y : Y => |rd.productReadout y|+|rd.sumReadout y|)
      (fun y _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ y)
    dsimp [C]
    constructor <;> linarith only [hsum,abs_nonneg (rd.productReadout y),abs_nonneg (rd.sumReadout y)]
  let M := 4*(C^2+4)
  let cV := M^4/4+64*M^5+325+8*M^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hV : 0 ≤ cV := by dsimp [cV]; positivity
  let F (n : ℕ) := rd.pairEnergyConstant*(CF*(rectBeta n*(rectDelta n*Real.log n))+
    DF*Real.sqrt ((n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n))
  have hpair : 0 ≤ rd.pairEnergyConstant := by unfold BinaryAdderReadouts.pairEnergyConstant; positivity
  have hF₀ (n : ℕ) : 0 ≤ F n := by
    have hβ : 0 ≤ rectBeta n := by unfold rectBeta; positivity
    have hΔ : 0 ≤ rectDelta n*Real.log n := smoothedRectScale_nonneg n
    dsimp [F]
    positivity
  have hF : Tendsto (fun n => rectBeta n^4*F n/(n:ℝ)) atTop (𝓝 0) := by
    have hh := ((adder_beta_budget_normalized 5).const_mul (rd.pairEnergyConstant*CF)).add
      ((adder_beta_outputNoise_rate 4).const_mul (rd.pairEnergyConstant*DF))
    simp only [mul_zero,add_zero] at hh
    exact hh.congr (fun n => by dsimp [F]; ring)
  let Θ (n : ℕ) := (KΦ/2)*(rectDelta n*Real.log n)
  let D (n : ℕ) := (KD+2*KH/p₀)*(rectDelta n*Real.log n)
  let E₁ (n : ℕ) := (n:ℝ)*(rectBeta n*rectBeta n*(4*rectEta n/p₀))
  let E₂ (n : ℕ) := (3*(n:ℝ))*(rectBeta n*(4*rectEta n/p₀))
  let V (n : ℕ) := cV*((n:ℝ)*rectBeta n^5+(n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n^3+
      (n:ℝ)*rectBeta n^3*(F n+E₂ n)+(n:ℝ)*rectBeta n^4*Θ n)
  let U (n : ℕ) := 54*(27*(2*C)^2*M^2*rectBeta n^2*D n/p₀+
    (2/27:ℝ)*F n+(2*rectBeta n)*Real.sqrt ((2*rectBeta n*(n:ℝ))*F n)+
    (4*rectBeta n)*Real.sqrt (((2*rectBeta n)^2*(n:ℝ))*(Θ n/p₀))+
    Real.sqrt (V n/p₀))+2*E₁ n
  let π (k : ℕ) := InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
    (retainedPairTags (P k) (S k))
  have hπ (k : ℕ) : IsPMF (π k) :=
    (retainedJoint_isPMF W _ (r k).first_nonempty (r k).second_nonempty).dist _
  simp_rw [← Nat.cast_succ]
  apply adder_products_limit_of_row_energy π hπ (fun k => k+1)
    (.of_forall Nat.succ_pos) (fun k l => adderCellRows₁ (c.code k) l.1.val)
    (fun k l => adderCellRows₂ (c.code k) l.2.val)
  have hU : Tendsto (fun n => U n/(n:ℝ)) atTop (𝓝 0) :=
    adder_cubic_envelope_normalized F p₀ C M cV (KΦ/2) (KD+2*KH/p₀) hp₀ hV
      (div_nonneg hKΦ (by norm_num)) (.of_forall hF₀) hF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hU.comp (tendsto_add_atTop_nat 1)) ?_ ?_
  · refine .of_forall fun k => div_nonneg (expect_nonneg (hπ k).nonneg ?_) (Nat.cast_nonneg _)
    intro l
    unfold adderRowProductEnergy adderRowSquare
    exact sum_nonneg fun i _ => mul_nonneg
      (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  · have hout' := (tendsto_add_atTop_nat 1).eventually hout
    have hβ' := (tendsto_add_atTop_nat 1).eventually (rectBeta_tendsto_top.eventually_ge_atTop 1)
    filter_upwards [hout',hβ',hbudget,hb,selectionParam_eventually,eventually_ge_atTop 2]
      with k hkout hkβ hkdiv hkpart hkη hkN
    let n := k+1
    let code := c.code k
    let A := (r k).first
    let B := (r k).second
    let μ := retainedJoint W code A B
    let lab := retainedPairTags (P k) (S k) (Y := Y) (n := n)
    let event := retainedSuccess code A B
    let prob := rectSuccess W code A B
    let δ := rectDelta n*Real.log n
    have hA := (r k).first_nonempty
    have hB := (r k).second_nonempty
    have hprob₀ : p₀ ≤ prob := (r k).success_ge
    have hprob := hp₀.trans_le hprob₀
    have hμ : IsPMF μ := retainedJoint_isPMF W code hA hB
    have hpost := successPosterior_isPMF W code hA hB hprob
    have hn : 3 ≤ n := by dsimp [n]; omega
    have hδ : 0 ≤ δ := smoothedRectScale_nonneg n
    have hD₀ : rectOutputDivergence W code A B ≤ KD*δ :=
      (le_add_of_nonneg_right (rectDeficit_nonneg (W := W) (α := α) code hA hB)).trans hkdiv
    have hFrob := hkout W code A B hA hB hprob₀ hD₀ (P k) (S k) hkpart.1 hkpart.2
    have hPair := (adderCellPairEnergy_eventMean_le rd code hA hB hprob (P k) (S k)).trans
      (mul_le_mul_of_nonneg_left hFrob hpair)
    have hPair' : expect (eventLaw μ event) (fun z =>
        adderCellOffsetEnergy code (lab z).1.val (lab z).2.val +
        adderCellPairSquares code (lab z).1.val (lab z).2.val) ≤ F n := by
      rw [expect_eventLaw]
      exact hPair
    have hO : eventMean μ event (fun z => adderCellOffsetEnergy code (lab z).1.val (lab z).2.val) ≤ F n := by
      rw [← expect_eventLaw]
      refine (expect_mono hpost.nonneg fun z => le_add_of_nonneg_right ?_).trans hPair'
      unfold adderCellPairSquares adderPairProductSquares
      positivity
    have hQ : eventMean μ event (fun z => adderCellPairSquares code (lab z).1.val (lab z).2.val) ≤ F n := by
      rw [← expect_eventLaw]
      refine (expect_mono hpost.nonneg fun z => le_add_of_nonneg_left ?_).trans hPair'
      unfold adderCellOffsetEnergy adderRowSquare
      positivity
    have hTheta : expect μ (fun z => ∑ i, (adderCellOffset (B := B) code (lab z).1.val i)^2) ≤ Θ n := by
      refine (adder_expect_offsetEnergy W code hA hB (P k) hkpart.1).trans_eq ?_
      dsimp [Θ]; ring
    have hE : KH*Real.log (n:ℝ)*partitionEntropyScale n ≤ KH*δ := by
      have he := mul_le_mul_of_nonneg_left (entropy_scale_le_delta hn)
        (mul_nonneg hKH (Real.log_natCast_nonneg n))
      dsimp [δ]
      linarith only [he, show KH*Real.log (n:ℝ)*rectDelta n = KH*(rectDelta n*Real.log n) by ring]
    have leftEntropy : entropyRV μ (fun z => cellLabel (P k) z.1.1) ≤ KH*δ := by
      unfold entropyRV
      change entropy (InfoTheory.dist μ ((cellLabel (P k)) ∘ fun z => z.1.1)) ≤ _
      rw [dist_comp_eq,firstRetainedMessage_uniform W code A B hB]
      exact hkpart.1.entropy_le.trans hE
    have rightEntropy : entropyRV μ (fun z => cellLabel (S k) z.1.2) ≤ KH*δ := by
      unfold entropyRV
      change entropy (InfoTheory.dist μ ((cellLabel (S k)) ∘ fun z => z.1.2)) ≤ _
      rw [dist_comp_eq,secondRetainedMessage_uniform W code A B hA]
      exact hkpart.2.entropy_le.trans hE
    have hD : rectOutputDivergence W code A B+entropyRV μ lab/prob ≤ D n := by
      have hent : entropyRV μ lab ≤ 2*KH*δ :=
        (entropyRV_pair_le_add hμ (fun z => cellLabel (P k) z.1.1)
          (fun z => cellLabel (S k) z.1.2)).trans (by linarith only [leftEntropy,rightEntropy])
      calc
        _ ≤ KD*δ+(2*KH*δ)/prob := add_le_add hD₀ (div_le_div_of_nonneg_right hent hprob.le)
        _ ≤ KD*δ+(2*KH*δ)/p₀ := add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hp₀ hprob₀)
        _ = _ := by dsimp [D,δ]; ring
    have htest := (congrArg (fun η => rectProductTestBound W code A B η) hkη).mp (r k).product_bound
    have hFin := adder_row_energy_finite_bound rd code hA hB hprob (P k) (S k)
      hC hRead hkβ hkpart.1 hkpart.2 htest hQ hO hTheta hD
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hpush : expect (π k) (fun l => adderCellRowEnergy code l.1.val l.2.val) =
        expect μ (fun z => adderCellRowEnergy code (lab z).1.val (lab z).2.val) := by
      simpa only [expect,mul_comm,π,μ,lab] using
        sum_dist_mul μ lab (fun l => adderCellRowEnergy code l.1.val l.2.val)
    change expect (π k) (fun l => adderCellRowEnergy code l.1.val l.2.val) ≤ U n
    rw [hpush]
    refine hFin.trans ?_
    change 54*(27*(2*C)^2*M^2*rectBeta n^2*D n/prob+
      (2/27:ℝ)*F n+(2*rectBeta n)*Real.sqrt ((2*rectBeta n*(n:ℝ))*F n)+
      (4*rectBeta n)*Real.sqrt (((2*rectBeta n)^2*(n:ℝ))*(Θ n/prob))+
      Real.sqrt ((cV*((n:ℝ)*rectBeta n^5+(n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n^3+
        (n:ℝ)*rectBeta n^3*(F n+(3*(n:ℝ))*(rectBeta n*(4*rectEta n/prob)))+
        (n:ℝ)*rectBeta n^4*Θ n))/prob))+
      2*((n:ℝ)*(rectBeta n*rectBeta n*(4*rectEta n/prob))) ≤ U n
    have hβ₀ : 0 ≤ rectBeta n := zero_le_one.trans hkβ
    have hΘ₀ : 0 ≤ Θ n := mul_nonneg (div_nonneg hKΦ (by norm_num)) hδ
    have hD₀' : 0 ≤ D n := by dsimp [D]; positivity
    have hη₀ : 0 ≤ rectEta n := by unfold rectEta; positivity
    have hF₀' := hF₀ n
    have hC₀ := zero_le_one.trans hC
    have hR : 4*rectEta n/prob ≤ 4*rectEta n/p₀ :=
      div_le_div_of_nonneg_left (by positivity) hp₀ hprob₀
    have hDiv (x : ℝ) (hx : 0 ≤ x) : x/prob ≤ x/p₀ :=
      div_le_div_of_nonneg_left hx hp₀ hprob₀
    dsimp [U,V,E₁,E₂]
    gcongr <;> first | assumption | positivity | exact hDiv _ (by positivity)

end
end DMMAC
