import DMMACProof.SubmissionIID
import DMMACProof.SubmissionJointRank
import DMMACProof.ConditionalGapMinor
import DMMACProof.DependentMAC
import InfoTheoryLib.Statistics.Bernoulli
import InfoTheoryLib.ChannelCoding.Product

/-! The strict i.i.d. comparison example after Proposition 2, Section II-E.
The first user's crossover probability is selected by the second input. -/
namespace DMMAC.AsymmetricExample
open InfoTheory Real Finset
noncomputable section

def η (b : Bool) : ℝ := if b then 2/5 else 1/10
def weight : Set.Ioc (0:ℝ) 1 := ⟨1/2, by norm_num, by norm_num⟩
private def bsc (r : ℝ) (a y : Bool) : ℝ := if a=y then 1-r else r

private theorem bsc_isPMF {r : ℝ} (hr : r ∈ Set.Icc 0 1) (a : Bool) : IsPMF (bsc r a) := by
  constructor
  · intro y; simp only [bsc]; split <;> linarith [hr.1,hr.2]
  · cases a <;> simp [bsc]

private theorem eta_valid (b : Bool) : η b ∈ Set.Icc 0 1 := by cases b <;> norm_num [η]

def channel : Channel Bool Bool (Bool × Bool) where
  transition x := prodDist (bsc (η x.2) x.1) (bsc (1/10) x.2)
  stochastic x := (bsc_isPMF (eta_valid x.2) x.1).prodDist (bsc_isPMF (by norm_num) x.2)

theorem positive (x y : Bool × Bool) : 0 < channel.transition x y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨u,v⟩ := y
  cases a <;> cases b <;> cases u <;> cases v <;> norm_num [channel,prodDist,bsc,η]

private theorem bool_mass {p : Bool → ℝ} (hp : IsPMF p) : p false=1-p true := by
  have h := hp.sum_eq_one
  rw [Fintype.sum_bool] at h; linarith

private theorem bool_eq {p : Bool → ℝ} (hp : IsPMF p) : p=bernoulliPMF (p true) := by
  funext b; cases b <;> simp [bernoulliPMF,bool_mass hp]

private theorem uniform_entropy : entropy binaryUniform = Real.log 2 := by
  rw [bool_eq binaryUniform_isPMF,entropy_bernoulliPMF,binaryUniform_apply]
  exact binEntropy_eq_log_two.mpr (by norm_num)

private theorem bsc_entropy {r : ℝ} (hr : r ∈ Set.Icc 0 1) (a : Bool) :
    entropy (bsc r a) = binEntropy r := by
  rw [bool_eq (bsc_isPMF hr a),entropy_bernoulliPMF]
  cases a <;> simp [bsc]

private theorem row_entropy (a b : Bool) :
    entropy (channel.transition (a,b)) = binEntropy (η b)+binEntropy (1/10) :=
  (entropy_prodDist (bsc_isPMF (eta_valid b) a) (bsc_isPMF (by norm_num) b)).trans
    (congrArg₂ (·+·) (bsc_entropy (eta_valid b) a) (bsc_entropy (by norm_num) b))

def noisyBit (r t : ℝ) := r+(1-2*r)*t
def secondBit (t : ℝ) := noisyBit (1/10) t

private theorem noisy_valid {r t : ℝ} (hr : r ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    noisyBit r t ∈ Set.Icc 0 1 := by
  unfold noisyBit
  constructor <;> nlinarith only [mul_nonneg hr.1 (sub_nonneg.mpr ht.2),
    mul_nonneg ht.1 (sub_nonneg.mpr hr.2),mul_nonneg hr.1 ht.1,
    mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr ht.2)]

theorem conditional_row {p : Bool → ℝ} (hp : IsPMF p) (b : Bool) :
    outputGivenSecond channel p b =
      prodDist (bernoulliPMF (noisyBit (η b) (p true))) (bsc (1/10) b) := by
  funext ⟨u,v⟩
  cases u <;> cases v <;> cases b <;>
    norm_num [outputGivenSecond,outDist,channel,prodDist,bsc,η,bernoulliPMF,noisyBit,bool_mass hp] <;> ring

theorem conditional_row_fair (b : Bool) :
    outputGivenSecond channel binaryUniform b = prodDist binaryUniform (bsc (1/10) b) := by
  rw [conditional_row binaryUniform_isPMF]
  congr 1
  funext u; cases u <;> simp [noisyBit,bernoulliPMF] <;> ring

theorem fair_output {q : Bool → ℝ} (hq : IsPMF q) :
    outputLaw channel binaryUniform q = prodDist binaryUniform (bernoulliPMF (secondBit (q true))) := by
  funext ⟨u,v⟩
  rw [← second_rows_average, Fintype.sum_bool,conditional_row_fair,conditional_row_fair]
  cases v <;> norm_num [prodDist,bsc,bernoulliPMF,secondBit,noisyBit,bool_mass hq] <;> ring

private theorem output_second_marginal {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    InfoTheory.dist (outputLaw channel p q) Prod.snd = bernoulliPMF (secondBit (q true)) := by
  funext y
  cases y <;> norm_num [InfoTheory.dist,Fintype.sum_prod_type,outputLaw_eq_sum,channel,bsc,prodDist,η,
    bernoulliPMF,secondBit,noisyBit,bool_mass hp,bool_mass hq] <;> ring

private theorem sum_entropy_le {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    entropy (outputLaw channel p q) ≤ log 2 + binEntropy (secondBit (q true)) := by
  let μ := outputLaw channel p q
  have hμ := outputLaw_isPMF channel hp hq
  have h := mutualInfo_nonneg hμ (Prod.fst : Bool × Bool → Bool) Prod.snd
  rw [mutualInfo_eq_add_sub hμ,entropyRV,entropyRV,entropyRV,dist_pair_fst_snd,output_second_marginal hp hq,
    entropy_bernoulliPMF] at h
  have ht := entropy_le_log_card (hμ.dist Prod.fst)
  norm_num at ht
  linarith

theorem first_info {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    macInfo₁ p q channel.transition =
      ∑ b, q b*(binEntropy (noisyBit (η b) (p true))-binEntropy (η b)) := by
  rw [macInfo₁_eq_sum hp hq channel.stochastic]
  apply sum_congr rfl
  intro b _
  rw [mutualInfoOf_eq hp (fun a => channel.stochastic (a,b))]
  change q b*(entropy (outputGivenSecond channel p b)-_) = _
  rw [conditional_row hp]
  have hv := noisy_valid (eta_valid b) ⟨hp.nonneg true,hp.le_one true⟩
  rw [entropy_prodDist (bernoulliPMF_isPMF hv.1 hv.2) (bsc_isPMF (by norm_num) b),
    entropy_bernoulliPMF,bsc_entropy (by norm_num)]
  simp_rw [row_entropy]
  rw [← sum_mul,hp.sum_eq_one,one_mul]
  ring

private theorem sum_info {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    macInfo₁₂ p q channel.transition = entropy (outputLaw channel p q) -
      ∑ b, q b*(binEntropy (η b)+binEntropy (1/10)) := by
  change mutualInfoOf (prodDist p q) channel.transition = _
  rw [mutualInfoOf_eq (hp.prodDist hq) channel.stochastic]
  change entropy (outputLaw channel p q)-_ = _
  congr 1
  simp only [Fintype.sum_prod_type,prodDist,row_entropy,mul_assoc,← mul_sum,← sum_mul,hp.sum_eq_one,one_mul]

private theorem sum_fair_max {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    macInfo₁₂ p q channel.transition ≤ macInfo₁₂ binaryUniform q channel.transition := by
  rw [sum_info hp hq,sum_info binaryUniform_isPMF hq,fair_output hq]
  have hv := noisy_valid (r := 1/10) (t := q true) (by norm_num) ⟨hq.nonneg _,hq.le_one _⟩
  change secondBit (q true) ∈ Set.Icc 0 1 at hv
  rw [entropy_prodDist binaryUniform_isPMF (bernoulliPMF_isPMF hv.1 hv.2),
    uniform_entropy,entropy_bernoulliPMF]
  exact sub_le_sub_right (sum_entropy_le hp hq) _

private theorem fair_noisy (b : Bool) : binEntropy (noisyBit (η b) (binaryUniform true)) = log 2 := by
  apply binEntropy_eq_log_two.mpr
  simp [noisyBit]; ring

private theorem strict_first {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hneq : p≠binaryUniform) :
    macInfo₁ p q channel.transition < macInfo₁ binaryUniform q channel.transition := by
  have hmass : p true ≠ 1/2 := by
    intro he
    apply hneq
    funext i; cases i <;> simp [bool_mass hp,he]
    ring
  have hstrict (b : Bool) : binEntropy (noisyBit (η b) (p true)) < Real.log 2 := by
    apply lt_of_le_of_ne binEntropy_le_log_two
    intro he
    have hn := binEntropy_eq_log_two.mp he
    cases b <;> norm_num [η,noisyBit] at hn <;> apply hmass <;> linarith
  rw [first_info hp hq,first_info binaryUniform_isPMF hq]
  simp_rw [fair_noisy]
  apply sum_lt_sum
  · exact fun b _ => mul_le_mul_of_nonneg_left (sub_le_sub_right (hstrict b).le _) (hq.nonneg b)
  · obtain ⟨b,hb,hqpos⟩ := (sum_pos_iff_of_nonneg (fun b (_ : b ∈ univ) => hq.nonneg b)).mp
      (show 0 < ∑ b, q b by rw [hq.sum_eq_one]; norm_num)
    exact ⟨b,hb,mul_lt_mul_of_pos_left (sub_lt_sub_right (hstrict b) _) hqpos⟩

theorem fair_strictly_improves {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hneq : p≠binaryUniform) :
    productObjective channel weight p q < productObjective channel weight binaryUniform q :=
  add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left (strict_first hp hq hneq) (show 0 < 1-weight.1 by norm_num [weight]))
    (mul_le_mul_of_nonneg_left (sum_fair_max hp hq) weight.2.1.le)

def delta := binEntropy (2/5) - binEntropy (1/10)
def optimalOutput := 1/(1+exp ((5/2)*delta))
def optimalMass := (5/4)*(optimalOutput-1/10)
def optimum := bernoulliPMF optimalMass

theorem delta_pos : 0 < delta := sub_pos.mpr
  (binEntropy_strictMonoOn (by norm_num : (1/10:ℝ) ∈ Set.Icc 0 (2:ℝ)⁻¹)
    (by norm_num : (2/5:ℝ) ∈ Set.Icc 0 (2:ℝ)⁻¹) (by norm_num))

private theorem delta_bound : (5/2)*delta < log 9 := by
  have hlog : (5:ℝ)*log 2 < 2*log 9 := by
    have hh := log_lt_log (show (0:ℝ)<2^5 by norm_num) (show (2:ℝ)^5<9^2 by norm_num)
    simpa only [log_pow,Nat.cast_ofNat] using hh
  have hh := binEntropy_le_log_two (p := (2/5:ℝ))
  have hs := binEntropy_nonneg (p := (1/10:ℝ)) (by norm_num) (by norm_num)
  unfold delta
  linarith

theorem output_range : 1/10 < optimalOutput ∧ optimalOutput < 1/2 := by
  have he := exp_pos ((5/2)*delta)
  have hl : exp ((5/2)*delta) < 9 := (lt_log_iff_exp_lt (by norm_num)).mp delta_bound
  have hu : 1 < exp ((5/2)*delta) := one_lt_exp_iff.mpr (by nlinarith only [delta_pos])
  unfold optimalOutput
  constructor
  · apply (lt_div_iff₀ (by linarith)).2
    linarith
  · apply (div_lt_iff₀ (by linarith)).2
    linarith

theorem mass_range : 0 < optimalMass ∧ optimalMass < 1 := by
  unfold optimalMass
  obtain ⟨hl,hu⟩ := output_range
  constructor <;> linarith

theorem optimum_isPMF : IsPMF optimum := bernoulliPMF_isPMF mass_range.1.le mass_range.2.le
theorem optimum_pos (b : Bool) : 0 < optimum b := by
  cases b <;> simp [optimum,bernoulliPMF,mass_range.1,mass_range.2]

private theorem optimal_output : secondBit optimalMass = optimalOutput := by
  unfold secondBit noisyBit optimalMass; ring

private theorem log_odds :
    log (1-optimalOutput) - log optimalOutput = (5/2)*delta := by
  have hp : 0 < optimalOutput := lt_trans (by norm_num) output_range.1
  have hq : 0 < 1-optimalOutput := by linarith [output_range.2]
  rw [← log_div hq.ne' hp.ne']
  have hc : (1-optimalOutput)/optimalOutput = exp ((5/2)*delta) := by
    unfold optimalOutput
    have h : (1:ℝ)+exp ((5/2)*delta) ≠ 0 := by positivity
    field_simp [h]; ring
  rw [hc,log_exp]

private def scalarObjective (r : ℝ) :=
  log 2 - (3/2)*binEntropy (1/10) + (1/2)*binEntropy (secondBit r)-r*delta

theorem fair_objective {q : Bool → ℝ} (hq : IsPMF q) :
    productObjective channel weight binaryUniform q = scalarObjective (q true) := by
  have hv : secondBit (q true) ∈ Set.Icc 0 1 :=
    noisy_valid (r := 1/10) (t := q true) (by norm_num) ⟨hq.nonneg _,hq.le_one _⟩
  rw [productObjective,first_info binaryUniform_isPMF hq,sum_info binaryUniform_isPMF hq,fair_output hq,
    entropy_prodDist binaryUniform_isPMF (bernoulliPMF_isPMF hv.1 hv.2),entropy_bernoulliPMF,
    uniform_entropy]
  simp_rw [fair_noisy]
  norm_num [weight,η,delta,Fintype.sum_bool,bool_mass hq,scalarObjective]
  ring

private theorem noisy_interior {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    0 < secondBit r ∧ secondBit r < 1 := by
  obtain ⟨h₁,h₂⟩ := hr
  unfold secondBit noisyBit
  constructor <;> linarith

private theorem binary_kl {y s : ℝ} (hy : y ∈ Set.Ioo 0 1) (hs : s ∈ Set.Ioo 0 1) :
    relEntropyReal (bernoulliPMF y) (bernoulliPMF s) =
      binEntropy s - binEntropy y + (y-s)*(log (1-s)-log s) := by
  have hy' : 0 < 1-y := sub_pos.mpr hy.2
  have hs' : 0 < 1-s := sub_pos.mpr hs.2
  rw [relEntropyReal,Fintype.sum_bool]
  change y*log (y/s)+(1-y)*log ((1-y)/(1-s)) = _
  rw [log_div hy.1.ne' hs.1.ne',log_div hy'.ne' hs'.ne']
  simp only [binEntropy,log_inv]
  ring

private theorem kl_deficit {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    scalarObjective optimalMass - scalarObjective r =
      (1/2)*relEntropyReal (bernoulliPMF (secondBit r)) (bernoulliPMF optimalOutput) := by
  have hy := noisy_interior hr
  have hs : optimalOutput ∈ Set.Ioo 0 1 :=
    ⟨lt_trans (by norm_num) output_range.1,lt_trans output_range.2 (by norm_num)⟩
  rw [binary_kl hy hs,log_odds]
  simp only [scalarObjective,optimal_output]
  unfold secondBit noisyBit optimalMass
  ring

private theorem scalar_max {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    scalarObjective r ≤ scalarObjective optimalMass ∧
    (scalarObjective r = scalarObjective optimalMass → r=optimalMass) := by
  have hy := noisy_interior hr
  have hs : optimalOutput ∈ Set.Ioo 0 1 :=
    ⟨lt_trans (by norm_num) output_range.1,lt_trans output_range.2 (by norm_num)⟩
  have hp := bernoulliPMF_isPMF hy.1.le hy.2.le
  have hq := bernoulliPMF_isPMF hs.1.le hs.2.le
  have hac : AbsCont (bernoulliPMF (secondBit r)) (bernoulliPMF optimalOutput) := by
    intro b hb
    cases b <;> simp [bernoulliPMF] at hb <;> linarith [hs.1,hs.2]
  have hz := kl_deficit hr
  constructor
  · linarith [relEntropyReal_nonneg hp hq hac]
  · intro he
    have hD : relEntropyReal (bernoulliPMF (secondBit r)) (bernoulliPMF optimalOutput)=0 := by linarith
    have heq := congrFun ((relEntropyReal_eq_zero_iff hp hq hac).mp hD) true
    change secondBit r = optimalOutput at heq
    unfold secondBit noisyBit at heq
    unfold optimalMass
    linarith

theorem optimizer : IsUniqueProductMaximizer channel weight binaryUniform optimum := by
  have hval : productObjective channel weight binaryUniform optimum = scalarObjective optimalMass :=
    fair_objective optimum_isPMF
  have hu {q : Bool → ℝ} (hq : IsPMF q) :
      productObjective channel weight binaryUniform q ≤ productObjective channel weight binaryUniform optimum := by
    rw [hval,fair_objective hq]
    exact (scalar_max ⟨hq.nonneg _,hq.le_one _⟩).1
  have hobj {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
      productObjective channel weight p q ≤ productObjective channel weight binaryUniform optimum := by
    by_cases he : p=binaryUniform
    · rw [he]; exact hu hq
    · exact (fair_strictly_improves hp hq he).le.trans (hu hq)
  have hatt : productObjective channel weight binaryUniform optimum = weightedCapacity channel weight := by
    apply le_antisymm (productObjective_le_weightedCapacity _ _ binaryUniform_isPMF optimum_isPMF)
    obtain ⟨p,q,hp,hq,h⟩ := (weightedCapacity_isGreatest_product channel weight).1
    rw [← h]; exact hobj hp hq
  refine ⟨binaryUniform_isPMF,optimum_isPMF,hatt,?_⟩
  intro p q hp hq he
  have heq := he.trans hatt.symm
  have hf : p=binaryUniform := by
    by_contra hn
    exact (lt_of_lt_of_le (fair_strictly_improves hp hq hn) (hu hq)).ne heq
  refine ⟨hf,?_⟩
  rw [hf,hval,fair_objective hq] at heq
  rw [bool_eq hq,(scalar_max ⟨hq.nonneg _,hq.le_one _⟩).2 heq]
  rfl

theorem gap : positiveGap channel binaryUniform optimum := by
  apply positiveGap_of_channel_minor channel binaryUniform_isPMF optimum_isPMF
    (fun _ => by norm_num) optimum_pos positive false true false true (false,false)
  norm_num [channel,prodDist,bsc,η]

private def inverseBit (r : ℝ) (a y : Bool) : ℝ :=
  (if a=y then 1-r else -r)/(1-2*r)

/-- Invert the second binary symmetric channel first. Once its input bit is
specified, the first channel uses its corresponding crossover probability. -/
theorem joint_rank : (Matrix.of channel.transition).rank = Fintype.card (Bool × Bool) := by
  let W := Matrix.of channel.transition
  let T : Matrix (Bool × Bool) (Bool × Bool) ℝ := Matrix.of fun y x =>
    inverseBit (1/10) y.2 x.2 * inverseBit (η x.2) y.1 x.1
  have ht : W*T=1 := by
    ext ⟨a,b⟩ ⟨u,v⟩
    cases a <;> cases b <;> cases u <;> cases v <;>
      norm_num [W,T,channel,bsc,η,prodDist,inverseBit,Matrix.mul_apply,Matrix.one_apply,
        Fintype.sum_prod_type]
  have hr := Matrix.rank_mul_le_left W T
  rw [ht,Matrix.rank_one] at hr
  exact le_antisymm W.rank_le_card_height hr

theorem rank : outputRankCondition channel binaryUniform optimum :=
  JointRank.outputRank channel binaryUniform_isPMF optimum_isPMF joint_rank

theorem two_use : twoUseCondition channel binaryUniform optimum :=
  JointRank.twoUse channel joint_rank binaryUniform_isPMF optimum_isPMF

theorem first_density_mean (b : Bool) :
    meanGivenSecond channel binaryUniform (fun z => infoDensity channel binaryUniform optimum z 0) b =
      log 2-binEntropy (η b) := by
  let δ : Bool → ℝ := fun c => if c=b then 1 else 0
  have hδ : IsPMF δ := ⟨fun c => by simp [δ]; split <;> norm_num,by simp [δ]⟩
  have hi := (mean_infoDensity_zero channel binaryUniform_isPMF hδ).trans
    (first_info binaryUniform_isPMF hδ)
  simp_rw [fair_noisy] at hi
  simp only [δ,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] at hi
  rw [← hi]
  simp only [meanGivenSecond,InfoTheory.expect,macJoint,jointOf,prodDist,infoDensity,Matrix.cons_val_zero,
    Fintype.sum_prod_type,mul_ite,ite_mul,Fintype.sum_bool]
  cases b <;> simp <;> ring

theorem distinct_conditional_means :
    meanGivenSecond channel binaryUniform (fun z => infoDensity channel binaryUniform optimum z 0) false ≠
    meanGivenSecond channel binaryUniform (fun z => infoDensity channel binaryUniform optimum z 0) true := by
  rw [first_density_mean,first_density_mean]
  change log 2-binEntropy (1/10) ≠ log 2-binEntropy (2/5)
  have h := delta_pos
  unfold delta at h
  linarith

theorem strict_for_every_error (ε : Set.Ioo (0:ℝ) 1) :
    gaussianCoefficient (finiteCovariance (macJoint binaryUniform optimum channel.transition)
      (infoDensity channel binaryUniform optimum)) ε weight <
    gaussianCoefficient (dispersion channel binaryUniform optimum) ε weight := by
  let f := infoDensity channel binaryUniform optimum
  let first := fun a i => meanGivenFirst channel optimum (fun z => f z i) a
  let second := fun b i => meanGivenSecond channel binaryUniform (fun z => f z i) b
  have hnn : 0 ≤ finiteCovariance binaryUniform first 0 0 := by
    have h := InfoTheory.variance_nonneg binaryUniform_isPMF.nonneg (fun a => first a 0)
    rw [variance_eq binaryUniform_isPMF,pow_two] at h
    simpa only [finiteCovariance,Matrix.of_apply,pow_two] using h
  have hsec : finiteCovariance optimum second 0 0 = optimalMass*(1-optimalMass)*delta^2 := by
    change InfoTheory.expect optimum (fun b => second b 0*second b 0) -
      InfoTheory.expect optimum (fun b => second b 0)*InfoTheory.expect optimum (fun b => second b 0) = _
    have hm (b : Bool) : second b 0=log 2-binEntropy (η b) := first_density_mean b
    simp only [InfoTheory.expect,Fintype.sum_bool,hm,η,optimum,bernoulliPMF,delta]
    norm_num
    ring
  have hpos : 0 < finiteCovariance optimum second 0 0 := by
    rw [hsec]; exact mul_pos (mul_pos mass_range.1 (sub_pos.mpr mass_range.2)) (sq_pos_of_pos delta_pos)
  obtain ⟨hle,heq⟩ := Submission.iid_coefficient_le_constantComposition_eq_iff channel weight optimizer ε
  apply lt_of_le_of_ne hle
  intro h
  rcases heq.1 h with hw | hv
  · norm_num [weight] at hw
  · have hz := congrFun (congrFun hv 0) 0
    change _ = _ - finiteCovariance binaryUniform first 0 0 - finiteCovariance optimum second 0 0 at hz
    linarith

end
end DMMAC.AsymmetricExample