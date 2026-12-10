import DMMACProof.AdderCubicCell
import DMMACProof.OutputCorrelation
import DMMACProof.RetainedPartitionLaw
import DMMACProof.SuccessFibers

/-! The two-position estimates and the one-position cell offsets in Lemma 14. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
  {W : Channel Bool Bool Y}

private theorem expect_via_dist_adder {Ω I : Type*} [Fintype Ω] [Fintype I]
    (p : Ω → ℝ) (Z : Ω → I) (f : I → ℝ) :
    expect (InfoTheory.dist p Z) f = expect p (fun z => f (Z z)) := by
  simpa only [expect,mul_comm] using sum_dist_mul p Z f

private theorem expect_outputLaw_readout (p q : Bool → ℝ) (f : Y → ℝ) :
    expect (outputLaw W p q) f =
      expect (prodDist p q) (fun x => expect (W.transition x) f) := by
  rw [outputLaw_eq_marginal,expect_via_dist_adder,macJoint,finite_joint_expect]

private theorem expect_binary_bit (p : Bool → ℝ) : expect p binaryValue = p true := by
  simp [expect,binaryValue]

private theorem product_bit_means {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    expect (prodDist p q) (fun x => binaryValue x.1+binaryValue x.2) = p true+q true ∧
    expect (prodDist p q) (fun x => binaryValue x.1*binaryValue x.2) = p true*q true := by
  constructor
  · rw [expect_add,expect_prod_fst,expect_prod_fst]
    simp_rw [expect_const hq,expect_binary_bit]
    rw [expect_const hp]
  · rw [expect_prod_fst]
    simp_rw [expect_const_mul,expect_binary_bit]
    have he : (fun a => binaryValue a*q true) = fun a => q true*binaryValue a :=
      funext fun _ => mul_comm _ _
    rw [he,expect_const_mul,expect_binary_bit,mul_comm]

private theorem outputLaw_readout_means (r : BinaryAdderReadouts W)
    {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    expect (outputLaw W p q) r.sumReadout = p true+q true ∧
    expect (outputLaw W p q) r.productReadout = p true*q true := by
  have hs (x : Bool × Bool) : expect (W.transition x) r.sumReadout =
      binaryValue x.1+binaryValue x.2 := r.sumMean x.1 x.2
  have ht (x : Bool × Bool) : expect (W.transition x) r.productReadout =
      binaryValue x.1*binaryValue x.2 := r.productMean x.1 x.2
  simp_rw [expect_outputLaw_readout,hs,ht]
  exact product_bit_means hp hq

private theorem outputLaw_anchor_mean (r : BinaryAdderReadouts W)
    {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) (a : ℝ) :
    expect (outputLaw W p q) (r.anchor a 0) =
      p true*q true-a*(p true+q true)+a^2 := by
  obtain ⟨hSum,hProd⟩ := outputLaw_readout_means r hp hq
  unfold BinaryAdderReadouts.anchor
  simp only [expect_add,expect_sub,expect_const_mul,
    expect_const (outputLaw_isPMF W hp hq),hSum,hProd,add_zero]

private theorem outputLaw_centered_sum_mean (r : BinaryAdderReadouts W)
    {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    expect (outputLaw W p q) (r.centeredSum (p true) (q true)) = 0 := by
  unfold BinaryAdderReadouts.centeredSum
  rw [expect_sub,expect_sub,expect_const (outputLaw_isPMF W hp hq),
    expect_const (outputLaw_isPMF W hp hq),(outputLaw_readout_means r hp hq).1]
  ring

omit [Nonempty Y] in
private theorem expect_prod_output_pair (R : Fin n → Y → ℝ) (hR : ∀ i, IsPMF (R i))
    {s t : Fin n} (hst : s≠t) (f g : Y → ℝ) :
    expect (prodPMF R) (fun y => f (y s)*g (y t)) = expect (R s) f*expect (R t) g := by
  simpa [expect,prodPMF,mul_comm,hst] using sum_prod_mul_apply_mul_apply hR s t f g

private theorem pairCell_output_pair_expect (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) (l : P.parts × S.parts)
    {s t : Fin n} (hst : s≠t) (f g : Y → ℝ) :
    expect (pairCellLaw W c A B P S l) (fun z => f (z.2 s)*g (z.2 t)) =
      expect (prodDist (cellUniform l.1.val) (cellUniform l.2.val)) (fun m =>
        expect (W.transition (c.enc₁ m.1.val s,c.enc₂ m.2.val s)) f*
        expect (W.transition (c.enc₁ m.1.val t,c.enc₂ m.2.val t)) g) := by
  rw [pairCellLaw_eq_joint W c A B hA hB,finite_joint_expect]
  congr 1
  funext m
  exact expect_prod_output_pair _ (fun _ => W.stochastic _) hst f g

private theorem anchor_second_mean (r : BinaryAdderReadouts W) (a b : ℝ) (x z : Bool) :
    expect (W.transition (x,z)) (r.anchor b 0) =
      adderCenteredReadout₂ (binaryValue x-a) (binaryValue z-b) (b-a) := by
  rw [r.anchor_mean b a 0 x z]
  unfold adderCenteredReadout₁ adderCenteredReadout₂
  ring

/-- Contract one time block of the output covariance with two readouts. -/
def adderOutputBlockReadout (F : Matrix (Fin n × Y) (Fin n × Y) ℝ)
    (s t : Fin n) (f g : Y → ℝ) : ℝ :=
  ∑ a, ∑ b, (f a*g b)*F (s,a) (t,b)

private theorem covariance_readout_linear {Ω I : Type*} [Fintype Ω] [Fintype I]
    (p : Ω → ℝ) (V U : Ω → I → ℝ) (f g : I → ℝ) :
    (∑ i, ∑ j, (f i*g j)*(expect p (fun z => V z i*U z j)-
        expect p (fun z => V z i)*expect p (fun z => U z j))) =
      expect p (fun z => (∑ i, f i*V z i)*(∑ j, g j*U z j)) -
      expect p (fun z => ∑ i, f i*V z i)*expect p (fun z => ∑ j, g j*U z j) := by
  have hFirst : expect p (fun z => (∑ i, f i*V z i)*(∑ j, g j*U z j)) =
      ∑ i, ∑ j, (f i*g j)*expect p (fun z => V z i*U z j) := by
    simp_rw [sum_mul_sum,expect_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [← expect_const_mul]
    congr 1
    funext z
    ring
  have hSecond : expect p (fun z => ∑ i, f i*V z i)*expect p (fun z => ∑ j, g j*U z j) =
      ∑ i, ∑ j, (f i*g j)*(expect p (fun z => V z i)*expect p (fun z => U z j)) := by
    simp_rw [expect_sum,expect_const_mul,sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hFirst,hSecond]
  simp_rw [mul_sub,sum_sub_distrib]

private theorem covariance_remove_constants {Ω : Type*} [Fintype Ω]
    {p : Ω → ℝ} (hp : IsPMF p) (f g : Ω → ℝ) (u v : ℝ) :
    expect p (fun z => (f z-u)*(g z-v)) -
      expect p (fun z => f z-u)*expect p (fun z => g z-v) =
      expect p (fun z => f z*g z)-expect p f*expect p g := by
  have h : (fun z => (f z-u)*(g z-v)) =
      fun z => f z*g z-u*g z-v*f z+u*v := by funext z; ring
  rw [h]
  simp only [expect_add,expect_sub,expect_const_mul,expect_const hp]
  ring

private theorem output_indicator_readout (c : Code Bool Bool Y n M₁ M₂)
    (s : Fin n) (f : Y → ℝ) (y : Fin n → Y) :
    (∑ a, f a*outputIndicator W c A B y (s,a)) =
      f (y s)-(∑ a, f a*outputLaw W (rectInput₁ c A s) (rectInput₂ c B s) a) := by
  simp [outputIndicator,centeredIndicatorStack,WithLp.ofLp_toLp,mul_sub,mul_ite,sum_sub_distrib]

private theorem adderOutputBlockReadout_eq (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) (l : P.parts × S.parts)
    {s t : Fin n} (hst : s≠t) (f g : Y → ℝ) :
    adderOutputBlockReadout (outputOffCov W c A B P S l) s t f g =
      expect (pairCellLaw W c A B P S l) (fun z => f (z.2 s)*g (z.2 t)) -
      expect (pairCellLaw W c A B P S l) (fun z => f (z.2 s))*
        expect (pairCellLaw W c A B P S l) (fun z => g (z.2 t)) := by
  let p := pairCellLaw W c A B P S l
  let V := fun (z : RectangleObservation A B Y n) a => outputIndicator W c A B z.2 (s,a)
  let U := fun (z : RectangleObservation A B Y n) a => outputIndicator W c A B z.2 (t,a)
  have hcov : adderOutputBlockReadout (outputOffCov W c A B P S l) s t f g =
      ∑ i, ∑ j, (f i*g j)*(expect p (fun z => V z i*U z j)-
        expect p (fun z => V z i)*expect p (fun z => U z j)) := by
    simp [adderOutputBlockReadout,outputOffCov,offBlock,hst,finiteCovariance,p,V,U]
  rw [hcov,covariance_readout_linear]
  simp_rw [V,U,output_indicator_readout]
  exact covariance_remove_constants (pairCellLaw_isPMF W c A B hA hB P S l) _ _ _ _

/-- Equations (omega_cov) and (omega_cov2), as contractions of the actual
off-diagonal output covariance against the centered readouts. -/
theorem adderCellPairReadoutCovariances (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) {s t : Fin n} (hst : s≠t) :
    let J := l.1.val
    let K := l.2.val
    let a := adderCellProb₁ c J
    let b := adderCellProb₂ c K
    let F := outputOffCov W c A B P S l
    adderOutputBlockReadout F s t (r.anchor (a s) 0) (r.anchor (b t) 0) =
      adderCellRows₁ c J s t*adderCellRows₂ c K s t ∧
    adderOutputBlockReadout F s t (r.anchor (a s) 0) (r.centeredSum (a t) (b t)) =
      adderCellDeviation c J K s*adderCellRows₁ c J s t := by
  intro J K a b F
  have hJ : J.Nonempty := P.nonempty_of_mem_parts l.1.property
  have hK : K.Nonempty := S.nonempty_of_mem_parts l.2.property
  have pJ (i : Fin n) := cellInput₁_isPMF c hJ i
  have pK (i : Fin n) := cellInput₂_isPMF c hK i
  have hMean (i : Fin n) (f : Y → ℝ) :
      expect (pairCellLaw W c A B P S l) (fun z => f (z.2 i)) =
        expect (outputLaw W (cellInput₁ c J i) (cellInput₂ c K i)) f := by
    rw [← expect_via_dist_adder (pairCellLaw W c A B P S l)
      (fun z : RectangleObservation A B Y n => z.2 i) f,pairCell_output_dist W c A B hA hB P S l]
    rfl
  have h₁ : expect (pairCellLaw W c A B P S l) (fun z => r.anchor (a s) 0 (z.2 s)) = 0 := by
    rw [hMean,outputLaw_anchor_mean r (pJ s) (pK s)]
    dsimp [a,adderCellProb₁]
    ring
  have h₂ : expect (pairCellLaw W c A B P S l) (fun z => r.anchor (b t) 0 (z.2 t)) = 0 := by
    rw [hMean,outputLaw_anchor_mean r (pJ t) (pK t)]
    dsimp [b,adderCellProb₂]
    ring
  have hsum : expect (pairCellLaw W c A B P S l) (fun z => r.centeredSum (a t) (b t) (z.2 t)) = 0 := by
    rw [hMean]
    exact outputLaw_centered_sum_mean r (pJ t) (pK t)
  let X := binaryCenteredCellWord J (fun i : A => c.enc₁ i.val)
  let Z := binaryCenteredCellWord K (fun j : B => c.enc₂ j.val)
  have hrow₁ : adderCellRows₁ c J s t = centeredScalarCov (cellUniform J) X s t := by
    simp [adderCellRows₁,binaryCellOffDiag_apply,hst,binaryCellCov,X]
  have hrow₂ : adderCellRows₂ c K s t = centeredScalarCov (cellUniform K) Z s t := by
    simp [adderCellRows₂,binaryCellOffDiag_apply,hst,binaryCellCov,Z]
  have hX : ∀ i, expect (cellUniform J) (fun m => X m i) = 0 :=
    binaryCenteredCellWord_mean J hJ _
  have hZ : ∀ i, expect (cellUniform K) (fun m => Z m i) = 0 :=
    binaryCenteredCellWord_mean K hK _
  constructor
  · change adderOutputBlockReadout (outputOffCov W c A B P S l) s t _ _ = _
    rw [adderOutputBlockReadout_eq c hA hB P S l hst,h₁,h₂,zero_mul,sub_zero,
      pairCell_output_pair_expect c hA hB P S l hst,hrow₁,hrow₂]
    simp_rw [r.anchor_mean (a s) (b s) 0,anchor_second_mean r (a t) (b t),add_zero]
    exact adder_readout_pair_product (cellUniform J) (cellUniform K) X Z (b s-a s) (b t-a t) s t hX hZ
  · change adderOutputBlockReadout (outputOffCov W c A B P S l) s t _ _ = _
    rw [adderOutputBlockReadout_eq c hA hB P S l hst,h₁,hsum,zero_mul,sub_zero,
      pairCell_output_pair_expect c hA hB P S l hst,hrow₁]
    simp_rw [r.anchor_mean (a s) (b s) 0,r.centeredSum_mean,add_zero]
    exact adder_readout_pair_offset (cellUniform J) (cellUniform_isPMF K hK) X Z (b s-a s) s t hX hZ

def BinaryAdderReadouts.pairBound (r : BinaryAdderReadouts W) : ℝ :=
  2 + ∑ y, (|r.sumReadout y|+|r.productReadout y|)

theorem BinaryAdderReadouts.pairBound_nonneg (r : BinaryAdderReadouts W) : 0 ≤ r.pairBound := by
  unfold BinaryAdderReadouts.pairBound
  positivity

private theorem readout_point_bound (r : BinaryAdderReadouts W) (y : Y) :
    |r.sumReadout y|+|r.productReadout y| ≤ ∑ z, (|r.sumReadout z|+|r.productReadout z|) :=
  single_le_sum (f := fun z => |r.sumReadout z|+|r.productReadout z|)
    (fun z _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ y)

private theorem anchor_point_bound (r : BinaryAdderReadouts W) {a : ℝ}
    (h₀ : 0 ≤ a) (h₁ : a ≤ 1) (y : Y) : |r.anchor a 0 y| ≤ r.pairBound := by
  have ha : |a| ≤ 1 := by rwa [abs_of_nonneg h₀]
  have hs := pow_le_pow_left₀ h₀ h₁ 2
  have hp := readout_point_bound r y
  simp only [BinaryAdderReadouts.anchor,add_zero,BinaryAdderReadouts.pairBound]
  refine (abs_add_le _ _).trans ?_
  have h := abs_sub_le (r.productReadout y) 0 (a*r.sumReadout y)
  simp only [sub_zero,zero_sub,abs_neg,abs_mul] at h
  have hm := mul_le_mul_of_nonneg_right ha (abs_nonneg (r.sumReadout y))
  rw [abs_of_nonneg (sq_nonneg a)]
  linarith only [h,hm,hs,hp]

private theorem centeredSum_point_bound (r : BinaryAdderReadouts W) {a b : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) (y : Y) :
    |r.centeredSum a b y| ≤ r.pairBound := by
  have h₁ := abs_sub_le (r.sumReadout y-a) 0 b
  have h₂ := abs_sub_le (r.sumReadout y) 0 a
  simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg ha₀,abs_of_nonneg hb₀] at h₁ h₂
  simp only [BinaryAdderReadouts.centeredSum,BinaryAdderReadouts.pairBound]
  linarith only [h₁,h₂,ha₁,hb₁,readout_point_bound r y,abs_nonneg (r.productReadout y)]

omit [Nonempty Y] in
private theorem adderOutputBlockReadout_sq_le (F : Matrix (Fin n × Y) (Fin n × Y) ℝ)
    (s t : Fin n) (f g : Y → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ y, |f y| ≤ C) (hg : ∀ y, |g y| ≤ C) :
    (adderOutputBlockReadout F s t f g)^2 ≤
      ((Fintype.card Y:ℝ)^2*C^4)*quadFrobSq (timeBlock F s t) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Y × Y))
    (fun ab => f ab.1*g ab.2) (fun ab => F (s,ab.1) (t,ab.2))
  have hb :
      (∑ ab : Y × Y, (f ab.1*g ab.2)^2) ≤ (Fintype.card Y:ℝ)^2*C^4 := by
    calc
      _ ≤ ∑ _ : Y × Y, C^4 := sum_le_sum fun ab _ => by
        have ha := mul_le_mul (hf ab.1) (hg ab.2) (abs_nonneg _) hC
        rw [← abs_mul] at ha
        have hsq := pow_le_pow_left₀ (abs_nonneg _) ha 2
        rw [sq_abs] at hsq
        exact hsq.trans_eq (by ring)
      _ = _ := by simp [Fintype.card_prod,pow_two]
  simp only [adderOutputBlockReadout,quadFrobSq,Fintype.sum_prod_type,timeBlock,Matrix.of_apply] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right
    (by simpa only [Fintype.sum_prod_type] using hb) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))

def BinaryAdderReadouts.pairEnergyConstant (r : BinaryAdderReadouts W) : ℝ :=
  2*((Fintype.card Y:ℝ)^2*r.pairBound^4)

/-- Equation (pair_sum), with a single constant independent of the cell and blocklength. -/
theorem adderCellPairEnergy_le (r : BinaryAdderReadouts W) (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) (l : P.parts × S.parts) :
    adderCellOffsetEnergy c l.1.val l.2.val + adderCellPairSquares c l.1.val l.2.val ≤
      r.pairEnergyConstant*quadFrobSq (outputOffCov W c A B P S l) := by
  let J := l.1.val
  let K := l.2.val
  let a := adderCellProb₁ c J
  let b := adderCellProb₂ c K
  let F := outputOffCov W c A B P S l
  let C := (Fintype.card Y:ℝ)^2*r.pairBound^4
  have ha (s : Fin n) := cellInput₁_isPMF c (P.nonempty_of_mem_parts l.1.property) s
  have hb (s : Fin n) := cellInput₂_isPMF c (S.nonempty_of_mem_parts l.2.property) s
  have hAnchor₁ (s : Fin n) := anchor_point_bound r ((ha s).nonneg true) ((ha s).le_one true)
  have hAnchor₂ (s : Fin n) := anchor_point_bound r ((hb s).nonneg true) ((hb s).le_one true)
  have hSum (t : Fin n) := centeredSum_point_bound r
    ((ha t).nonneg true) ((ha t).le_one true) ((hb t).nonneg true) ((hb t).le_one true)
  have hz₁ (s : Fin n) : adderCellRows₁ c J s s = 0 := by simp [adderCellRows₁,binaryCellOffDiag_apply]
  have hpoint (s t : Fin n) :
      (adderCellDeviation c J K s)^2*(adderCellRows₁ c J s t)^2 +
        (adderCellRows₁ c J s t*adderCellRows₂ c K s t)^2 ≤ 2*C*quadFrobSq (timeBlock F s t) := by
    by_cases hst : s=t
    · subst t
      have hn : 0 ≤ 2*C*quadFrobSq (timeBlock F s s) :=
        mul_nonneg (by dsimp [C]; positivity) (quadFrobSq_nonneg _)
      simpa [hz₁] using hn
    · obtain ⟨h₁,h₂⟩ := adderCellPairReadoutCovariances r c hA hB P S l hst
      have hv₁ := adderOutputBlockReadout_sq_le F s t
        (r.anchor (a s) 0) (r.anchor (b t) 0) r.pairBound_nonneg (hAnchor₁ s) (hAnchor₂ t)
      have hv₂ := adderOutputBlockReadout_sq_le F s t
        (r.anchor (a s) 0) (r.centeredSum (a t) (b t)) r.pairBound_nonneg (hAnchor₁ s) (hSum t)
      change adderOutputBlockReadout F s t _ _ = _ at h₁ h₂
      rw [h₁] at hv₁
      rw [h₂,mul_pow] at hv₂
      exact (add_le_add hv₂ hv₁).trans_eq (by dsimp [C]; ring)
  change adderCellOffsetEnergy c J K+adderCellPairSquares c J K ≤ 2*C*quadFrobSq F
  rw [quadFrobSq_blocks]
  simp only [adderCellOffsetEnergy,adderCellPairSquares,adderRowSquare,adderPairProductSquares,
    mul_sum,← sum_add_distrib]
  exact sum_le_sum fun s _ => sum_le_sum fun t _ => hpoint s t

/-- Take the expectation of the finite two-position estimate under the
success-conditioned retained experiment. -/
theorem adderCellPairEnergy_eventMean_le (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) :
    let μ := retainedJoint W c A B
    let ok := retainedSuccess c A B
    eventMean μ ok (fun z =>
      adderCellOffsetEnergy c (retainedPairTags P S z).1.val (retainedPairTags P S z).2.val +
      adderCellPairSquares c (retainedPairTags P S z).1.val (retainedPairTags P S z).2.val) ≤
      r.pairEnergyConstant*eventMean μ ok (fun z =>
        quadFrobSq (outputOffCov W c A B P S (retainedPairTags P S z))) := by
  intro μ ok
  simp only [← expect_eventLaw]
  rw [← expect_const_mul]
  apply expect_mono (successPosterior_isPMF W c hA hB hp).nonneg
  intro z
  exact adderCellPairEnergy_le r c hA hB P S (retainedPairTags P S z)

/-- The mean of the raw anchor in its pair of cells, relative to the
retained output reference, is exactly the offset in (theta0). -/
theorem adderCellOffset_eq_readout_mean (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (t : Fin n) :
    expect (pairCellLaw W c A B P S l) (fun z => adderCellAnchorRaw r c l.1.val t (z.2 t)) -
      expect (outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)) (adderCellAnchorRaw r c l.1.val t) =
      adderCellOffset (B := B) c l.1.val t := by
  let a := adderCellProb₁ c l.1.val t
  have h (p q : Bool → ℝ) (hp : IsPMF p) (hq : IsPMF q) :
      expect (outputLaw W p q) (adderCellAnchorRaw r c l.1.val t) =
        p true*q true-a*(p true+q true) := by
    unfold adderCellAnchorRaw
    rw [expect_sub,expect_const_mul,(outputLaw_readout_means r hp hq).1,
      (outputLaw_readout_means r hp hq).2]
  have hJ := P.nonempty_of_mem_parts l.1.property
  have hK := S.nonempty_of_mem_parts l.2.property
  rw [← expect_via_dist_adder (pairCellLaw W c A B P S l)
    (fun z : RectangleObservation A B Y n => z.2 t) (adderCellAnchorRaw r c l.1.val t),
    pairCell_output_dist W c A B hA hB P S l]
  change expect (outputLaw W (cellInput₁ c l.1.val t) (cellInput₂ c l.2.val t)) _ - _ = _
  rw [h _ _ (cellInput₁_isPMF c hJ t) (cellInput₂_isPMF c hK t),
    h _ _ (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)]
  unfold adderCellOffset
  dsimp [a,adderCellProb₁]
  ring

private theorem adder_cellMean_coordinate {M I : Type*} [Fintype I]
    (J : Finset M) (hJ : J.Nonempty) (word : M → Fin n → I) (p : Fin n → I → ℝ)
    (t : Fin n) (i : I) :
    cellMean J (centeredIndicatorStack word p) (t,i) = cellSymbolPMF J word t i-p t i := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin n × I) => v (t,i))
    (centered_residual_eq J hJ word p hJ.choose)
  change ((if word hJ.choose t = i then (1:ℝ) else 0)-p t i)-
      (cellMean J (centeredIndicatorStack word p)).ofLp (t,i) =
    (if word hJ.choose t = i then 1 else 0)-cellSymbolPMF J word t i at h
  linarith only [h]

/-- The squared offsets cost at most half of the first cell mean energy. -/
theorem adderCellOffset_sum_sq_le (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (J : Finset A) (hJ : J.Nonempty) :
    (∑ t, (adderCellOffset (B := B) c J t)^2) ≤
      (1/2:ℝ)*‖cellMean J (centeredIndicatorStack (fun m : A => c.enc₁ m.val) (rectInput₁ c A))‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro t _
  let a := adderCellProb₁ c J t
  let p := rectInput₁ c A t
  let q := rectInput₂ c B t
  have ha := cellInput₁_isPMF c hJ t
  have hp := rectInput₁_isPMF c A hA t
  have hq := rectInput₂_isPMF c B hB t
  have hbound : |q true-a| ≤ 1 := by
    apply abs_le.mpr
    have ha₀ : 0 ≤ a := ha.nonneg true
    have ha₁ : a ≤ 1 := ha.le_one true
    constructor <;> linarith only [ha₀,ha₁,hq.nonneg true,hq.le_one true]
  rw [Fintype.sum_bool]
  simp_rw [adder_cellMean_coordinate J hJ]
  change ((a-p true)*(q true-a))^2 ≤
    (1/2:ℝ)*((a-p true)^2+(cellInput₁ c J t false-p false)^2)
  have hpa := ha.sum_eq_one
  have hpp := hp.sum_eq_one
  rw [Fintype.sum_bool] at hpa hpp
  have hfalse : cellInput₁ c J t false-p false = -(a-p true) := by
    change p true+p false = 1 at hpp
    change a+cellInput₁ c J t false = 1 at hpa
    linarith only [hpa,hpp]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hbound 2
  rw [sq_abs,one_pow] at hsq
  rw [mul_pow,hfalse,neg_sq]
  exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg (a-p true))).trans_eq (by ring)

/-- Apply the pointwise offset bound and the first codebook's mean budget. -/
theorem adder_expect_offsetEnergy (W : Channel Bool Bool Y) (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    {L : A → Fin 2 → ℝ} {KH KΦ : ℝ}
    (hP : CodebookPartitionBounds n (fun m : A => c.enc₁ m.val) (rectInput₁ c A) L KH KΦ P) :
    expect (retainedJoint W c A B) (fun z =>
      ∑ t, (adderCellOffset (B := B) c (P.part z.1.1) t)^2) ≤ (1/2:ℝ)*(KΦ*rectDelta n) := by
  let : Nonempty A := hA.coe_sort
  let g (m : A) := ‖cellMean (P.part m)
    (centeredIndicatorStack (fun j : A => c.enc₁ j.val) (rectInput₁ c A))‖^2
  let μ := retainedJoint W c A B
  have hmean : expect μ (fun z => g z.1.1) ≤ KΦ*rectDelta n := by
    rw [← expect_via_dist_adder μ (fun z => z.1.1) g,firstRetainedMessage_uniform W c A B hB]
    simpa only [g,uniform_cell_conditional_mean] using hP.mean_le
  calc
    _ ≤ expect μ (fun z => (1/2:ℝ)*g z.1.1) := expect_mono (retainedJoint_isPMF W c hA hB).nonneg
      (fun z => adderCellOffset_sum_sq_le c hA hB _ (P.nonempty_of_mem_parts (cellLabel P z.1.1).property))
    _ ≤ _ := by rw [expect_const_mul]; exact mul_le_mul_of_nonneg_left hmean (by norm_num)

end
end DMMAC
