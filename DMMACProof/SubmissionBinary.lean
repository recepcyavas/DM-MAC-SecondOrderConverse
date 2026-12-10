import DMMACProof.AdderExampleCapacity
import DMMACProof.ConditionalGapMinor
import InfoTheoryLib.Entropy.Concavity

/-! Section II-E, Proposition 1 of v9.0.4. The input and both noise coordinates
are bits. Noise coordinates in one use may be dependent. -/
namespace DMMAC.BinaryAdditive

open InfoTheory Finset
open scoped BigOperators

noncomputable section

abbrev Pair := Bool × Bool
variable {e : Pair → ℝ}

/-- Marginals of the joint noise distribution. -/
def firstNoise (e : Pair → ℝ) (a : Bool) := ∑ b, e (a,b)
def secondNoise (e : Pair → ℝ) (b : Bool) := ∑ a, e (a,b)

def channel (he : IsPMF e) : Channel Bool Bool Pair where
  transition x y := e (x.1.xor y.1,x.2.xor y.2)
  stochastic := by
    rintro ⟨a,b⟩
    refine ⟨fun y => he.nonneg _, ?_⟩
    have hs := he.sum_eq_one
    simp only [Fintype.sum_prod_type,Fintype.sum_bool] at hs ⊢
    cases a <;> cases b <;> simp [Bool.xor] <;> linarith

variable (he : IsPMF e)

include he in
private theorem noise_sum :
    e (false,false) + e (false,true) + e (true,false) + e (true,true) = 1 := by
  have h := he.sum_eq_one
  simp only [Fintype.sum_prod_type,Fintype.sum_bool] at h
  linarith

private theorem bit_sum {p : Bool → ℝ} (hp : IsPMF p) : p true = 1 - p false := by
  have h := hp.sum_eq_one
  rw [Fintype.sum_bool] at h
  linarith

theorem output_uniform : outputLaw (channel he) binaryUniform binaryUniform = uniformPMF Pair := by
  funext ⟨a,b⟩
  cases a <;> cases b <;> norm_num [outputLaw_eq_sum,channel,uniformPMF,Bool.xor,Pair] <;>
    linarith [noise_sum he]

theorem first_output_bias {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    (∑ b, outputLaw (channel he) p q (false,b)) - 1/2 =
      (2*p false-1)*(firstNoise e false-1/2) := by
  simp [outputLaw_eq_sum,channel,firstNoise,Bool.xor,bit_sum hp,bit_sum hq]
  linear_combination (1-p false)*noise_sum he

theorem second_output_bias {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    (∑ a, outputLaw (channel he) p q (a,false)) - 1/2 =
      (2*q false-1)*(secondNoise e false-1/2) := by
  simp [outputLaw_eq_sum,channel,secondNoise,Bool.xor,bit_sum hp,bit_sum hq]
  linear_combination (1-q false)*noise_sum he

private theorem fair_of_bias {p : Bool → ℝ} (hp : IsPMF p) {t : ℝ} (ht : t ≠ 1/2)
    (h : 0 = (2*p false-1)*(t-1/2)) : p = binaryUniform := by
  have ha := (mul_eq_zero.mp h.symm).resolve_right (sub_ne_zero.mpr ht)
  funext a
  cases a <;> simp [bit_sum hp] <;> linarith

theorem unique_inputs_of_uniform_output {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (h₁ : firstNoise e false ≠ 1/2) (h₂ : secondNoise e false ≠ 1/2)
    (h : outputLaw (channel he) p q = uniformPMF Pair) :
    p = binaryUniform ∧ q = binaryUniform := by
  have ha := first_output_bias he hp hq
  have hb := second_output_bias he hp hq
  rw [h] at ha hb
  norm_num [Pair,uniformPMF] at ha hb
  exact ⟨fair_of_bias hp h₁ (mul_eq_zero.mpr ha).symm, fair_of_bias hq h₂ (mul_eq_zero.mpr hb).symm⟩

theorem gap (hpos : ∀ x, 0 < e x) (hdep : e ≠ prodDist (firstNoise e) (secondNoise e)) :
    positiveGap (channel he) binaryUniform binaryUniform := by
  apply positiveGap_of_channel_minor _ binaryUniform_isPMF binaryUniform_isPMF
    (fun _ => by norm_num) (fun _ => by norm_num) (fun x y => hpos _)
    false true false true (false,false)
  intro hz
  change e (false,false)*e (true,true) = e (false,true)*e (true,false) at hz
  apply hdep
  funext ⟨a,b⟩
  cases a <;> cases b <;> simp [prodDist,firstNoise,secondNoise]
  · linear_combination -e (false,false)*noise_sum he + hz
  · linear_combination -e (false,true)*noise_sum he - hz
  · linear_combination -e (true,false)*noise_sum he - hz
  · linear_combination -e (true,true)*noise_sum he + hz

private theorem row_entropy (x : Pair) : entropy ((channel he).transition x) = entropy e := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;>
    simp [entropy_eq_sum_negMulLog,channel,Fintype.sum_prod_type,Bool.xor] <;> ring

private theorem sum_information {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    macInfo₁₂ p q (channel he).transition = entropy (outputLaw (channel he) p q) - entropy e := by
  change mutualInfoOf (prodDist p q) _ = _
  rw [mutualInfoOf_eq (hp.prodDist hq) (channel he).stochastic]
  simp_rw [row_entropy]
  rw [← sum_mul,(hp.prodDist hq).sum_eq_one,one_mul]
  rfl

private theorem flip_entropy (r : Pair → ℝ) :
    entropy (fun y : Pair => r (!y.1,y.2)) = entropy r := by
  simp [entropy_eq_sum_negMulLog,Fintype.sum_prod_type]
  ring

private theorem conditional_entropy_le {p : Bool → ℝ} (hp : IsPMF p) (b : Bool) :
    entropy (outputGivenSecond (channel he) p b) ≤
      entropy (outputGivenSecond (channel he) binaryUniform b) := by
  let r := outputGivenSecond (channel he) p b
  let s := fun y : Pair => r (!y.1,y.2)
  have hr : IsPMF r := outputGivenSecond_isChannel _ hp b
  have hs : IsPMF s := by
    refine ⟨fun y => hr.nonneg _,?_⟩
    have h := hr.sum_eq_one
    simp [s,Fintype.sum_prod_type] at h ⊢
    linarith
  have hmix := entropy_mix_ge hr hs (flip_entropy r).symm
    (s := (1:ℝ)/2) (by norm_num) (by norm_num)
  convert hmix using 2
  funext ⟨u,v⟩
  cases u <;> cases v <;> cases b <;>
    simp [outputGivenSecond,outDist,r,s,channel,Bool.xor,bit_sum hp] <;> ring

private theorem fair_conditional_entropy (b : Bool) :
    entropy (outputGivenSecond (channel he) binaryUniform b) =
      entropy (outputGivenSecond (channel he) binaryUniform false) := by
  cases b <;> simp [entropy_eq_sum_negMulLog,Fintype.sum_prod_type,outputGivenSecond,outDist,
    channel,Bool.xor]
  ring

private theorem first_information {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    macInfo₁ p q (channel he).transition =
      ∑ b, q b * (entropy (outputGivenSecond (channel he) p b) - entropy e) := by
  rw [macInfo₁_eq_sum hp hq (channel he).stochastic]
  apply sum_congr rfl
  intro b _
  rw [mutualInfoOf_eq hp (fun a => (channel he).stochastic (a,b))]
  simp_rw [row_entropy]
  rw [← sum_mul,hp.sum_eq_one,one_mul]
  rfl

private theorem first_max {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    macInfo₁ p q (channel he).transition ≤
      macInfo₁ binaryUniform binaryUniform (channel he).transition := by
  let H := entropy (outputGivenSecond (channel he) binaryUniform false) - entropy e
  have h (b : Bool) := (conditional_entropy_le he hp b).trans_eq (fair_conditional_entropy he b)
  rw [first_information he hp hq, first_information he binaryUniform_isPMF binaryUniform_isPMF]
  calc
    _ ≤ ∑ b, q b * H := sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right (h b) _) (hq.nonneg _)
    _ = H := by rw [← sum_mul,hq.sum_eq_one,one_mul]
    _ = _ := by
      simp_rw [show ∀ b, entropy (outputGivenSecond (channel he) binaryUniform b) - entropy e = H
        from fun b => congrArg (·-entropy e) (fair_conditional_entropy he b)]
      rw [← sum_mul,binaryUniform_isPMF.sum_eq_one,one_mul]

theorem optimizer (α : Set.Ioc (0:ℝ) 1)
    (h₁ : firstNoise e false ≠ 1/2) (h₂ : secondNoise e false ≠ 1/2) :
    IsUniqueProductMaximizer (channel he) α binaryUniform binaryUniform := by
  have hfair : entropy (outputLaw (channel he) binaryUniform binaryUniform) =
      Real.log (Fintype.card Pair) := (entropy_eq_log_card_iff
      (outputLaw_isPMF _ binaryUniform_isPMF binaryUniform_isPMF)).2 (output_uniform he)
  have hsum {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
      macInfo₁₂ p q (channel he).transition ≤
        macInfo₁₂ binaryUniform binaryUniform (channel he).transition := by
    rw [sum_information he hp hq,sum_information he binaryUniform_isPMF binaryUniform_isPMF,hfair]
    exact sub_le_sub_right (entropy_le_log_card (outputLaw_isPMF _ hp hq)) _
  have hobj {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
      productObjective (channel he) α p q ≤ productObjective (channel he) α binaryUniform binaryUniform :=
    add_le_add (mul_le_mul_of_nonneg_left (first_max he hp hq) (sub_nonneg.mpr α.2.2))
      (mul_le_mul_of_nonneg_left (hsum hp hq) α.2.1.le)
  have hatt : productObjective (channel he) α binaryUniform binaryUniform = weightedCapacity (channel he) α := by
    apply le_antisymm (productObjective_le_weightedCapacity _ _ binaryUniform_isPMF binaryUniform_isPMF)
    obtain ⟨p,q,hp,hq,hw⟩ := (weightedCapacity_isGreatest_product (channel he) α).1
    rw [← hw]
    exact hobj hp hq
  refine ⟨binaryUniform_isPMF,binaryUniform_isPMF,hatt,?_⟩
  intro p q hp hq hopt
  apply unique_inputs_of_uniform_output he hp hq h₁ h₂
  apply (entropy_eq_log_card_iff (outputLaw_isPMF _ hp hq)).1
  by_contra hne
  have hlt := lt_of_le_of_ne (entropy_le_log_card (outputLaw_isPMF (channel he) hp hq)) hne
  have hs : macInfo₁₂ p q (channel he).transition <
      macInfo₁₂ binaryUniform binaryUniform (channel he).transition := by
    rw [sum_information he hp hq,sum_information he binaryUniform_isPMF binaryUniform_isPMF,hfair]
    linarith
  exact (add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left (first_max he hp hq) (sub_nonneg.mpr α.2.2))
    (mul_lt_mul_of_pos_left hs α.2.1)).ne (hopt.trans hatt.symm)


private def rowIndex : Fin 3 → Bool ⊕ Bool := ![.inl false,.inl true,.inr false]
private def columnIndex : Fin 3 → Pair := ![(false,false),(false,true),(true,false)]

/-- The three selected rows and columns exhibit a nonzero minor. The two
pairs of conditional output rows have the same uniform average, giving the
opposite rank bound. -/
theorem rank (h₁ : firstNoise e false ≠ 1/2) (h₂ : secondNoise e false ≠ 1/2) :
    outputRankCondition (channel he) binaryUniform binaryUniform := by
  classical
  let A := stackedOutput (channel he) binaryUniform binaryUniform
  let M := A.submatrix rowIndex columnIndex
  have detM : M.det = (firstNoise e false-1/2)*(secondNoise e false-1/2)/2 := by
    have hsum := noise_sum he
    have ht : e (true,true) = 1-e (false,false)-e (false,true)-e (true,false) := by linarith
    simp [M,A,Matrix.det_fin_three,Matrix.submatrix,rowIndex,columnIndex,stackedOutput,
      outputGivenFirst,outputGivenSecond,channel,outDist,Bool.xor,firstNoise,secondNoise,ht]
    ring
  have hl : 3 ≤ A.rank := by
    have h := A.rank_submatrix_le rowIndex columnIndex
    change M.rank ≤ _ at h
    have hd : M.det ≠ 0 := by
      rw [detM]
      exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)) (by norm_num)
    simpa [Matrix.rank_of_det_ne_zero hd] using h
  have hk : 0 < Module.finrank ℝ A.transpose.mulVecLin.ker := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨Sum.elim binaryUniform (-binaryUniform),stackedOutput_rowRelation _ _ _⟩,?_⟩
    intro h
    have h' := congrFun (congrArg Subtype.val h) (.inl false)
    change (1:ℝ)/2 = 0 at h'
    norm_num at h'
  have hd := A.transpose.mulVecLin.finrank_range_add_finrank_ker
  change A.transpose.rank + _ = _ at hd
  rw [Matrix.rank_transpose,Module.finrank_pi,Fintype.card_sum] at hd
  norm_num at hd
  change A.rank = _
  norm_num
  omega

private def sign (b : Bool) : ℝ := if b then -1 else 1

private theorem pair_moment {j k : Pair → ℝ} (f : Pair → ℝ) :
    (∑ y, ∑ z, twoUseOutput (channel he) j k (y,z) * (f y * f z)) =
    ∑ a : Pair, ∑ b : Pair, j a * k b *
      ((∑ y, (channel he).transition (a.1,b.1) y * f y) *
       (∑ z, (channel he).transition (a.2,b.2) z * f z)) := by
  let F (y z a b : Pair) := j a*k b*
    ((channel he).transition (a.1,b.1) y*f y)*((channel he).transition (a.2,b.2) z*f z)
  calc
    _ = ∑ y, ∑ z, ∑ a, ∑ b, F y z a b := by
      simp only [twoUseOutput,InfoTheory.expect,sum_mul]
      repeat' (apply sum_congr rfl; intro _ _)
      dsimp [F]
      ring
    _ = ∑ y, ∑ a, ∑ b, ∑ z, F y z a b := by
      apply sum_congr rfl
      intro y _
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = ∑ a, ∑ b, ∑ y, ∑ z, F y z a b := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = _ := by
      simp only [F,mul_sum,sum_mul]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
      repeat' (apply sum_congr rfl; intro _ _)
      ring

private theorem of_zero_correlation {j : Pair → ℝ} (hj : HasTwoMarginals j binaryUniform)
    (h : (∑ a : Pair, j a * (sign a.1 * sign a.2)) = 0) :
    j = prodDist binaryUniform binaryUniform := by
  have h₁ := hj.first false
  have h₂ := hj.second false
  have h₃ := hj.first true
  simp [sign,Fintype.sum_prod_type] at h h₁ h₂ h₃
  funext ⟨a,b⟩
  cases a <;> cases b <;> norm_num [prodDist] <;> linarith

private theorem sign_readout (a b : Bool) :
    (∑ y : Pair, (channel he).transition (a,b) y * sign y.1) =
      sign a * (2*firstNoise e false-1) ∧
    (∑ y : Pair, (channel he).transition (a,b) y * sign y.2) =
      sign b * (2*secondNoise e false-1) := by
  cases a <;> cases b <;> constructor <;>
    simp [channel,firstNoise,secondNoise,Fintype.sum_prod_type,sign,Bool.xor] <;>
    linarith [noise_sum he]

theorem two_use (h₁ : firstNoise e false ≠ 1/2) (h₂ : secondNoise e false ≠ 1/2) :
    twoUseCondition (channel he) binaryUniform binaryUniform := by
  intro j k hj hk hout
  rw [output_uniform he] at hout
  have hm (f : Pair → ℝ) := pair_moment (j := j) (k := k) he f
  have hA := hm (fun y => sign y.1)
  have hB := hm (fun y => sign y.2)
  rw [hout] at hA hB
  simp_rw [(sign_readout he _ _).1] at hA
  simp_rw [(sign_readout he _ _).2] at hB
  let u := 2*firstNoise e false-1
  let v := 2*secondNoise e false-1
  have ha : ∀ a b : Pair, j a*k b*((sign a.1*u)*(sign a.2*u)) =
      (j a*(sign a.1*sign a.2)*u^2)*k b := by intros; ring
  have hb : ∀ a b : Pair, j a*k b*((sign b.1*v)*(sign b.2*v)) =
      j a*((k b*(sign b.1*sign b.2))*v^2) := by intros; ring
  change _ = ∑ a : Pair, ∑ b : Pair, j a*k b*((sign a.1*u)*(sign a.2*u)) at hA
  change _ = ∑ a : Pair, ∑ b : Pair, j a*k b*((sign b.1*v)*(sign b.2*v)) at hB
  simp_rw [ha] at hA
  simp only [← mul_sum,hk.pmf.sum_eq_one,mul_one] at hA
  simp_rw [hb] at hB
  simp only [← mul_sum,← sum_mul] at hB
  rw [← sum_mul] at hA
  rw [hj.pmf.sum_eq_one,one_mul] at hB
  have hz₁ : (∑ y : Pair, ∑ z : Pair, prodDist (uniformPMF Pair) (uniformPMF Pair) (y,z) *
      (sign y.1 * sign z.1)) = 0 := by norm_num [prodDist,uniformPMF,Pair,Fintype.sum_prod_type,sign]
  have hz₂ : (∑ y : Pair, ∑ z : Pair, prodDist (uniformPMF Pair) (uniformPMF Pair) (y,z) *
      (sign y.2 * sign z.2)) = 0 := by norm_num [prodDist,uniformPMF,Pair,Fintype.sum_prod_type,sign]
  rw [hz₁] at hA
  rw [hz₂] at hB
  have hu : u ≠ 0 := by intro hz; apply h₁; dsimp [u] at hz; linarith
  have hv : v ≠ 0 := by intro hz; apply h₂; dsimp [v] at hz; linarith
  exact ⟨of_zero_correlation hj ((mul_eq_zero.mp hA.symm).resolve_right (pow_ne_zero _ hu)),
    of_zero_correlation hk ((mul_eq_zero.mp hB.symm).resolve_right (pow_ne_zero _ hv))⟩

/-- Proposition 1. These are all the hypotheses of the converse at the
uniform product law, for every positive admissible weight. -/
theorem binaryAdditive_converse_hypotheses (α : Set.Ioc (0:ℝ) 1)
    (hpos : ∀ x, 0 < e x) (h₁ : firstNoise e false ≠ 1/2) (h₂ : secondNoise e false ≠ 1/2)
    (hdep : e ≠ prodDist (firstNoise e) (secondNoise e)) :
    (∀ x y, 0 < (channel he).transition x y) ∧
    IsUniqueProductMaximizer (channel he) α binaryUniform binaryUniform ∧
    positiveGap (channel he) binaryUniform binaryUniform ∧
    outputRankCondition (channel he) binaryUniform binaryUniform ∧
    twoUseCondition (channel he) binaryUniform binaryUniform :=
  ⟨fun _ _ => hpos _,optimizer he α h₁ h₂,gap he hpos hdep,rank he h₁ h₂,two_use he h₁ h₂⟩


/-- Both active information densities at the fair inputs depend only on the
additive noise, giving the equality example following Proposition 2. -/
def noiseDensity (e : Pair → ℝ) (z : Pair) : Fin 2 → ℝ :=
  ![Real.log (e z / (secondNoise e z.2 / 2)), Real.log (e z / (1/4))]

theorem density_eq_noise (x y : Pair) :
    infoDensity (channel he) binaryUniform binaryUniform (x,y) =
      noiseDensity e (x.1.xor y.1,x.2.xor y.2) := by
  have hrow : outputGivenSecond (channel he) binaryUniform x.2 y =
      secondNoise e (x.2.xor y.2)/2 := by
    obtain ⟨a,b⟩ := x
    obtain ⟨u,v⟩ := y
    cases b <;> cases u <;> cases v <;>
      simp [outputGivenSecond,outDist,secondNoise,channel,Bool.xor] <;> ring
  rw [infoDensity,output_uniform he,hrow]
  norm_num [noiseDensity,channel,uniformPMF,Pair]

private theorem row_mean (a b : Bool) (i : Fin 2) :
    InfoTheory.expect ((channel he).transition (a,b))
      (fun y => infoDensity (channel he) binaryUniform binaryUniform ((a,b),y) i) =
      InfoTheory.expect e (fun z => noiseDensity e z i) := by
  simp_rw [density_eq_noise]
  cases a <;> cases b <;>
    simp [InfoTheory.expect,Fintype.sum_prod_type,channel,Bool.xor] <;> ring

theorem dispersion_eq_iid :
    dispersion (channel he) binaryUniform binaryUniform =
      finiteCovariance (macJoint binaryUniform binaryUniform (channel he).transition)
        (infoDensity (channel he) binaryUniform binaryUniform) := by
  ext i j
  simp [dispersion,ccDispersion,finiteCovariance,meanGivenFirst,meanGivenSecond,row_mean,
    InfoTheory.expect_const binaryUniform_isPMF]

theorem iid_coefficient_eq (ε : Set.Ioo (0:ℝ) 1) (α : Set.Ioc (0:ℝ) 1) :
    gaussianCoefficient (finiteCovariance (macJoint binaryUniform binaryUniform (channel he).transition)
      (infoDensity (channel he) binaryUniform binaryUniform)) ε α =
      gaussianCoefficient (dispersion (channel he) binaryUniform binaryUniform) ε α := by
  rw [dispersion_eq_iid he]

end
end DMMAC.BinaryAdditive
