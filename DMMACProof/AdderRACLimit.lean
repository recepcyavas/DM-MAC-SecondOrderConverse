import DMMACProof.AdderRACSplit
import DMMACProof.AdderExampleCapacity
import DMMACProof.AdderConverseTarget
import DMMACProof.GaussianSumCoefficient

/-! The unit-weight consequence for the two-active-user erasure RAC. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory Set Filter Topology Asymptotics
noncomputable section

private theorem rac_normalTail_strictAnti : StrictAnti normalTail := by
  intro a b hab
  let μ := gaussianReal 0 1
  have hvol : volume (Ico a b) ≠ 0 := by simp [Real.volume_Ico,hab]
  have hp : 0 < μ.real (Ico a b) := lt_of_le_of_ne measureReal_nonneg <|
    Ne.symm fun h => hvol ((gaussianReal_absolutelyContinuous' 0 one_ne_zero)
      ((measureReal_eq_zero_iff).mp h))
  have hdiff : Ici a \ Ici b = Ico a b := by ext t; simp [and_comm]
  rw [← hdiff,measureReal_sdiff (Ici_subset_Ici.mpr hab.le) measurableSet_Ici] at hp
  exact sub_pos.mp hp

private theorem normalTail_mem_open (x : ℝ) : normalTail x ∈ Ioo (0:ℝ) 1 := by
  constructor
  · exact (measureReal_nonneg (μ := gaussianReal 0 1) (s := Ici (x+1))).trans_lt
      (rac_normalTail_strictAnti (by linarith : x < x+1))
  · apply (rac_normalTail_strictAnti (by linarith : x-1 < x)).trans_le
    unfold normalTail
    calc
      _ ≤ (gaussianReal 0 1).real univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ

private theorem erasure_coefficient_slack (δ : Ico (0:ℝ) 1) (ε : Ioo (0:ℝ) 1) {t : ℝ}
    (ht : gaussianCoefficient (dispersion (adderEraseChannel δ) binaryUniform binaryUniform)
        ε sumRateWeight < t) :
    ∃ e : Ioo (0:ℝ) 1, ε.val < e.val ∧
      gaussianCoefficient (dispersion (adderEraseChannel δ) binaryUniform binaryUniform) e sumRateWeight < t := by
  let V := dispersion (adderEraseChannel δ) binaryUniform binaryUniform
  have hs (η : Ioo (0:ℝ) 1) : gaussianCoefficient V η sumRateWeight =
      -Real.sqrt (V 1 1)*normalTailInv η :=
    gaussianCoefficient_eq_sum V (dispersion_posSemidef (adderEraseChannel δ)
      binaryUniform_isPMF binaryUniform_isPMF) η sumRateWeight rfl
  let s := Real.sqrt (V 1 1)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  change gaussianCoefficient V ε sumRateWeight < t at ht
  rw [hs ε] at ht
  change -s*normalTailInv ε < t at ht
  let a := t+s*normalTailInv ε
  let h := a/(2*(s+1))
  have ha : 0 < a := by dsimp [a]; linarith only [ht]
  have hh : 0 < h := div_pos ha (by positivity)
  let x := normalTailInv ε-h
  let e : Ioo (0:ℝ) 1 := ⟨normalTail x,normalTail_mem_open x⟩
  have he : normalTailInv e = x :=
    rac_normalTail_strictAnti.injective (normalTail_normalTailInv e)
  refine ⟨e,?_,?_⟩
  · change ε.val < normalTail x
    rw [← normalTail_normalTailInv ε]
    exact rac_normalTail_strictAnti (by dsimp [x]; linarith only [hh])
  · rw [hs,he]
    have hsmall : s*h < a := by
      dsimp only [h]
      rw [← mul_div_assoc, div_lt_iff₀ (show 0 < 2*(s+1) by positivity)]
      nlinarith only [ha, mul_nonneg hs₀ ha.le]
    change -s*(normalTailInv ε-h) < t
    dsimp [a] at hsmall
    nlinarith only [hsmall]

/-- With a growing common message count and groups differing by at most one,
any coefficient strictly
above the unit-weight expansion eventually exceeds the achievable RAC rate. -/
theorem adderErase_RAC_upper (δ : Ico (0:ℝ) 1) (ε : Ioo (0:ℝ) 1)
    (hExp : generalizedAdderExpansionStatement (adderEraseRows δ) (adderEraseRows_isChannel δ)
      sumRateWeight binaryUniform binaryUniform)
    (m₁ m₂ : ℕ → ℕ) (h₁ : ∀ k, 0 < m₁ k) (h₂ : ∀ k, 0 < m₂ k)
    (hBal : ∀ k, m₁ k ≤ m₂ k+1 ∧ m₂ k ≤ m₁ k+1)
    (hGrow : Tendsto (fun k => m₁ k+m₂ k) atTop atTop)
    {R : ℕ → Type*} [∀ k, Fintype (R k)] [∀ k, Nonempty (R k)]
    (p : ∀ k, R k → ℝ) (hp : ∀ k, IsPMF (p k))
    (r : ∀ k, R k → UnorderedAdderCode (Fin 4) (k+1) (m₁ k+m₂ k))
    (hError : ∀ k, expect (p k) (fun s =>
      expect (uniformPMF (Fin (m₁ k+m₂ k) × Fin (m₁ k+m₂ k)))
        (unorderedAdderPairError (adderEraseChannel δ) (r k s))) ≤ ε.val)
    {t : ℝ}
    (ht : gaussianCoefficient (dispersion (adderEraseChannel δ) binaryUniform binaryUniform)
      ε sumRateWeight < t) :
    ∀ᶠ k in atTop, (2*Real.log ((m₁ k+m₂ k:ℕ):ℝ) -
      blockLengthReal k*weightedCapacity (adderEraseChannel δ) sumRateWeight)/sqrtBlock k ≤ t := by
  let W := adderEraseChannel δ
  let C := weightedCapacity W sumRateWeight
  let B η := gaussianCoefficient (dispersion W binaryUniform binaryUniform) η sumRateWeight
  let N (k : ℕ) : ℝ := ((m₁ k+m₂ k:ℕ):ℝ)
  obtain ⟨e,he,hBt⟩ := erasure_coefficient_slack δ ε ht
  have hExp' := hExp (adderEraseRows_rank δ) (adderErase_unique_optimizer δ sumRateWeight)
    adder_binaryUniform_fullSupport adder_binaryUniform_fullSupport e
  have hlim := (isLittleO_iff_tendsto (fun k hk => ((sqrtBlock_pos k).ne' hk).elim)).1 hExp'
  have hBlock : Tendsto blockLengthReal atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hlog : Tendsto (fun k => (2*Real.log 3)/sqrtBlock k) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hBlock)).const_mul ((2*Real.log 3))
    simpa only [Function.comp_apply,sqrtBlock,div_eq_mul_inv,mul_zero] using h
  let U (k : ℕ) := (cStar W ⟨k+1,Nat.succ_pos k⟩ e sumRateWeight-
    blockLengthReal k*C+(2*Real.log 3))/sqrtBlock k
  have hU : Tendsto U atTop (𝓝 (B e)) := by
    have h := (hlim.add hlog).const_add (B e)
    simp only [add_zero] at h
    refine h.congr (fun k => ?_)
    change B e+((cStar W ⟨k+1,Nat.succ_pos k⟩ e sumRateWeight-blockLengthReal k*C-sqrtBlock k*B e)/
      sqrtBlock k + (2*Real.log 3)/sqrtBlock k) = U k
    dsimp only [U]
    field_simp [(sqrtBlock_pos k).ne'] <;> ring
  have hN : Tendsto N atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hGrow
  filter_upwards [hU.eventually_lt_const hBt,hN.eventually_ge_atTop (1+ε.val/(e.val-ε.val))]
    with k hk hnk
  obtain ⟨code,hcode⟩ := adderRAC_split_sizes (h₁ k) (h₂ k) W (p k) (hp k) (r k)
  have hN₁ : 1 < N k := by dsimp [N]; exact_mod_cast (show 1 < m₁ k+m₂ k by have := h₁ k; have := h₂ k; omega)
  have hpN := sub_pos.mpr hN₁
  have hrat : N k/(N k-1)*ε.val ≤ e.val := by
    have hmarg := (div_le_iff₀ (sub_pos.mpr he)).mp (show ε.val/(e.val-ε.val) ≤ N k-1 by linarith only [hnk])
    rw [div_mul_eq_mul_div,div_le_iff₀ hpN]
    nlinarith only [hmarg]
  have hC : weightedLogSize (1:ℝ) (m₁ k) (m₂ k) ≤ cStar W ⟨k+1,Nat.succ_pos k⟩ e sumRateWeight := by
    have heC : code.avgErrProb W.transition ≤ e.val :=
      hcode.trans ((mul_le_mul_of_nonneg_left (hError k) (by positivity)).trans hrat)
    exact (cStar_isGreatest W ⟨k+1,Nat.succ_pos k⟩ e sumRateWeight).2
      ⟨m₁ k,m₂ k,code,⟨Nat.succ_pos k,h₁ k,h₂ k,e.property.1,e.property.2,heC⟩,rfl⟩
  have hn₀ : 0 < N k := zero_lt_one.trans hN₁
  have hA₁ : (1:ℝ) ≤ m₁ k := by exact_mod_cast (h₁ k)
  have hA₂ : (1:ℝ) ≤ m₂ k := by exact_mod_cast (h₂ k)
  have hBal₁ : (m₁ k:ℝ) ≤ (m₂ k:ℝ)+1 := by exact_mod_cast (hBal k).1
  have hBal₂ : (m₂ k:ℝ) ≤ (m₁ k:ℝ)+1 := by exact_mod_cast (hBal k).2
  have hNsum : N k = (m₁ k:ℝ)+(m₂ k:ℝ) := Nat.cast_add _ _
  have hlog₁ := Real.log_le_log hn₀ (show N k ≤ 3*(m₁ k:ℝ) by linarith only [hNsum,hBal₂,hA₁])
  have hlog₂ := Real.log_le_log hn₀ (show N k ≤ 3*(m₂ k:ℝ) by linarith only [hNsum,hBal₁,hA₂])
  rw [Real.log_mul (by norm_num) (by linarith only [hA₁])] at hlog₁
  rw [Real.log_mul (by norm_num) (by linarith only [hA₂])] at hlog₂
  have hsize : 2*Real.log (N k) - weightedLogSize 1 (m₁ k) (m₂ k) ≤ 2*Real.log 3 := by
    unfold weightedLogSize
    linarith only [hlog₁,hlog₂]
  refine le_trans ?_ hk.le
  apply div_le_div_of_nonneg_right _ (sqrtBlock_pos k).le
  change 2*Real.log (N k) - blockLengthReal k*C ≤ _
  linarith only [hsize,hC]

/-- The exact finite message-size loss for two complementary odd-count halves. -/
theorem adderRAC_odd_size_gap {m : ℕ} (hm : 0 < m) :
    2*Real.log ((m+(m+1):ℕ):ℝ)-weightedLogSize 1 m (m+1) =
      Real.log 4+Real.log (1+1/(4*(m:ℝ)*((m:ℝ)+1))) := by
  let a := (m:ℝ)
  have ha : 0 < a := by dsimp only [a]; exact_mod_cast hm
  have hb : 0 < a+1 := by positivity
  have hab : 0 < a+(a+1) := add_pos ha hb
  unfold weightedLogSize
  push_cast
  change 2*Real.log (a+(a+1))-(Real.log a+1*Real.log (a+1)) = _
  calc
    _ = Real.log ((a+(a+1))^2/(a*(a+1))) := by
      rw [Real.log_div (by positivity) (mul_pos ha hb).ne',Real.log_pow,Real.log_mul ha.ne' hb.ne']
      ring
    _ = _ := by
      rw [show (a+(a+1))^2/(a*(a+1)) = 4*(1+1/(4*a*(a+1))) by field_simp <;> ring,
        Real.log_mul (by norm_num) (by positivity)]

end
end DMMAC
