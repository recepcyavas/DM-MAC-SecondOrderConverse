import DMMACProof.DependentPairAchievability
import DMMACProof.DependentMACLimits
import DMMACProof.GaussianSumCoefficient

/-! Proposition 2 and its small-crossover comparison in Section IV. -/
namespace DMMAC

open InfoTheory Filter Topology Asymptotics Set
noncomputable section

/-- The probability of agreement for two independent binary inputs. -/
theorem dependentMAC_agreement_identity {p₁ p₂ : Bool → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    2*expect (prodDist p₁ p₂) (fun x => if x.1 = x.2 then 1 else 0) - 1 =
      (p₁ true+p₂ true-1)^2 - (p₁ true-p₂ true)^2 := by
  have hp₁ := h₁.sum_eq_one
  have hp₂ := h₂.sum_eq_one
  rw [Fintype.sum_bool] at hp₁ hp₂
  have he₁ : p₁ false = 1-p₁ true := by linarith
  have he₂ : p₂ false = 1-p₂ true := by linarith
  simp [expect,prodDist,he₁,he₂,Fintype.sum_prod_type] <;> ring

/-- The paired variance written in terms of the one-use dispersion and the
two sign correlations. -/
theorem dependentPair_dispersion_covariance_form (q : Ioo (0:ℝ) (1/2)) (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    dispersion (dependentMAC q).paired (binaryPairLaw (-ρ)) (binaryPairLaw ρ) 1 1 =
      2*dispersion (dependentMAC q) binaryUniform binaryUniform 1 1 +
        2*dependentInteraction q.1*
          expect (binaryPairLaw (-ρ)) (fun x => binarySign x.1*binarySign x.2)*
          expect (binaryPairLaw ρ) (fun x => binarySign x.1*binarySign x.2) := by
  rw [dependentPair_sum_dispersion q ρ hρ, dependentMAC_sum_dispersion,
    binaryPairLaw_correlation, binaryPairLaw_correlation]
  ring

def dependentNormalizedExcess (q : Ioo (0:ℝ) (1/2)) (ε : Ioo (0:ℝ) 1) (k : ℕ) : ℝ :=
  (cStar (dependentMAC q) ⟨k+1,Nat.succ_pos k⟩ ε sumRateWeight -
    blockLengthReal k * weightedCapacity (dependentMAC q) sumRateWeight)/sqrtBlock k

/-- The limiting coefficient of the paired construction as its two
correlations approach the endpoints. -/
def dependentCoefficient (q : ℝ) (ε : Ioo (0:ℝ) 1) : ℝ :=
  -Real.sqrt (dependentNoise q)*normalTailInv ε

theorem dependentMAC_constantComposition_coefficient (q : Ioo (0:ℝ) (1/2)) (ε : Ioo (0:ℝ) 1) :
    gaussianCoefficient (dispersion (dependentMAC q) binaryUniform binaryUniform) ε sumRateWeight =
      -Real.sqrt (dependentNoise q.1+dependentInteraction q.1)*normalTailInv ε := by
  rw [gaussianCoefficient_eq_sum _ (dispersion_posSemidef (dependentMAC q)
    binaryUniform_isPMF binaryUniform_isPMF) ε sumRateWeight rfl, dependentMAC_sum_dispersion]

theorem dependentMAC_strict_improvement (q : Ioo (0:ℝ) (1/2)) (ε : Ioo (0:ℝ) 1)
    (hε : ε.1 < 1/2) :
    gaussianCoefficient (dispersion (dependentMAC q) binaryUniform binaryUniform) ε sumRateWeight <
      dependentCoefficient q.1 ε := by
  rw [dependentMAC_constantComposition_coefficient]
  have hvar : dependentNoise q.1 < dependentNoise q.1 + dependentInteraction q.1 :=
    lt_add_of_pos_right _ (dependentInteraction_pos q)
  have h := Real.sqrt_lt_sqrt (dependentNoise_pos q).le hvar
  have hε' := (normalTailInv_sign ε).1.2 hε
  simpa only [dependentCoefficient,neg_mul] using neg_lt_neg (mul_lt_mul_of_pos_right h hε')

private theorem exists_interior_correlation (q : ℝ) (ε : Ioo (0:ℝ) 1) {t : ℝ}
    (ht : t < dependentCoefficient q ε) :
    ∃ ρ : ℝ, |ρ| < 1 ∧ t < dependentPairCoefficient q ρ ε := by
  have h : Continuous (fun ρ : ℝ => dependentPairCoefficient q ρ ε) := by
    unfold dependentPairCoefficient
    fun_prop
  have he : dependentPairCoefficient q 1 ε = dependentCoefficient q ε := by
    simp [dependentPairCoefficient,dependentCoefficient]
  have hlim : Tendsto (fun ρ : ℝ => dependentPairCoefficient q ρ ε)
      (𝓝[<] 1) (𝓝 (dependentCoefficient q ε)) := by
    rw [← he]
    exact (h.tendsto 1).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 0 < ρ :=
    (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ,hbelow,hpos',htable⟩ :=
    (eventually_mem_nhdsWithin.and (hpos.and (hlim.eventually (lt_mem_nhds ht)))).exists
  exact ⟨ρ, by rwa [abs_of_pos hpos'], htable⟩

/-- Every coefficient below the dependent-symbol limit is eventually
achievable at ordinary blocklengths. -/
theorem dependentMAC_eventual_normalized_lower (q : Ioo (0:ℝ) (1/2)) (ε : Ioo (0:ℝ) 1)
    (source : ScarlettSumFaceInnerBound (dependentMAC q).paired ε)
    (t : ℝ) (ht : t < dependentCoefficient q.1 ε) :
    ∀ᶠ k : ℕ in atTop, t ≤ dependentNormalizedExcess q ε k := by
  obtain ⟨ρ,hρ,htρ⟩ := exists_interior_correlation q.1 ε ht
  obtain ⟨r,hr,hcode⟩ := dependentPair_lower_expansion q ε ρ hρ source
  filter_upwards [hcode, hr.bound (sub_pos.mpr htρ)] with k hk hs
  simp only [Real.norm_eq_abs,abs_of_nonneg (sqrtBlock_pos k).le] at hs
  have hlo := (abs_le.mp hs).1
  unfold dependentNormalizedExcess
  apply (le_div_iff₀ (sqrtBlock_pos k)).2
  nlinarith only [hk,hlo]

/-- The first inequality in `dep_main`, with the extended-real limit inferior. -/
theorem dependentMAC_liminf (q : Ioo (0:ℝ) (1/2)) (ε : Ioo (0:ℝ) 1)
    (source : ScarlettSumFaceInnerBound (dependentMAC q).paired ε) :
    (dependentCoefficient q.1 ε : EReal) ≤
      liminf (fun k => (dependentNormalizedExcess q ε k : EReal)) atTop := by
  apply (Filter.le_liminf_iff').2
  intro t ht
  induction t using EReal.rec with
  | bot => exact Eventually.of_forall fun _ => bot_le
  | coe t =>
    have ht' : t < dependentCoefficient q.1 ε := by exact_mod_cast ht
    exact (dependentMAC_eventual_normalized_lower q ε source t ht').mono fun _ hk => by
      exact_mod_cast hk
  | top => exact (not_lt_of_ge le_top ht).elim

/-- The propositions of Section IV expressed in the channel model of Section II. -/
def dependentInputGainStatement (q : Ioo (0:ℝ) (1/2)) : Prop :=
  let W := dependentMAC q
  (∀ x y, 0 < W.transition x y) ∧
  positiveGap W binaryUniform binaryUniform ∧
  weightedCapacity W sumRateWeight = dependentD q.1/2 ∧
  IsUniqueProductMaximizer W sumRateWeight binaryUniform binaryUniform ∧
  noiseSumVariance W binaryUniform binaryUniform = dependentNoise q.1 ∧
  variance (prodDist binaryUniform binaryUniform) (fun x =>
    expect (W.transition x) (fun y => infoDensity W binaryUniform binaryUniform (x,y) 1)) =
      dependentInteraction q.1 ∧
  (∀ ε : Ioo (0:ℝ) 1, ε.1 < 1/2 →
    (dependentCoefficient q.1 ε : EReal) ≤
      liminf (fun k => (dependentNormalizedExcess q ε k : EReal)) atTop ∧
    gaussianCoefficient (dispersion W binaryUniform binaryUniform) ε sumRateWeight <
      dependentCoefficient q.1 ε) ∧
  ¬ outputRankCondition W binaryUniform binaryUniform ∧
  ¬ twoUseCondition W binaryUniform binaryUniform

/-- Proposition 2, with the single-active-constraint constant-composition
inner bound of Scarlett, Martinez, and Guillén i Fàbregas as its literature input. -/
theorem dependentMAC_secondOrder_gain (q : Ioo (0:ℝ) (1/2))
    (source : ∀ ε : Ioo (0:ℝ) 1, ScarlettSumFaceInnerBound (dependentMAC q).paired ε) :
    dependentInputGainStatement q := by
  refine ⟨dependentMAC_pos q, dependentMAC_positiveGap q, dependentMAC_capacity q,
    dependentMAC_unique_optimizer q, dependentMAC_noise_variance q, ?_, ?_,
    dependentMAC_rank_fails q, dependentMAC_twoUse_fails q⟩
  · have h (x : Bool × Bool) :
        expect ((dependentMAC q).transition x) (fun y =>
          infoDensity (dependentMAC q) binaryUniform binaryUniform (x,y) 1) =
          dependentMean q.1 x.1 x.2 :=
      dependentMAC_conditional_mean q x.1 x.2
    simp_rw [h]
    exact dependentMAC_mean_variance q
  · intro ε hε
    exact ⟨dependentMAC_liminf q ε (source ε), dependentMAC_strict_improvement q ε hε⟩

end
end DMMAC
