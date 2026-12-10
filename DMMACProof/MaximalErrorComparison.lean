import DMMACProof.OptimalFace
import DMMACProof.InformationDensity

/-! The maximal-error statement quoted as equation (25), and the sign needed in its proof. -/
namespace DMMAC

open Set Filter Topology MeasureTheory ProbabilityTheory InfoTheory
open scoped BigOperators ENNReal

private noncomputable abbrev standardNormal := gaussianReal 0 1

/-- Standard normal upper tail, evaluated on a closed ray. -/
noncomputable def normalTail (t : ℝ) : ℝ := standardNormal.real (Ici t)

private theorem normalTail_eq (x : ℝ) : normalTail x = 1 - cdf standardNormal x := by
  let : NullSingletonClass standardNormal := nullSingletonClass_gaussianReal one_ne_zero
  have ha : standardNormal.real (Ioi x) = standardNormal.real (Ici x) :=
    measureReal_congr (Ioi_ae_eq_Ici' (measure_singleton x))
  rw [normalTail, ← ha, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]

private theorem strictMono_normalCDF : StrictMono (cdf standardNormal) := by
  intro a b hab
  have hvol : volume (Ioc a b) ≠ 0 := by simp [Real.volume_Ioc, hab]
  have hp : 0 < standardNormal.real (Ioc a b) := lt_of_le_of_ne measureReal_nonneg <|
    Ne.symm fun h => hvol ((gaussianReal_absolutelyContinuous' 0 one_ne_zero)
      ((measureReal_eq_zero_iff).mp h))
  have hdiff : Iic b \ Iic a = Ioc a b := by ext t; simp
  rw [cdf_eq_real, cdf_eq_real]
  rw [← hdiff, measureReal_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic] at hp
  linarith

private theorem continuous_normalCDF : Continuous (cdf standardNormal) := by
  let : NullSingletonClass standardNormal := nullSingletonClass_gaussianReal one_ne_zero
  have hfun : (fun x => cdf standardNormal x) = (fun x => ∫ _t in Iic x, (1 : ℝ) ∂standardNormal) := by
    funext x
    simp [cdf_eq_real]
  rw [show ⇑(cdf standardNormal) = _ from hfun]
  apply continuous_iff_continuousAt.2
  intro x
  have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Iic (x+1)) standardNormal :=
    (integrable_const 1).integrableOn
  exact h.continuousOn_Iic_primitive_Iic.continuousAt (Iic_mem_nhds (by linarith))

private theorem normalCDF_zero : cdf standardNormal 0 = 1 / 2 := by
  have hn : standardNormal.map (fun x : ℝ => -x) = standardNormal := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hpre : (fun x : ℝ => -x) ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext; simp
  have hsym : normalTail 0 = cdf standardNormal 0 := by
    rw [normalTail, cdf_eq_real, Measure.real, Measure.real]
    conv_lhs => rw [← hn, Measure.map_apply (by fun_prop) measurableSet_Ici, hpre]
  linarith [normalTail_eq 0]

/-- A genuine unique standard normal quantile at every allowed error probability. -/
theorem existsUnique_normalTail (ε : Ioo (0 : ℝ) 1) : ∃! z : ℝ, normalTail z = ε.1 := by
  have ha : ∃ a, cdf standardNormal a ≤ 1 - ε.1 :=
    ((tendsto_cdf_atBot standardNormal).eventually (gt_mem_nhds (sub_pos.mpr ε.2.2))).exists.imp
      (fun _ h => le_of_lt h)
  have hb : ∃ b, 1 - ε.1 ≤ cdf standardNormal b :=
    ((tendsto_cdf_atTop standardNormal).eventually (lt_mem_nhds (by linarith [ε.2.1] : 1 - ε.1 < 1))).exists.imp
      (fun _ h => le_of_lt h)
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge continuous_normalCDF ha hb
  refine ⟨z, ?_, ?_⟩
  · change normalTail z = ε.1
    rw [normalTail_eq, hz]
    ring
  intro y hy
  apply strictMono_normalCDF.injective
  rw [normalTail_eq] at hy
  linarith

/-- The Q inverse in (25). -/
noncomputable def normalTailInv (ε : Ioo (0 : ℝ) 1) : ℝ := (existsUnique_normalTail ε).exists.choose

theorem normalTail_normalTailInv (ε : Ioo (0 : ℝ) 1) : normalTail (normalTailInv ε) = ε.1 :=
  (existsUnique_normalTail ε).exists.choose_spec

theorem normalTailInv_sign (ε : Ioo (0 : ℝ) 1) :
    (0 < normalTailInv ε ↔ ε.1 < 1/2) ∧
    (normalTailInv ε = 0 ↔ ε.1 = 1/2) ∧
    (normalTailInv ε < 0 ↔ 1/2 < ε.1) := by
  have hz := normalTail_normalTailInv ε
  rw [normalTail_eq] at hz
  have h := normalCDF_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [← strictMono_normalCDF.lt_iff_lt]
    constructor <;> intro h' <;> linarith
  · rw [← strictMono_normalCDF.injective.eq_iff]
    constructor <;> intro h' <;> linarith
  · rw [← strictMono_normalCDF.lt_iff_lt]
    constructor <;> intro h' <;> linarith

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- All message pairs meet the error requirement in a maximal-error code. -/
def IsMaximalErrorCode (W : Channel X₁ X₂ Y) (ε : Ioo (0 : ℝ) 1) {n M₁ M₂ : ℕ}
    (c : Code X₁ X₂ Y n M₁ M₂) : Prop :=
  0 < n ∧ 0 < M₁ ∧ 0 < M₂ ∧ ∀ i j, c.condErrProb W.transition i j ≤ ε.1

/-- The maximal error probability itself is ε, as in the quoted statement. -/
def HasMaximalError (W : Channel X₁ X₂ Y) (ε : Ioo (0 : ℝ) 1) {n M₁ M₂ : ℕ}
    (c : Code X₁ X₂ Y n M₁ M₂) : Prop :=
  IsMaximalErrorCode W ε c ∧ ∃ i j, c.condErrProb W.transition i j = ε.1

theorem IsMaximalErrorCode.isCode {W : Channel X₁ X₂ Y} {ε : Ioo (0 : ℝ) 1} {n M₁ M₂ : ℕ}
    {c : Code X₁ X₂ Y n M₁ M₂} (h : IsMaximalErrorCode W ε c) : IsCode W ε.1 c := by
  obtain ⟨hn,h₁,h₂,he⟩ := h
  refine ⟨hn,h₁,h₂,ε.2.1,ε.2.2,?_⟩
  apply (div_le_iff₀ (by positivity : 0 < (M₁ : ℝ)*M₂)).2
  calc
    _ ≤ ∑ _ : Fin M₁, ∑ _ : Fin M₂, ε.1 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
    _ = ε.1 * ((M₁ : ℝ) * M₂) := by simp [nsmul_eq_mul]; ring

/-- The noise variance under a product law: average of output-conditional variances
of the sum-coordinate information density with both input symbols fixed. -/
noncomputable def noiseSumVariance (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : ℝ :=
  ∑ a, ∑ b, p₁ a * p₂ b * (∑ y, W.transition (a,b) y *
    (infoDensity W p₁ p₂ ((a,b),y) 1 -
      ∑ z, W.transition (a,b) z * infoDensity W p₁ p₂ ((a,b),z) 1)^2)

theorem noiseSumVariance_nonneg (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) : 0 ≤ noiseSumVariance W p₁ p₂ := by
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  exact mul_nonneg (mul_nonneg (h₁.nonneg a) (h₂.nonneg b))
    (Finset.sum_nonneg (fun y _ => mul_nonneg ((W.stochastic (a,b)).nonneg y) (sq_nonneg _)))

/-- A concrete code with average error one half and maximal error one. -/
theorem exists_average_not_maximal :
    ∃ (W : Channel Unit Unit Unit) (c : Code Unit Unit Unit 1 2 1),
      IsCode W (1/2) c ∧ ¬ IsMaximalErrorCode W ⟨1/2, by norm_num, by norm_num⟩ c := by
  let W : Channel Unit Unit Unit := ⟨fun _ _ => 1, fun _ => ⟨fun _ => zero_le_one, by simp⟩⟩
  let c : Code Unit Unit Unit 1 2 1 :=
    ⟨fun _ _ => (), fun _ _ => (), fun _ => (0,0)⟩
  refine ⟨W, c, ⟨by decide, by decide, by decide, by norm_num, by norm_num, ?_⟩, ?_⟩
  · classical
    simp only [MACCode.avgErrProb, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num [MACCode.condErrProb, channelExt, c, W]
  · intro hc
    have h := hc.2.2.2 1 0
    norm_num [MACCode.condErrProb, channelExt, c, W] at h

/-- Published maximal-error statement (v6.8 equation (25)), recorded as a proposition.
An additive slack formulation on the normalized scale permits any positive slack
eventually, uniformly over maximal-error codes. -/
def weiKosutReportedBound (W : Channel X₁ X₂ Y) (ε : Ioo (0 : ℝ) 1)
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : Prop :=
  let α : Ioc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩
  IsUniqueProductMaximizer W α p₁ p₂ →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ M₁ M₂ (c : Code X₁ X₂ Y n M₁ M₂),
      HasMaximalError W ε c →
        Real.log ((M₁ : ℝ) * M₂) ≤ n * weightedCapacity W α +
          Real.sqrt n * (-Real.sqrt (noiseSumVariance W p₁ p₂) * normalTailInv ε + δ)

/-- A lower variance bound can be inserted in an upper bound with the minus-Q
sign for tolerances up to one half. At and above one half the order reverses. -/
theorem wk_variance_order (ε : Ioo (0 : ℝ) 1) {v w : ℝ} (h : v ≤ w) :
    (ε.1 ≤ 1/2 → -Real.sqrt w * normalTailInv ε ≤ -Real.sqrt v * normalTailInv ε) ∧
    (1/2 ≤ ε.1 → -Real.sqrt v * normalTailInv ε ≤ -Real.sqrt w * normalTailInv ε) := by
  have hsign := normalTailInv_sign ε
  constructor
  · intro hε
    have hz : 0 ≤ normalTailInv ε := le_of_not_gt fun hn => (hsign.2.2.mp hn).not_ge hε
    exact mul_le_mul_of_nonneg_right (neg_le_neg (Real.sqrt_le_sqrt h)) hz
  · intro hε
    have hz : normalTailInv ε ≤ 0 := le_of_not_gt fun hn => (hsign.1.mp hn).not_ge hε
    exact mul_le_mul_of_nonpos_right (neg_le_neg (Real.sqrt_le_sqrt h)) hz

/-- Deterministic last step of the two-regime argument for large error.
Here d is a nonnegative first-order deficit on the sqrt(n) scale, L bounds the
variance, and U is the sharper variance upper bound on the small-deficit regime.
Establishing that sharper bound from the wrung code is a separate source obligation. -/
theorem wk_largeError_reduction (ε : Ioo (0 : ℝ) 1) (hε : 1/2 ≤ ε.1)
    {x d v L U r : ℝ} (hd : 0 ≤ d) (hv : v ≤ L)
    (hcode : x ≤ -d + (-Real.sqrt v * normalTailInv ε) + r)
    (hnear : d < -Real.sqrt L * normalTailInv ε → v ≤ U) :
    x ≤ -Real.sqrt U * normalTailInv ε + r := by
  by_cases h : d < -Real.sqrt L * normalTailInv ε
  · linarith [(wk_variance_order ε (hnear h)).2 hε]
  · have hz : normalTailInv ε ≤ 0 :=
      le_of_not_gt fun ht => ((normalTailInv_sign ε).1.mp ht).not_ge hε
    have hbonus : 0 ≤ -Real.sqrt U * normalTailInv ε :=
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg _)) hz
    linarith [(wk_variance_order ε hv).2 hε]

end DMMAC
