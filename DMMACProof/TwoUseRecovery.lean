import DMMACProof.CompactNormalizedInverse
import DMMACProof.TwoUseExpansion

/-! Quantitative recovery of the temporal input correlations from two outputs. -/
namespace DMMAC
open Finset hiding expect
open InfoTheory Set Metric Topology
open scoped BigOperators
open Classical
noncomputable section

private theorem pairFirst_continuous {X : Type*} [Fintype X] :
    Continuous (pairFirst : (X × X → ℝ) → X → ℝ) :=
  continuous_pi fun a => continuous_finsetSum _ fun b _ => continuous_apply (a,b)

private theorem pairSecond_continuous {X : Type*} [Fintype X] :
    Continuous (pairSecond : (X × X → ℝ) → X → ℝ) :=
  continuous_pi fun b => continuous_finsetSum _ fun a _ => continuous_apply (a,b)

private theorem prodDist_continuous {X Y : Type*} [Fintype X] [Fintype Y] :
    Continuous (fun (z : (X → ℝ) × (Y → ℝ)) => prodDist z.1 z.2) := by
  apply continuous_pi
  intro v
  exact ((continuous_apply v.1).comp continuous_fst).mul ((continuous_apply v.2).comp continuous_snd)

private theorem pairResidual_continuous {X : Type*} [Fintype X] :
    Continuous (pairResidual : (X × X → ℝ) → X × X → ℝ) :=
  continuous_id.sub (prodDist_continuous.comp (pairFirst_continuous.prodMk pairSecond_continuous))

private theorem supNorm_le_l2 {I : Type*} [Fintype I] (u : I → ℝ) :
    ‖u‖ ≤ Real.sqrt (shiftSq u) := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro i
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (fun j _ => sq_nonneg (u j)) (mem_univ i)

private theorem supNorm_diff_le_dist {I : Type*} [Fintype I] (a b : I → ℝ) :
    ‖a-b‖ ≤ pmfL2Distance a b := supNorm_le_l2 (a-b)

private theorem l2_sq_le_card_sup_sq {I : Type*} [Fintype I] (u : I → ℝ) :
    shiftSq u ≤ (Fintype.card I:ℝ)*‖u‖^2 := by
  unfold shiftSq
  calc
    _ ≤ ∑ _i : I, ‖u‖^2 := sum_le_sum fun i _ => by
      have h := (norm_le_pi_norm u i)
      rw [Real.norm_eq_abs] at h
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h 2)
    _ = _ := by simp

private theorem pmf_sup_le_one {I : Type*} [Fintype I] {p : I → ℝ} (hp : IsPMF p) : ‖p‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  simpa [Real.norm_eq_abs, abs_of_nonneg (hp.nonneg i)] using hp.le_one i

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

private theorem twoUseOutput_continuous (W : Channel X₁ X₂ Y) :
    Continuous (fun z : (X₁ × X₁ → ℝ) × (X₂ × X₂ → ℝ) => twoUseOutput W z.1 z.2) := by
  apply continuous_pi
  rintro ⟨y,y'⟩
  simp only [twoUseOutput_eq_sum]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun a' _ =>
    continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun b' _ =>
      ((((continuous_apply (a,a')).comp continuous_fst).mul
        ((continuous_apply (b,b')).comp continuous_snd)).mul continuous_const).mul continuous_const

/-- Lemma 7 in the squared coordinate norms of the paper. -/
theorem input_residuals_le_twoUse_output_residual (W : Channel X₁ X₂ Y) {p : X₁ → ℝ} {q : X₂ → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (hrank : outputRankCondition W p q)
    (htwo : twoUseCondition W p q) :
    ∃ r > 0, ∃ c > 0, ∀ (j₁ : X₁ × X₁ → ℝ) (j₂ : X₂ × X₂ → ℝ),
      IsPMF j₁ → IsPMF j₂ →
      pmfL2Distance (pairFirst j₁) p ≤ r → pmfL2Distance (pairSecond j₁) p ≤ r →
      pmfL2Distance (pairFirst j₂) q ≤ r → pmfL2Distance (pairSecond j₂) q ≤ r →
      shiftSq (pairResidual j₁) + shiftSq (pairResidual j₂) ≤ c * shiftSq
        (twoUseOutput W j₁ j₂ - prodDist (outputLaw W (pairFirst j₁) (pairFirst j₂))
          (outputLaw W (pairSecond j₁) (pairSecond j₂))) := by
  let J := (X₁ × X₁ → ℝ) × (X₂ × X₂ → ℝ)
  let K : Set J := {j | IsPMF j.1 ∧ IsPMF j.2}
  let D : Set J := {v | pairFirst v.1 = 0 ∧ pairSecond v.1 = 0}
  let m₁ (j : J) := prodDist (pairFirst j.1) (pairSecond j.1)
  let m₂ (j : J) := prodDist (pairFirst j.2) (pairSecond j.2)
  let R (j : J) : J := (pairResidual j.1,pairResidual j.2)
  let d (j : J) := ‖pairFirst j.1-p‖+‖pairSecond j.1-p‖+‖pairFirst j.2-q‖+‖pairSecond j.2-q‖
  let F (j : J) := twoUseOutput W j.1 j.2 - twoUseOutput W (m₁ j) (m₂ j)
  let G (z : J × J × ℝ) := twoUseOutput W z.2.1.1 (m₂ z.1) +
    twoUseOutput W (m₁ z.1) z.2.1.2 + z.2.2 • twoUseOutput W z.2.1.1 z.2.1.2
  have hK : IsCompact K := by
    change IsCompact (({r | IsPMF r} : Set (X₁ × X₁ → ℝ)) ×ˢ ({r | IsPMF r} : Set (X₂ × X₂ → ℝ)))
    exact isCompact_setOf_isPMF.prod isCompact_setOf_isPMF
  have hD : IsClosed D :=
    (isClosed_eq (pairFirst_continuous.comp continuous_fst) continuous_const).inter
      (isClosed_eq (pairSecond_continuous.comp continuous_fst) continuous_const)
  have hDs (a : ℝ) (v : J) (hv : v ∈ D) : a • v ∈ D := by
    rcases hv with ⟨h₁,h₂⟩
    constructor
    · funext x
      change ∑ i, a * v.1 (x,i) = 0
      rw [← mul_sum,show ∑ i, v.1 (x,i) = 0 from congrFun h₁ x,mul_zero]
    · funext x
      change ∑ i, a * v.1 (i,x) = 0
      rw [← mul_sum,show ∑ i, v.1 (i,x) = 0 from congrFun h₂ x,mul_zero]
  have hR : Continuous R :=
    (pairResidual_continuous.comp continuous_fst).prodMk (pairResidual_continuous.comp continuous_snd)
  have hd : Continuous d := by
    unfold d
    exact ((((pairFirst_continuous.comp continuous_fst).sub continuous_const).norm.add
      ((pairSecond_continuous.comp continuous_fst).sub continuous_const).norm).add
      ((pairFirst_continuous.comp continuous_snd).sub continuous_const).norm).add
      ((pairSecond_continuous.comp continuous_snd).sub continuous_const).norm
  have hm₁ : Continuous m₁ := prodDist_continuous.comp
    ((pairFirst_continuous.comp continuous_fst).prodMk (pairSecond_continuous.comp continuous_fst))
  have hm₂ : Continuous m₂ := prodDist_continuous.comp
    ((pairFirst_continuous.comp continuous_snd).prodMk (pairSecond_continuous.comp continuous_snd))
  have hG : Continuous G := by
    unfold G
    exact (((twoUseOutput_continuous W).comp
      (continuous_snd.fst.fst.prodMk (hm₂.comp continuous_fst))).add
      ((twoUseOutput_continuous W).comp ((hm₁.comp continuous_fst).prodMk continuous_snd.fst.snd))).add
      (continuous_snd.snd.smul ((twoUseOutput_continuous W).comp
        (continuous_snd.fst.fst.prodMk continuous_snd.fst.snd)))
  have hRd (j : J) (hj : j ∈ K) : R j ∈ D :=
    ⟨funext (pairResidual_first hj.1),funext (pairResidual_second hj.1)⟩
  have hRb (j : J) (hj : j ∈ K) : ‖R j‖ ≤ 2 := by
    rw [Prod.norm_def,max_le_iff]
    exact ⟨(norm_sub_le _ _).trans (by
      have h := pmf_sup_le_one ((pairFirst_isPMF hj.1).prodDist (pairSecond_isPMF hj.1))
      linarith only [pmf_sup_le_one hj.1,h]),
      (norm_sub_le _ _).trans (by
        have h := pmf_sup_le_one ((pairFirst_isPMF hj.2).prodDist (pairSecond_isPMF hj.2))
        linarith only [pmf_sup_le_one hj.2,h])⟩
  have hscale (j : J) (_ : j ∈ K) (u : J) (_ : u ∈ D) (a : ℝ) (he : R j = a • u) :
      F j = a • G (j,u,a) := by
    have he₁ : pairResidual j.1 = a • u.1 := congrArg Prod.fst he
    have he₂ : pairResidual j.2 = a • u.2 := congrArg Prod.snd he
    unfold F G
    rw [twoUseOutput_expand,he₁,he₂]
    dsimp only [m₁,m₂]
    rw [twoUseOutput_smul_left,twoUseOutput_smul_right,twoUseOutput_smul_left,twoUseOutput_smul_right]
    simp [smul_add]
  have hsep (j : J) (hj : j ∈ K) (u : J) (hu : u ∈ D) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 2)
      (hn : ‖u‖ = 1) (he : R j = a • u) (hdj : d j = 0) : G (j,u,a) ≠ 0 := by
    unfold d at hdj
    have e₁ : pairFirst j.1 = p := sub_eq_zero.mp (norm_eq_zero.mp (by
      linarith only [hdj,norm_nonneg (pairFirst j.1-p),norm_nonneg (pairSecond j.1-p),
        norm_nonneg (pairFirst j.2-q),norm_nonneg (pairSecond j.2-q)]))
    have e₂ : pairSecond j.1 = p := sub_eq_zero.mp (norm_eq_zero.mp (by
      linarith only [hdj,norm_nonneg (pairFirst j.1-p),norm_nonneg (pairSecond j.1-p),
        norm_nonneg (pairFirst j.2-q),norm_nonneg (pairSecond j.2-q)]))
    have e₃ : pairFirst j.2 = q := sub_eq_zero.mp (norm_eq_zero.mp (by
      linarith only [hdj,norm_nonneg (pairFirst j.1-p),norm_nonneg (pairSecond j.1-p),
        norm_nonneg (pairFirst j.2-q),norm_nonneg (pairSecond j.2-q)]))
    have e₄ : pairSecond j.2 = q := sub_eq_zero.mp (norm_eq_zero.mp (by
      linarith only [hdj,norm_nonneg (pairFirst j.1-p),norm_nonneg (pairSecond j.1-p),
        norm_nonneg (pairFirst j.2-q),norm_nonneg (pairSecond j.2-q)]))
    intro hz
    by_cases h0 : a = 0
    · have hz' : twoUseLinear W p p q q u.1 u.2 = 0 := by
        simpa only [G,m₁,m₂,e₁,e₂,e₃,e₄,h0,zero_smul,add_zero,twoUseLinear] using hz
      obtain ⟨l,r⟩ := twoUseLinear_injective W hp hrank u.1 u.2
        (fun i => congrFun hu.1 i) (fun i => congrFun hu.2 i) hz'
      have : u = 0 := Prod.ext l r
      simp [this] at hn
    · have hF : F j = 0 := (hscale j hj u hu a he).trans (by rw [hz,smul_zero])
      have hprod : twoUseOutput W j.1 j.2 = prodDist (outputLaw W p q) (outputLaw W p q) := by
        have hb := sub_eq_zero.mp hF
        simpa only [m₁,m₂,e₁,e₂,e₃,e₄,twoUseOutput_product] using hb
      obtain ⟨l,r⟩ := htwo _ _
        ⟨hj.1,congrFun e₁,congrFun e₂⟩ ⟨hj.2,congrFun e₃,congrFun e₄⟩ hprod
      have hzl : pairResidual j.1 = 0 := by rw [pairResidual,e₁,e₂,← l,sub_self]
      have hzr : pairResidual j.2 = 0 := by rw [pairResidual,e₃,e₄,← r,sub_self]
      have hzu : a • u = 0 := he.symm.trans (Prod.ext hzl hzr)
      have := (smul_eq_zero.mp hzu).resolve_left h0
      simp [this] at hn
  obtain ⟨r,hr,C,hC,H⟩ := compact_normalized_inverse hK hD hDs d hd
    (fun _ _ => by unfold d; positivity) R hR (show 0 ≤ (2:ℝ) by norm_num) hRd hRb F G hG hscale hsep
  refine ⟨r/4,by positivity,((Fintype.card (X₁ × X₁):ℝ)+Fintype.card (X₂ × X₂))*C^2,by positivity,?_⟩
  intro j₁ j₂ h₁ h₂ h₁a h₁b h₂a h₂b
  let j : J := (j₁,j₂)
  have hdj : d j ≤ r := by
    have l₁ := (supNorm_diff_le_dist _ _).trans h₁a
    have l₂ := (supNorm_diff_le_dist _ _).trans h₁b
    have l₃ := (supNorm_diff_le_dist _ _).trans h₂a
    have l₄ := (supNorm_diff_le_dist _ _).trans h₂b
    dsimp [d,j]
    linarith only [l₁,l₂,l₃,l₄]
  have h := H j ⟨h₁,h₂⟩ hdj
  have hlim : ‖R j‖ ≤ C * Real.sqrt (shiftSq (F j)) :=
    h.trans (mul_le_mul_of_nonneg_left (supNorm_le_l2 (F j)) hC.le)
  have hF : ‖R j‖^2 ≤ C^2 * shiftSq (F j) := by
    have ht := pow_le_pow_left₀ (norm_nonneg _) hlim 2
    have hpos : 0 ≤ shiftSq (F j) := sum_nonneg (fun _ _ => sq_nonneg _)
    rwa [mul_pow,Real.sq_sqrt hpos] at ht
  have h₁' : ‖pairResidual j₁‖ ≤ ‖R j‖ := le_max_left _ _
  have h₂' : ‖pairResidual j₂‖ ≤ ‖R j‖ := le_max_right _ _
  have p₁ := (l2_sq_le_card_sup_sq (pairResidual j₁)).trans
    (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h₁' 2).trans hF) (by positivity))
  have p₂ := (l2_sq_le_card_sup_sq (pairResidual j₂)).trans
    (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h₂' 2).trans hF) (by positivity))
  have hform : F j = twoUseOutput W j₁ j₂ - prodDist
      (outputLaw W (pairFirst j₁) (pairFirst j₂)) (outputLaw W (pairSecond j₁) (pairSecond j₂)) := by
    dsimp [F,m₁,m₂,j]
    rw [twoUseOutput_prod]
  rw [← hform]
  linarith only [p₁,p₂]

end
end DMMAC
