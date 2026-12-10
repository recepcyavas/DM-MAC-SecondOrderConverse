import DMMACProof.PartCCellSelectionTransfer
import DMMACProof.PartCReference
import DMMACProof.RectangleSequence
import DMMACProof.PartitionRates
import DMMACProof.LabelQuadratic
import DMMACProof.ProductVariance
import DMMACProof.GaussianThreshold

/-! Lemma 12 for the retained DM-MAC and the actual centered cell information sums. -/

namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory Filter
open Finset hiding expect
open scoped BigOperators RealInnerProductSpace InnerProductSpace Topology
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

abbrev ActiveDensitySpace := EuclideanSpace ℝ (Fin 2)

/-- The actual conditional law of the two centered cell information sums. -/
def partCCellZetaLaw (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) : ProbabilityMeasure ActiveDensitySpace :=
  finiteVectorLaw (pairCellLaw W c A B P S l)
    (pairCellLaw_isPMF W c A B hA hB P S l)
    (fun z => WithLp.toLp 2 (cellZeta W c P S l z))

/-- The two log-size costs before square-root normalization. -/
def partCCellSizeLoss (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) (l : P.parts × S.parts) : ℝ :=
  Real.log ((A.card : ℝ) / l.1.val.card) + Real.log ((B.card : ℝ) / l.2.val.card)

theorem partCCellSizeLoss_nonneg (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) (l : P.parts × S.parts) :
    0 ≤ partCCellSizeLoss P S l := by
  have h₁ : 0 < (l.1.val.card:ℝ) := by
    exact_mod_cast (P.nonempty_of_mem_parts l.1.property).card_pos
  have h₂ : 0 < (l.2.val.card:ℝ) := by
    exact_mod_cast (S.nonempty_of_mem_parts l.2.property).card_pos
  have h₁' : (l.1.val.card:ℝ) ≤ A.card := by
    exact_mod_cast (l.1.val.card_le_univ.trans_eq (Fintype.card_coe A))
  have h₂' : (l.2.val.card:ℝ) ≤ B.card := by
    exact_mod_cast (l.2.val.card_le_univ.trans_eq (Fintype.card_coe B))
  exact add_nonneg (Real.log_nonneg ((le_div_iff₀ h₁).2 (by simpa using h₁')))
    (Real.log_nonneg ((le_div_iff₀ h₂).2 (by simpa using h₂')))

theorem partCCellSizeLoss_eq_logDiff (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) (l : P.parts × S.parts) :
    partCCellSizeLoss P S l =
      (Real.log A.card-Real.log l.1.val.card)+(Real.log B.card-Real.log l.2.val.card) := by
  have h₁ : 0 < l.1.val.card := (P.nonempty_of_mem_parts l.1.property).card_pos
  have h₂ : 0 < l.2.val.card := (S.nonempty_of_mem_parts l.2.property).card_pos
  have h₁' : 0 < A.card := h₁.trans_le (l.1.val.card_le_univ.trans_eq (Fintype.card_coe A))
  have h₂' : 0 < B.card := h₂.trans_le (l.2.val.card_le_univ.trans_eq (Fintype.card_coe B))
  unfold partCCellSizeLoss
  rw [Real.log_div (by exact_mod_cast h₁'.ne') (by exact_mod_cast h₁.ne'),
    Real.log_div (by exact_mod_cast h₂'.ne') (by exact_mod_cast h₂.ne')]

theorem partCCellSizeLoss_expect (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B)) :
    expect (InfoTheory.dist (retainedJoint W c A B) (retainedPairTags P S))
      (partCCellSizeLoss P S) = partEntropy P + partEntropy S := by
  let : Nonempty A := hA.coe_sort
  let : Nonempty B := hB.coe_sort
  let p₁ := InfoTheory.dist (uniformPMF A) (cellLabel P)
  let p₂ := InfoTheory.dist (uniformPMF B) (cellLabel S)
  have hp₁ : IsPMF p₁ := uniformPMF_isPMF.dist _
  have hp₂ : IsPMF p₂ := uniformPMF_isPMF.dist _
  have hprod : InfoTheory.dist (retainedJoint W c A B) (retainedPairTags P S) =
      prodDist p₁ p₂ := by
    funext l
    rw [retainedPairTags_mass]
    simp only [p₁,p₂,prodDist,cellLabel_mass]
  have hx (l : P.parts × S.parts) : partCCellSizeLoss P S l =
      Real.log (1/p₁ l.1)+Real.log (1/p₂ l.2) := by
    simp [partCCellSizeLoss,p₁,p₂,cellLabel_mass,cellWeight,one_div,inv_div]
  rw [hprod]
  change expect (prodDist p₁ p₂) (fun l => partCCellSizeLoss P S l) = _
  simp_rw [hx]
  rw [expect_add,expect_prod_fst,expect_prod_snd]
  simp_rw [expect_const hp₁,expect_const hp₂]
  rw [← entropy_eq_expect,← entropy_eq_expect]
  exact congrArg₂ (·+·) (partition_entropy_uniform P) (partition_entropy_uniform S)

private theorem partCCell_successError (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B)) :
    expect (InfoTheory.dist (retainedJoint W c A B) (retainedPairTags P S))
      (fun l => 1-eventMass (pairCellLaw W c A B P S l) (retainedSuccess c A B)) =
      1-rectSuccess W c A B := by
  let μ := retainedJoint W c A B
  let L : RectangleObservation A B Y n → P.parts × S.parts := retainedPairTags P S
  have hμ := retainedJoint_isPMF W c hA hB
  rw [expect_sub,expect_const (hμ.dist L) 1,← retainedJoint_eventMass W c A B]
  congr 1
  unfold eventMass
  have h := expect_label_rows hμ L id (fun _ z => if retainedSuccess c A B z then (1:ℝ) else 0)
  simpa only [expect,mul_comm,pairCellLaw,id_eq,L,μ] using h.symm

private theorem pairCell_success_le_one (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) :
    eventMass (pairCellLaw W c A B P S l) (retainedSuccess c A B) ≤ 1 := by
  have h := pairCellLaw_isPMF W c A B hA hB P S l
  unfold eventMass
  exact (expect_mono (g := fun _ => 1) h.nonneg
    (fun _ => by split_ifs <;> norm_num)).trans_eq (expect_const h 1)

variable {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- The selected cells from Lemma 12. The hypotheses are the normalized label
entropy from Part A, the mean-squared comparison of Lemma 11, and the averaged
characteristic-function limit of Lemma 10. -/
theorem select_retained_cells (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    (w : (k : ℕ) → (P k).parts × (S k).parts →
      RectangleObservation (r k).first (r k).second Y (k+1) → ActiveDensitySpace)
    (ν : ProbabilityMeasure ActiveDensitySpace)
    (hentropy : Tendsto (fun k => (partEntropy (P k)+partEntropy (S k))/sqrtBlock k)
      atTop (𝓝 0))
    (hL2 : Tendsto (fun k =>
      expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
        (retainedPairTags (P k) (S k))) (fun l =>
        expect (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) l)
          (fun z => ‖(WithLp.toLp 2 (cellZeta W (c.code k) (P k) (S k) l z) :
            ActiveDensitySpace)-w k l z‖^2))) atTop (𝓝 0))
    (hcf : ∀ u, Tendsto (fun k =>
      expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
        (retainedPairTags (P k) (S k))) (fun l =>
        ‖expectComplex (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) l)
          (fun z => cf ⟪w k l z,u⟫_ℝ) - charFun (ν : Measure ActiveDensitySpace) u‖))
        atTop (𝓝 0)) :
    ∃ l : ∀ k, (P k).parts × (S k).parts,
      (∀ η > 0, ∀ᶠ k in atTop, 1-ε.1-η ≤
        eventMass (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) (l k))
          (retainedSuccess (c.code k) (r k).first (r k).second)) ∧
      Tendsto (fun k => partCCellSizeLoss (P k) (S k) (l k)/sqrtBlock k) atTop (𝓝 0) ∧
      Tendsto (fun k => partCCellZetaLaw W (c.code k) (r k).first_nonempty (r k).second_nonempty
        (P k) (S k) (l k)) atTop (𝓝 ν) := by
  let p (k : ℕ) := InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
      (retainedPairTags (P k) (S k))
  let q (k : ℕ) := pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k)
  let x (k : ℕ) (l : (P k).parts × (S k).parts)
      (z : RectangleObservation (r k).first (r k).second Y (k+1)) : ActiveDensitySpace :=
    WithLp.toLp 2 (cellZeta W (c.code k) (P k) (S k) l z)
  let err (k : ℕ) (l : (P k).parts × (S k).parts) :=
    1-eventMass (q k l) (retainedSuccess (c.code k) (r k).first (r k).second)
  let loss (k : ℕ) (l : (P k).parts × (S k).parts) := partCCellSizeLoss (P k) (S k) l/sqrtBlock k
  have hp (k : ℕ) : IsPMF (p k) :=
    (retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty).dist _
  have hq (k : ℕ) (l : (P k).parts × (S k).parts) : IsPMF (q k l) :=
    pairCellLaw_isPMF W (c.code k) (r k).first (r k).second (r k).first_nonempty (r k).second_nonempty
      (P k) (S k) l
  have hcf' := averaged_charFun_limit_of_L2 p hp q hq x w ν hL2 (by
    intro u
    have h := hcf u
    simp_rw [finiteVectorLaw_charFun]
    exact h)
  have hloss (k : ℕ) (l : (P k).parts × (S k).parts) : 0 ≤ loss k l :=
    div_nonneg (partCCellSizeLoss_nonneg (P k) (S k) l) (sqrtBlock_pos k).le
  have herr (k : ℕ) (l : (P k).parts × (S k).parts) : 0 ≤ err k l :=
    sub_nonneg.mpr (pairCell_success_le_one W (c.code k) (r k).first_nonempty (r k).second_nonempty
      (P k) (S k) l)
  have havge (k : ℕ) : expect (p k) (err k) ≤ ε.1 := by
    rw [show expect (p k) (err k) = _ from partCCell_successError W (c.code k)
      (r k).first_nonempty (r k).second_nonempty (P k) (S k)]
    linarith only [(r k).success_ge]
  have hl : Tendsto (fun k => expect (p k) (loss k)) atTop (𝓝 0) := by
    refine hentropy.congr (fun k => ?_)
    let h := partCCellSizeLoss_expect W (c.code k) (r k).first_nonempty (r k).second_nonempty (P k) (S k)
    change expect (p k) (partCCellSizeLoss (P k) (S k)) = _ at h
    simp [loss,div_eq_inv_mul,expect_const_mul,h]
  obtain ⟨l,_,hs,hls,hw⟩ := select_cells_weak_limit p hp
    (fun k l => finiteVectorLaw (q k l) (hq k l) (x k l)) ν loss err hloss herr
      ε.property.1.le ε.property.2.le havge hl hcf'
  refine ⟨l,fun η hη => ?_,hls,hw⟩
  filter_upwards [hs η hη] with k hk
  dsimp [err] at hk
  linarith only [hk]

/-- The normalized entropy estimate used by the selector follows from the
entropy scale of the Part A partitions. -/
theorem normalized_partition_entropy_tendsto (H : ℕ → ℝ) (K : ℝ)
    (h₀ : ∀ k, 0 ≤ H k)
    (hK : ∀ᶠ k in atTop, H k ≤ K*partitionEntropyScale (k+1)) :
    Tendsto (fun k => H k/sqrtBlock k) atTop (𝓝 0) := by
  have hn : Tendsto blockLengthReal atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hlog := Real.tendsto_log_atTop.comp hn
  have hpow := (tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp hlog
  have hinv := tendsto_inv_atTop_zero.comp hpow
  have ht : Tendsto (fun k => K*((Real.log (blockLengthReal k))^3)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using hinv.const_mul K
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun k => div_nonneg (h₀ k) (sqrtBlock_pos k).le)
  · filter_upwards [hK] with k hk
    have hnorm : partitionEntropyScale (k+1)/sqrtBlock k =
        ((Real.log (blockLengthReal k))^3)⁻¹ := by
      change (sqrtBlock k/(Real.log (blockLengthReal k))^3)/sqrtBlock k = _
      rw [div_eq_mul_inv,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (sqrtBlock_pos k).ne',one_mul]
    calc
      _ ≤ (K*partitionEntropyScale (k+1))/sqrtBlock k :=
        div_le_div_of_nonneg_right hk (sqrtBlock_pos k).le
      _ = _ := by rw [mul_div_assoc,hnorm]

/-- The centered Gaussian target in the selection theorem. -/
def partCCenteredGaussian (V : Matrix (Fin 2) (Fin 2) ℝ) :
    ProbabilityMeasure ActiveDensitySpace :=
  ⟨multivariateGaussian 0 V, inferInstance⟩

theorem partCCenteredGaussian_charFun (V : Matrix (Fin 2) (Fin 2) ℝ)
    (hV : V.PosSemidef) (u : ActiveDensitySpace) :
    charFun (partCCenteredGaussian V : Measure ActiveDensitySpace) u =
      Complex.exp ((-(dotProduct u.ofLp (Matrix.mulVec V u.ofLp)) / 2 : ℝ) : ℂ) := by
  change charFun (multivariateGaussian 0 V) u = _
  rw [charFun_multivariateGaussian hV]
  simp [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  congr 1
  ring


end
end DMMAC
