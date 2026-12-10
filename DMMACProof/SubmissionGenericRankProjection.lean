import DMMACProof.SubmissionGenericRankRegular
import DMMACProof.SubmissionGenericGeometry

/-! Projecting the regular stationary rank-defect incidence. -/
namespace DMMAC.Genericity
open InfoTheory MeasureTheory Filter Topology
open Finset hiding expect
open Classical
noncomputable section
variable {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]

theorem fill_from_total {S : Type*} [Fintype S] (c : ℝ) (f : Option S → ℝ)
    (h : ∑ i, f i = c) : fillMarginal c (fun i => f (some i)) = f := by
  funext i
  cases i with
  | some _ => rfl
  | none =>
    rw [Fintype.sum_option] at h
    change c-(∑ i, f (some i)) = f none
    linarith

private theorem sum_second_tangent (W : Channel (Option I) (Option J) (Option O))
    (m : MarginalCoords I J) (h₁ : IsPMF (leftMarginal 1 m)) (h₂ : IsPMF (rightMarginal 1 m))
    (u : Option I → ℝ) (v : Option J → ℝ) (hu : ∑ i, u i=0)
    (hd : (stackedOutput W (leftMarginal 1 m) (rightMarginal 1 m)).transpose.mulVecLin (Sum.elim u v)=0) :
    ∑ j, v j = 0 := by
  have hz (y : Option O) := congrFun hd y
  simp only [stackedOutput_apply,Pi.zero_apply] at hz
  have h := congrArg (fun f : Option O → ℝ => ∑ y, f y) (funext hz)
  simp only [sum_const_zero,sum_add_distrib] at h
  rw [sum_comm (f := fun y a => u a*outputGivenFirst W (rightMarginal 1 m) a y),
    sum_comm (f := fun y b => v b*outputGivenSecond W (leftMarginal 1 m) b y)] at h
  simpa only [← mul_sum,(outputGivenFirst_isChannel W h₂ _).sum_eq_one,
    (outputGivenSecond_isChannel W h₁ _).sum_eq_one,mul_one,hu,zero_add] using h

private theorem output_tangent_eq (x : Coordinates (Option I) (Option J) O) (hx : valid x)
    (m d : MarginalCoords I J) (y : Option O) :
    (stackedOutput (channel x hx) (leftMarginal 1 m) (rightMarginal 1 m)).transpose.mulVecLin
      (Sum.elim (leftMarginal 0 d) (rightMarginal 0 d)) y =
      ∑ r, jointTangent m d r * entry x r y := by
  rw [stackedOutput_apply,Fintype.sum_prod_type]
  unfold outputGivenFirst outputGivenSecond outDist jointTangent
  simp only [channel,mul_sum,add_mul,sum_add_distrib]
  rw [sum_comm (f := fun b a => rightMarginal 0 d b*(leftMarginal 1 m a*entry x (a,b) y))]
  simp only [mul_assoc,mul_comm,mul_left_comm]

private theorem tangent_scale (m d : MarginalCoords I J) (c : ℝ) (r : Option I × Option J) :
    jointTangent m (c • d) r = c*jointTangent m d r := by
  have hl (i : Option I) : leftMarginal 0 (c • d) i = c*leftMarginal 0 d i := by
    cases i <;> simp [leftMarginal,fillMarginal,Pi.smul_apply,← mul_sum]
  have hr (j : Option J) : rightMarginal 0 (c • d) j = c*rightMarginal 0 d j := by
    cases j <;> simp [rightMarginal,fillMarginal,Pi.smul_apply,← mul_sum]
  unfold jointTangent
  rw [hl,hr]
  ring

/-- A deficient stacked matrix supplies a nonzero normalized tangent whose
first variation vanishes at every output letter, including the omitted one. -/
theorem normalized_null_of_rank_failure (x : Coordinates (Option I) (Option J) O) (hw : valid x)
    (m : MarginalCoords I J) (hp : IsPMF (leftMarginal 1 m)) (hq : IsPMF (rightMarginal 1 m))
    (hfail : ¬ outputRankCondition (channel x hw) (leftMarginal 1 m) (rightMarginal 1 m)) :
    ∃ (k : I ⊕ J) (d : {l : I ⊕ J // l≠k} → ℝ), ∀ y : Option O,
      (∑ r, jointTangent m (normalizedDirection k d) r * entry x r y)=0 := by
  let w := channel x hw
  have hn := mt (outputRank_of_tangent_injective w hp (rightMarginal 1 m)) hfail
  push Not at hn
  obtain ⟨u,v,hu,hnull,hne⟩ := hn
  have hv := sum_second_tangent w m hp hq u v hu hnull
  let q : MarginalCoords I J := Sum.elim (fun i => u (some i)) (fun j => v (some j))
  have hl : leftMarginal 0 q = u := fill_from_total 0 u hu
  have hr : rightMarginal 0 q = v := fill_from_total 0 v hv
  obtain ⟨k,hk⟩ : ∃ k, q k ≠ 0 := by
    by_contra! h
    have hu' : u=0 := by
      rw [← hl]
      funext a
      cases a <;> simp [leftMarginal,fillMarginal,h]
    have hv' : v=0 := by
      rw [← hr]
      funext a
      cases a <;> simp [rightMarginal,fillMarginal,h]
    tauto
  let d (l : {i : I ⊕ J // i ≠ k}) := (q k)⁻¹*q l.1
  have hg : normalizedDirection k d = (q k)⁻¹ • q := by
    funext l
    by_cases he : l=k
    · subst l; simp [normalizedDirection,hk]
    · simp [normalizedDirection,d,he]
  refine ⟨k,d,?_⟩
  intro y
  rw [hg]
  simp only [tangent_scale,mul_assoc,← mul_sum]
  have h := congrFun hnull y
  rw [← hl,← hr] at h
  have he : (∑ r, jointTangent m q r*entry x r y)=0 := (output_tangent_eq x hw m q y).symm.trans h
  rw [he,mul_zero]

/-- A deficient stacked matrix at an interior optimizer supplies all
the zero equations, with one nonzero projective tangent coordinate fixed to one. -/
theorem exists_border_zero (α : Set.Ioc (0:ℝ) 1) {z : JointCoords I J O}
    (hz : interiorPoint z) (hopt : objectiveChart α.1 z =
      weightedCapacity (channel z.1 (fun i y => (hz.1 i y).le)) α)
    (hfail : ¬ outputRankCondition (channel z.1 (fun i y => (hz.1 i y).le))
      (leftMarginal 1 z.2) (rightMarginal 1 z.2)) :
    ∃ (k : I ⊕ J) (d : {l : I ⊕ J // l ≠ k} → ℝ),
      stationaryResidual α.1 k (z.1,(z.2,d)) = 0 := by
  obtain ⟨hp,hq⟩ := interiorPoint_pmfs hz
  obtain ⟨k,d,hd⟩ := normalized_null_of_rank_failure z.1 (fun i y => (hz.1 i y).le) z.2 hp hq hfail
  refine ⟨k,d,?_⟩
  funext l
  cases l with
  | inl a => exact interior_stationarity α hz hopt (Pi.single a 1)
  | inr o => exact hd (some o)

/-- The regular part of each projective chart projects to a channel-null
set at the sharp output threshold. -/
theorem regular_border_null (α : ℝ) (k : I ⊕ J) (hd : Fintype.card I+Fintype.card J ≤ Fintype.card O) :
    volume (Prod.fst '' {s : BorderPoint O k | interiorPoint (primal s) ∧
      Function.Surjective (fderiv ℝ (stationaryResidual α k) s) ∧ stationaryResidual α k s = 0}) = 0 := by
  apply project_regular_locus_null {s : BorderPoint O k | interiorPoint (primal s)} (stationaryResidual α k)
  · exact open_interiorPoint.preimage (by unfold primal; fun_prop)
  · exact fun s hs => (stationaryResidual_smooth α k hs).contDiffWithinAt
  · have he : Fintype.card {l : I ⊕ J // l ≠ k} = Fintype.card (I ⊕ J)-1 := by simp
    have hn : 0 < Fintype.card (I ⊕ J) := Fintype.card_pos_iff.mpr ⟨k⟩
    simp only [BorderAux,MarginalCoords,Module.finrank_prod,Module.finrank_pi,he,Fintype.card_sum] at *
    omega

/-- One exceptional set works for every interior maximizing input for which
the multiplier criterion holds. -/
theorem ae_rank_if_noMultiplier (α : Set.Ioc (0:ℝ) 1)
    (hd : Fintype.card I+Fintype.card J ≤ Fintype.card O) :
    ∀ᵐ x : Coordinates (Option I) (Option J) O ∂volume, ∀ m : MarginalCoords I J,
      ∀ hz : interiorPoint (x,m), objectiveChart α.1 (x,m) =
        weightedCapacity (channel x (fun i y => (hz.1 i y).le)) α →
      noMultiplier (x,m) α → outputRankCondition (channel x (fun i y => (hz.1 i y).le))
        (leftMarginal 1 m) (rightMarginal 1 m) := by
  have hev (k : I ⊕ J) : ∀ᵐ x ∂volume, x ∉ Prod.fst '' {s : BorderPoint O k | interiorPoint (primal s) ∧
      Function.Surjective (fderiv ℝ (stationaryResidual α.1 k) s) ∧ stationaryResidual α.1 k s = 0} := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using regular_border_null α.1 k hd
  filter_upwards [ae_all_iff.mpr hev] with x hx
  intro m hz hop hm
  by_contra hf
  obtain ⟨k,d,he⟩ := exists_border_zero α hz hop hf
  exact hx k ⟨(x,m,d),⟨hz,stationaryResidual_regular α.1 k hz hm,he⟩,rfl⟩

/-- Sharp-threshold one-use rank for almost every positive channel, at
every interior optimizing product law, for at least three active symbols of
user 2. In this chart the sizes of the alphabets are |I|+1, |J|+1, |O|+1. -/
theorem ae_interior_rank_many_columns [Nonempty I] (hj : 2 ≤ Fintype.card J)
    (α : Set.Ioc (0:ℝ) 1) (hd : Fintype.card I+Fintype.card J ≤ Fintype.card O) :
    ∀ᵐ x : Coordinates (Option I) (Option J) O ∂volume, ∀ m : MarginalCoords I J,
      ∀ hz : interiorPoint (x,m), objectiveChart α.1 (x,m) =
        weightedCapacity (channel x (fun i y => (hz.1 i y).le)) α →
      outputRankCondition (channel x (fun i y => (hz.1 i y).le))
        (leftMarginal 1 m) (rightMarginal 1 m) := by
  have hi := Fintype.card_pos (α := I)
  have hB : 3 ≤ Fintype.card (Option J) := by simp; omega
  have hA : 2 ≤ Fintype.card (Option I) := by simp; omega
  have hs := column_incidence_codimension hA hB (d := Fintype.card O) (by simp; omega)
  have hsize : Fintype.card I+Fintype.card (Option J)+Fintype.card O <
      Fintype.card (Option J)*Fintype.card O := by simpa using hs
  let : Nontrivial (Option J) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨o,o',hoo⟩ : ∃ o o' : O, o ≠ o' := by
    let : Nontrivial O := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_pair_ne O
  filter_upwards [ae_rank_if_noMultiplier α hd,
    ae_stationarity_multipliers_zero (B := Option J) α.1 α.2.1 hoo hsize] with x hr hm
  intro m hz he
  apply hr m hz he
  intro R Q v u y w η hpc _ hmul
  apply hm (entry x) (channel x (fun i y => (hz.1 i y).le)).stochastic hz.1 (fun _ _ => rfl)
    (leftMarginal 1 m) (interiorPoint_pmfs hz).1 hz.2.1 R Q v u y w η hpc
  intro i j k
  have hc : mixRow (leftMarginal 1 m) (fun i => entry x (i,j)) =
      rowMixture x (columnWeight (leftMarginal 1 m) j) := by
    funext z
    exact (combined_column x (leftMarginal 1 m) j z).symm
  simpa only [hc] using hmul i j k

end
end DMMAC.Genericity

