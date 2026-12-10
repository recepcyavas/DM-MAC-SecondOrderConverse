import DMMACProof.PartitionCellDefinitions

/-! The first-kind split in Appendix A. All probabilities here are uniform on
the specified finite cell, with the centered vector computed in that cell. -/
namespace DMMAC
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
variable {Ω ι : Type*} [Fintype ι]

def centeredProj (C : Finset Ω) (A : Ω → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) (m : Ω) : ℝ := ⟪v, A m - cellMean C A⟫_ℝ

def LinearTailStable (θ : ℝ) (C : Finset Ω) (A : Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ v : EuclideanSpace ℝ ι, ‖v‖ = 1 → ∀ x : ℝ, 0 < x →
    cellWeight C (C.filter fun m => x < centeredProj C A v m) ≤ Real.exp (-(x^2)/(2*θ))

theorem avg_centeredProj (C D : Finset Ω) (hD : D.Nonempty) (A : Ω → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    cellAvg D (centeredProj C A v) = ⟪v,cellMean D A - cellMean C A⟫_ℝ := by
  have hn : (D.card:ℝ) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
  simp only [cellAvg, centeredProj, inner_sub_right, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hmean : ⟪v,cellMean D A⟫_ℝ = (D.card:ℝ)⁻¹ * ∑ m ∈ D, ⟪v,A m⟫_ℝ := by
    rw [cellMean,real_inner_smul_right,inner_sum]
  rw [hmean]
  field_simp

theorem centeredProj_zero (C : Finset Ω) (hC : C.Nonempty) (A : Ω → EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) : cellAvg C (centeredProj C A v) = 0 := by
  rw [avg_centeredProj C C hC, sub_self, inner_zero_right]

private theorem binEntropy_charge {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Real.binEntropy r * (1-r) ≤ 2*r*(-Real.log r) := by
  let s := 1-r
  have hs : 0 < s := sub_pos.mpr hr1
  have hsl : s ≤ 1 := by dsimp [s]; linarith
  have hlr : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr.le hr1.le)
  have ht : s * Real.log s⁻¹ ≤ r := by
    calc s * Real.log s⁻¹ ≤ s*(s⁻¹-1) :=
           mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hs)) hs.le
         _ = r := by rw [mul_sub,mul_inv_cancel₀ hs.ne',mul_one]; dsimp [s]; ring
  have hl : s ≤ -Real.log r := by dsimp [s]; linarith [Real.log_le_sub_one_of_pos hr]
  calc
    Real.binEntropy r * (1-r) = (r*(-Real.log r) + s*Real.log s⁻¹)*s := by
      rw [Real.binEntropy,Real.log_inv]
    _ ≤ (r*(-Real.log r)+r)*s :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl ht) hs.le
    _ = (r*(-Real.log r))*s + r*s := add_mul _ _ _
    _ ≤ (r*(-Real.log r))*1 + r*(-Real.log r) :=
      add_le_add (mul_le_mul_of_nonneg_left hsl (mul_nonneg hr.le hlr))
        (mul_le_mul_of_nonneg_left hl hr.le)
    _ = _ := by ring

/-- The nonempty strict tail is separated from its complement, and the split
pays for its binary entropy from the change in conditional mean. -/
theorem exists_linear_split [DecidableEq Ω] {θ : ℝ} (hθ : 0 < θ) {C : Finset Ω}
    (hC : C.Nonempty) (A : Ω → EuclideanSpace ℝ ι) (h : ¬LinearTailStable θ C A) :
    ∃ T : Finset Ω, T ⊆ C ∧ T.Nonempty ∧ (C \ T).Nonempty ∧
      Real.binEntropy (cellWeight C T) ≤ (1/θ) *
        (cellWeight C T * (1-cellWeight C T) * ‖cellMean T A-cellMean (C \ T) A‖^2) := by
  classical
  unfold LinearTailStable at h
  push Not at h
  obtain ⟨v,hv,x,hx,hprob⟩ := h
  let f := centeredProj C A v
  let T := C.filter (fun m => x < f m)
  let U := C \ T
  let r := cellWeight C T
  have hTC : T ⊆ C := filter_subset _ _
  have hr : 0 < r := (Real.exp_pos _).trans hprob
  have hT : T.Nonempty := by
    by_contra! hempty
    have : r = 0 := by simp [r,cellWeight,hempty]
    linarith
  have hCT : (0:ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hTT : (0:ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hxz : x < cellAvg T f := by
    apply (lt_div_iff₀ hTT).2
    calc x * T.card = ∑ _m ∈ T, x := by simp [nsmul_eq_mul, mul_comm]
         _ < _ := sum_lt_sum_of_nonempty hT (fun m hm => (mem_filter.mp hm).2)
  have hzero : cellAvg C f = 0 := centeredProj_zero C hC A v
  have hU : U.Nonempty := by
    by_contra! hempty
    have hsame : C = T := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hempty) hTC
    rw [← hsame] at hxz
    linarith
  have hUU : (0:ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hcard : (U.card:ℝ) + T.card = C.card := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hTC
  have hr1 : r < 1 := by
    change (T.card:ℝ)/C.card < 1
    apply (div_lt_one hCT).2
    linarith
  have hw : (1-r) = cellWeight C U := by
    unfold cellWeight
    change 1 - (T.card:ℝ) / C.card = U.card / C.card
    field_simp; linarith
  have mix : r*cellAvg T f + (1-r)*cellAvg U f = 0 := by
    rw [hw, ← hzero]
    unfold cellAvg cellWeight
    change ((T.card:ℝ)/C.card) * _ + _ = _
    field_simp
    have hs := sum_sdiff hTC (f := f)
    nlinarith only [hs]
  have hm : ⟪v,cellMean T A-cellMean U A⟫_ℝ = cellAvg T f - cellAvg U f := by
    rw [avg_centeredProj C T hT, avg_centeredProj C U hU]
    simp only [inner_sub_right]
    ring
  have hz : cellAvg T f = (1-r)*⟪v,cellMean T A-cellMean U A⟫_ℝ := by
    rw [hm]; nlinarith only [mix]
  have horth : ⟪v,cellMean T A-cellMean U A⟫_ℝ^2 ≤ ‖cellMean T A-cellMean U A‖^2 := by
    have h' := abs_real_inner_le_norm v (cellMean T A-cellMean U A)
    rw [hv,one_mul] at h'
    exact (sq_le_sq).2 (by simpa only [abs_norm] using h')
  have hx2 : x^2 ≤ (1-r)^2 * ‖cellMean T A-cellMean U A‖^2 := by
    calc x^2 ≤ (cellAvg T f)^2 := by nlinarith [hxz,hx]
         _ = (1-r)^2*⟪v,cellMean T A-cellMean U A⟫_ℝ^2 := by rw [hz,mul_pow]
         _ ≤ _ := mul_le_mul_of_nonneg_left horth (sq_nonneg _)
  have hh : Real.log r * (2*θ) > -(x^2) := by
    have hg := Real.log_lt_log (Real.exp_pos _) hprob
    rw [Real.log_exp] at hg
    exact (div_lt_iff₀ (by positivity : 0 < 2*θ)).1 hg
  refine ⟨T,hTC,hT,hU,?_⟩
  change Real.binEntropy r ≤ 1/θ*(r*(1-r)*‖cellMean T A-cellMean U A‖^2)
  rw [one_div,inv_mul_eq_div]
  apply (le_div_iff₀ hθ).2
  apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr hr1)).1
  have he := mul_le_mul_of_nonneg_right (binEntropy_charge hr hr1) hθ.le
  have hs := mul_le_mul_of_nonneg_left hx2 hr.le
  have ht := mul_le_mul_of_nonneg_left (show 2*θ*(-Real.log r) ≤ x^2 by linarith) hr.le
  linarith only [he,hs,ht]

end
end DMMAC
