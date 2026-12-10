import DMMACProof.QuadraticPotential
import DMMACProof.QuadraticTail

/-! The entropy cost of one quadratic split, including all subsequent
refinements within its two sides. -/
namespace DMMAC
open Finset QCalc
open scoped BigOperators InnerProductSpace
noncomputable section
variable {Ω d : Type*} [DecidableEq Ω] [Fintype d]

private theorem splitWeight {C T : Finset Ω} (hC : C.Nonempty) (ht : T ⊆ C)
    (P : Finpartition C) (hsep : ∀ D ∈ P.parts, D ⊆ T ∨ D ⊆ C \ T) :
    partAvg P (fun D => if D ⊆ T then (1:ℝ) else 0) = cellWeight C T := by
  classical
  rw [← avg_indicator ht, ← partAvg_cellAvg P hC]
  apply partAvg_congrOn
  intro D hD
  have hn := P.nonempty_of_mem_parts hD
  by_cases hs : D ⊆ T
  · simp only [hs,ite_true]
    exact (avg_const hn (1:ℝ)).symm.trans (avg_congr (fun x hx => by simp [hs hx]))
  · simp only [hs,ite_false]
    have hc := (hsep D hD).resolve_left hs
    exact (avg_const hn (0:ℝ)).symm.trans (avg_congr (fun x hx => by simp [(mem_sdiff.mp (hc hx)).2]))

omit [DecidableEq Ω] in
private theorem childXi {C D : Finset Ω} (hC : C.Nonempty) (hD : D.Nonempty)
    (A : Ω → EuclideanSpace ℝ d) (Q : Matrix d d ℝ) :
    cellAvg D (quadXi C A Q) = quadPair Q (cellCov D A-cellCov C A) +
      quadEval Q (cellMean D A-cellMean C A) := by
  unfold quadXi
  change avgL D _ = _
  rw [lin_sub]
  change cellAvg D _ - cellAvg D _ = _
  rw [avg_const hD,cellAvg_quad_shift hD, cellAvg_quad_center hC, quadPair_sub_right]
  ring

/-- The tail inside every child lying on the selected side gives a lower bound
on the change of its first or its second moment. -/
private theorem quadraticLevel_cost {C T : Finset Ω} (hC : C.Nonempty) (ht : T ⊆ C)
    (P : Finpartition C) (hsep : ∀ D ∈ P.parts, D ⊆ T ∨ D ⊆ C \ T)
    (A : Ω → EuclideanSpace ℝ d) {a β : ℝ} (ha : 0 < a)
    {Q : Matrix d d ℝ} (hQ : quadFrobSq Q = 1) (htail : ∀ x ∈ T, a < quadXi C A Q x)
    (hcap : ∀ v : EuclideanSpace ℝ d,
      cellAvg C (fun x => ⟪v,A x-cellMean C A⟫_ℝ^2) ≤ 2*β*‖v‖^2) :
    cellWeight C T * a^2 ≤ (partAvg P (fun D => cellPsi β D A)-cellPsi β C A) +
      (2*a)*(partPhi P A-‖cellMean C A‖^2) := by
  let χ := fun D : Finset Ω => if D ⊆ T then (1:ℝ) else 0
  let v := fun D => quadFrobSq (cellCov D A - cellCov C A)
  let g := fun D => ‖cellMean D A - cellMean C A‖^2
  have hcell (D : Finset Ω) (hD : D ∈ P.parts) : a^2 * χ D ≤ v D + (2*a)*g D := by
    by_cases hs : D ⊆ T
    · have hn := P.nonempty_of_mem_parts hD
      have hmean : a ≤ cellAvg D (quadXi C A Q) :=
        (avg_const hn a).symm.trans_le (avg_mono (fun x hx => (htail x (hs hx)).le))
      rw [childXi hC hn A Q] at hmean
      have hp := quadPair_young (K := cellCov D A-cellCov C A) ha hQ
      have hm := (le_abs_self _).trans (abs_quadEval_le Q (cellMean D A-cellMean C A) hQ)
      have hdiff : a/2 - g D ≤ v D/(2*a) := by
        dsimp [v,g]
        linarith only [hmean,hp,hm]
      have hscaled := (le_div_iff₀ (show 0 < 2*a by positivity)).1 hdiff
      simp only [χ,hs,ite_true,mul_one]
      linarith only [hscaled]
    · simp only [χ,hs,ite_false,mul_zero]
      exact add_nonneg (quadFrobSq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have hm := partAvg_mono P hcell
  change mixL P (fun D => a^2*χ D) ≤ mixL P (fun D => v D + 2*a*g D) at hm
  rw [lin_mul,lin_add,lin_mul] at hm
  change a^2*partAvg P χ ≤ partAvg P v + 2*a*partAvg P g at hm
  rw [show partAvg P χ = cellWeight C T from splitWeight hC ht P hsep,
    show partAvg P g = _ from partPhi_center hC P A] at hm
  rw [mul_comm (cellWeight C T)]
  exact hm.trans (add_le_add (quad_potential_increment hC P A hcap) le_rfl)

private theorem entropy_le_mass {ρ a R ell : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hr : a^2/(8*R^2) ≤ ρ) (hr1 : ρ ≤ 1) (hell : 1+Real.log (8*R^2/a^2) ≤ ell) :
    Real.binEntropy ρ ≤ ell*ρ := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have invle : ρ⁻¹ ≤ 8*R^2/a^2 := by
    have h := (div_le_iff₀ (show 0 < 8*R^2 by positivity)).mp hr
    apply (le_div_iff₀ (sq_pos_of_pos ha)).2
    calc ρ⁻¹ * a^2 ≤ ρ⁻¹ * (ρ*(8*R^2)) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hρ.le)
         _ = _ := by field_simp
  have hlog := Real.log_le_log (inv_pos.mpr hρ) invle
  have hab : (1-ρ)*Real.log ((1-ρ)⁻¹) ≤ ρ := by
    have h := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hr1)
    simp only [Real.negMulLog] at h
    rw [Real.log_inv]
    nlinarith only [h]
  unfold Real.binEntropy
  nlinarith only [hab,mul_le_mul_of_nonneg_left hlog hρ.le,
    mul_le_mul_of_nonneg_right hell hρ.le]

/-- A quadratic violation produces a nontrivial split. Every partition
separating the split pays its entropy using its actual mean and covariance
energy increments. -/
theorem quadraticSplitCharge {C : Finset Ω} (hC : C.Nonempty) (A : Ω → EuclideanSpace ℝ d)
    {a R β ell : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hell : 1+Real.log (8*R^2/a^2) ≤ ell)
    (hb : ∀ x ∈ C, ‖A x-cellMean C A‖^2 ≤ R)
    (hcap : ∀ v : EuclideanSpace ℝ d, cellAvg C (fun x => ⟪v,A x-cellMean C A⟫_ℝ^2) ≤ 2*β*‖v‖^2)
    (hbad : ¬quadStable (2*a^2) C A) :
    ∃ T : Finset Ω, T ⊆ C ∧ T.Nonempty ∧ (C \ T).Nonempty ∧
      ∀ P : Finpartition C, (∀ D ∈ P.parts, D ⊆ T ∨ D ⊆ C \ T) →
      Real.binEntropy (cellWeight C T) ≤
        (2*ell/a)*(partPhi P A - ‖cellMean C A‖^2) +
        (ell/a^2)*(partAvg P (fun D => cellPsi β D A) - cellPsi β C A) := by
  obtain ⟨Q,T,hQ,ht,hn,hc,htail,hr⟩ := choose_quad_event hC A ha hR hb hbad
  have hr₁ : cellWeight C T ≤ 1 := by
    unfold cellWeight
    apply (div_le_iff₀ (by exact_mod_cast hC.card_pos)).2
    simpa using (show (T.card:ℝ) ≤ C.card by exact_mod_cast card_le_card ht)
  have hlogpos : 0 ≤ Real.log (8*R^2/a^2) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ (sq_pos_of_pos ha)).2
    have h := (div_le_iff₀ (show 0 < 8*R^2 by positivity)).mp (hr.trans hr₁)
    linarith
  have he : 0 ≤ ell := by linarith
  refine ⟨T,ht,hn,hc,?_⟩
  intro P hs
  let dPhi := partPhi P A - ‖cellMean C A‖^2
  let dPsi := partAvg P (fun D => cellPsi β D A) - cellPsi β C A
  have h := quadraticLevel_cost hC ht P hs A ha hQ htail hcap
  change cellWeight C T * a^2 ≤ dPsi + (2*a)*dPhi at h
  have hρ := (le_div_iff₀ (sq_pos_of_pos ha)).2 h
  calc Real.binEntropy (cellWeight C T) ≤ ell*cellWeight C T := entropy_le_mass ha hR hr hr₁ hell
       _ ≤ ell*((dPsi+(2*a)*dPhi)/a^2) := mul_le_mul_of_nonneg_left hρ he
       _ = _ := by change _ = (2*ell/a)*dPhi+(ell/a^2)*dPsi; field_simp; ring

end
end DMMAC
