import DMMACProof.QuadraticMoments

/-! Selecting a quadratic test and a nontrivial high-deviation set. -/
namespace DMMAC
open Finset QCalc
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {Ω d : Type*} [Fintype d]

def quadXi (C : Finset Ω) (A : Ω → EuclideanSpace ℝ d) (Q : Matrix d d ℝ) (x : Ω) : ℝ :=
  quadEval Q (A x-cellMean C A) - cellAvg C (fun y => quadEval Q (A y-cellMean C A))

theorem quadXi_zero {C : Finset Ω} (hC : C.Nonempty) (A : Ω → EuclideanSpace ℝ d) (Q : Matrix d d ℝ) :
    cellAvg C (quadXi C A Q) = 0 := by
  unfold quadXi
  change avgL C _ = 0
  rw [lin_sub]
  change _ - cellAvg C _ = 0
  rw [avg_const hC]
  exact sub_self _

theorem quadXi_smul (C : Finset Ω) (A : Ω → EuclideanSpace ℝ d)
    (Q : Matrix d d ℝ) (c : ℝ) (x : Ω) : quadXi C A (c • Q) x = c * quadXi C A Q x := by
  unfold quadXi quadEval
  simp_rw [quadPair_smul_left]
  rw [show cellAvg C (fun y => c * quadPair Q (quadOuter (A y - cellMean C A))) =
      c * cellAvg C (fun y => quadPair Q (quadOuter (A y-cellMean C A))) from lin_mul (avgL C) _ _]
  ring

private theorem frob_zero {Q : Matrix d d ℝ} (h : quadFrobSq Q = 0) : Q = 0 := by
  ext i j
  have he := (sum_eq_zero_iff_of_nonneg (fun ij (_ : ij ∈ (univ : Finset (d×d))) =>
    sq_nonneg (Q ij.1 ij.2))).1 h (i,j) (mem_univ _)
  change Q i j ^ 2 = 0 at he
  simpa using he

/-- Scaling an offending test to unit Frobenius norm. Symmetry was needed
only to select the offending matrix in the variance hypothesis. -/
theorem quad_unit_violation {C : Finset Ω} (A : Ω → EuclideanSpace ℝ d)
    {T : ℝ} (hbad : ¬quadStable T C A) :
    ∃ Q : Matrix d d ℝ, quadFrobSq Q = 1 ∧ T < cellAvg C (fun x => (quadXi C A Q x)^2) := by
  unfold quadStable at hbad
  push Not at hbad
  obtain ⟨Q,_,h⟩ := hbad
  change T * quadFrobSq Q < cellAvg C (fun x => (quadXi C A Q x)^2) at h
  have hne : quadFrobSq Q ≠ 0 := by
    intro hz
    have hq := frob_zero hz
    subst Q
    simp [quadFrobSq,quadXi,quadEval,quadPair,cellAvg] at h
  have hp : 0 < quadFrobSq Q := (quadFrobSq_nonneg Q).lt_of_ne' hne
  let c := (Real.sqrt (quadFrobSq Q))⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.2 hp)
  have hunit : c^2 * quadFrobSq Q = 1 := by
    unfold c
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hne]
  refine ⟨c • Q,(quadFrobSq_smul c Q).trans hunit,?_⟩
  simp_rw [quadXi_smul,mul_pow]
  change _ < avgL C _
  rw [lin_mul]
  have h' := mul_lt_mul_of_pos_left h (sq_pos_of_pos hc)
  change _ < c^2 * cellAvg C (fun x => (quadXi C A Q x)^2)
  calc T = c^2 * (T * quadFrobSq Q) := by rw [← mul_assoc, mul_comm (c^2) T, mul_assoc, hunit,mul_one]
       _ < _ := h'

theorem quadXi_abs_le {C : Finset Ω} (hC : C.Nonempty) (A : Ω → EuclideanSpace ℝ d)
    {R : ℝ} (hb : ∀ x ∈ C, ‖A x-cellMean C A‖^2 ≤ R)
    {Q : Matrix d d ℝ} (hQ : quadFrobSq Q = 1) :
    ∀ x ∈ C, |quadXi C A Q x| ≤ 2*R := by
  let z := fun x => quadEval Q (A x - cellMean C A)
  have hpoint (x) (hx : x ∈ C) : |z x| ≤ R := (abs_quadEval_le Q _ hQ).trans (hb x hx)
  have hu : cellAvg C z ≤ R := (avg_mono (fun x hx => (abs_le.mp (hpoint x hx)).2)).trans_eq (avg_const hC R)
  have hl : -R ≤ cellAvg C z := (avg_const hC (-R)).symm.trans_le (avg_mono (fun x hx => (abs_le.mp (hpoint x hx)).1))
  intro x hx
  change |z x-cellAvg C z| ≤ _
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (hpoint x hx)).1], by linarith [(abs_le.mp (hpoint x hx)).2]⟩

variable [DecidableEq Ω]

/-- Retain the larger of the positive and negative tails. The lower tail is
implemented by reversing the test matrix. -/
theorem choose_quad_event {C : Finset Ω} (hC : C.Nonempty) (A : Ω → EuclideanSpace ℝ d)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R) (hb : ∀ x ∈ C, ‖A x-cellMean C A‖^2 ≤ R)
    (hbad : ¬quadStable (2*a^2) C A) :
    ∃ (Q : Matrix d d ℝ) (T : Finset Ω), quadFrobSq Q = 1 ∧ T ⊆ C ∧ T.Nonempty ∧
      (C \ T).Nonempty ∧ (∀ x ∈ T, a < quadXi C A Q x) ∧
      a^2 / (8*R^2) ≤ cellWeight C T := by
  classical
  obtain ⟨Q,hQ,hvar⟩ := quad_unit_violation A hbad
  let z := quadXi C A Q
  let plus := C.filter (fun x => a < z x)
  let minus := C.filter (fun x => a < -z x)
  have hpC : plus ⊆ C := filter_subset ..
  have hmC : minus ⊆ C := filter_subset ..
  let M := 2*R
  have hz := quadXi_abs_le hC A hb hQ
  let ip := fun x => if x ∈ plus then (1:ℝ) else 0
  let im_ := fun x => if x ∈ minus then (1:ℝ) else 0
  have hpiece : cellAvg C (fun x => (z x)^2) ≤ a^2 + M^2 * (cellWeight C plus + cellWeight C minus) := by
    calc
      _ ≤ cellAvg C (fun x => a^2 + M^2*(ip x+im_ x)) := by
        apply avg_mono
        intro x hx
        have hAbs : |z x| ≤ M := hz x hx
        have hb2 : (z x)^2 ≤ M^2 := sq_le_sq' (abs_le.mp hAbs).1 (abs_le.mp hAbs).2
        by_cases hp : a < z x <;> by_cases hm : a < -z x
        all_goals simp [ip,im_,plus,minus,hx,hp,hm]
        all_goals nlinarith
      _ = _ := by
        change avgL C _ = _
        rw [lin_add,lin_mul,lin_add]
        change cellAvg C _ + M^2*(cellAvg C ip + cellAvg C im_) = _
        rw [avg_const hC,avg_indicator hpC,avg_indicator hmC]
  have hcut : a^2 / (8*R^2) ≤ cellWeight C plus ∨ a^2 / (8*R^2) ≤ cellWeight C minus := by
    by_contra! h
    have hden : 0 < 8*R^2 := by positivity
    have h1 := (lt_div_iff₀ hden).1 h.1
    have h2 := (lt_div_iff₀ hden).1 h.2
    dsimp [M] at hpiece
    change 2*a^2 < cellAvg C (fun x => (z x)^2) at hvar
    nlinarith
  have finish {Q' : Matrix d d ℝ} {T : Finset Ω} (hn : quadFrobSq Q' = 1)
      (ht : T ⊆ C) (htail : ∀ x ∈ T, a < quadXi C A Q' x)
      (hprob : a^2/(8*R^2) ≤ cellWeight C T) :
      T.Nonempty ∧ (C \ T).Nonempty := by
    constructor
    · by_contra he
      rw [not_nonempty_iff_eq_empty.mp he] at hprob
      simp [cellWeight] at hprob
      exact (not_le_of_gt (by positivity : 0 < a^2 / (8*R^2))) (by simpa [cellWeight] using hprob)
    · by_contra he
      have heq : C ⊆ T := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he)
      have hlo := avg_mono (fun x (hx : x ∈ C) => (htail x (heq hx)).le)
      rw [avg_const hC, quadXi_zero hC A Q'] at hlo
      linarith
  rcases hcut with h | h
  · have hh : ∀ x ∈ plus, a < quadXi C A Q x := fun _ hx => (mem_filter.mp hx).2
    obtain ⟨h₁,h₂⟩ := finish hQ hpC hh h
    exact ⟨Q,plus,hQ,hpC,h₁,h₂,hh,h⟩
  · let Q' : Matrix d d ℝ := (-1:ℝ) • Q
    have hn : quadFrobSq Q' = 1 := by
      rw [show Q' = (-1:ℝ) • Q from rfl,quadFrobSq_smul,hQ]
      norm_num
    have hh : ∀ x ∈ minus, a < quadXi C A Q' x := by
      intro x hx
      have h' := (mem_filter.mp hx).2
      change a < quadXi C A ((-1:ℝ) • Q) x
      rw [quadXi_smul,neg_one_mul]
      exact h'
    obtain ⟨h₁,h₂⟩ := finish hn hmC hh h
    exact ⟨Q',minus,hn,hmC,h₁,h₂,hh,h⟩

end
end DMMAC
