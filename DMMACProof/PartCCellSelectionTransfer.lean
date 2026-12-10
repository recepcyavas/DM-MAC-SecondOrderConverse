import DMMACProof.PartCCellSelection

/-! Transfer the averaged characteristic-function limit through the squared cell error. -/

namespace DMMAC
open InfoTheory Filter MeasureTheory
open Finset hiding expect
open scoped BigOperators Topology RealInnerProductSpace InnerProductSpace
open Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem expect_sqrt_le_sqrt_expect {S : Type*} [Fintype S] {p : S → ℝ}
    (hp : IsPMF p) (f : S → ℝ) (hf : ∀ s, 0 ≤ f s) :
    expect p (fun x => Real.sqrt (f x)) ≤ Real.sqrt (expect p f) := by
  have h := variance_nonneg hp.nonneg (fun x => Real.sqrt (f x))
  rw [variance_eq hp] at h
  simp only [Real.sq_sqrt (hf _)] at h
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp h)

theorem finiteVectorLaw_charFun_perturbation {S : Type*} [Fintype S] {p : S → ℝ}
    (hp : IsPMF p) (x y : S → E) (u : E) :
    ‖charFun (finiteVectorLaw p hp x : Measure E) u -
      charFun (finiteVectorLaw p hp y : Measure E) u‖ ≤
      ‖u‖ * Real.sqrt (expect p (fun z => ‖x z-y z‖^2)) := by
  rw [finiteVectorLaw_charFun,finiteVectorLaw_charFun]
  have he : expectComplex p (fun z => cf ⟪x z,u⟫_ℝ) -
      expectComplex p (fun z => cf ⟪y z,u⟫_ℝ) =
      expectComplex p (fun z => cf ⟪x z,u⟫_ℝ - cf ⟪y z,u⟫_ℝ) := by
    simp [expectComplex,mul_sub,sum_sub_distrib]
  rw [he]
  refine (norm_expectComplex_le hp _).trans ?_
  calc
    _ ≤ expect p (fun z => ‖u‖*‖x z-y z‖) := expect_mono hp.nonneg (fun z => by
      have hd := norm_cf_sub_le ⟪x z,u⟫_ℝ ⟪y z,u⟫_ℝ
      rw [← inner_sub_left] at hd
      exact hd.trans ((abs_real_inner_le_norm (x z-y z) u).trans_eq (mul_comm _ _)))
    _ = ‖u‖*expect p (fun z => Real.sqrt (‖x z-y z‖^2)) := by
      rw [expect_const_mul]
      simp only [Real.sqrt_sq (norm_nonneg _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (expect_sqrt_le_sqrt_expect hp _ (fun _ => sq_nonneg _))
      (norm_nonneg _)

/-- The finite-law version of (cf_zeta), followed by averaging over the cells. -/
theorem averaged_charFun_limit_of_L2 {L S : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, Fintype (S n)]
    (p : (n : ℕ) → L n → ℝ) (hp : ∀ n, IsPMF (p n))
    (q : (n : ℕ) → L n → S n → ℝ) (hq : ∀ n i, IsPMF (q n i))
    (x y : (n : ℕ) → L n → S n → E) (ν : ProbabilityMeasure E)
    (hL2 : Tendsto (fun n => expect (p n) (fun i =>
      expect (q n i) (fun z => ‖x n i z-y n i z‖^2))) atTop (𝓝 0))
    (hcf : ∀ u, Tendsto (fun n => expect (p n) (fun i =>
      ‖charFun (finiteVectorLaw (q n i) (hq n i) (y n i) : Measure E) u -
        charFun (ν : Measure E) u‖)) atTop (𝓝 0)) :
    ∀ u, Tendsto (fun n => expect (p n) (fun i =>
      ‖charFun (finiteVectorLaw (q n i) (hq n i) (x n i) : Measure E) u -
        charFun (ν : Measure E) u‖)) atTop (𝓝 0) := by
  intro u
  let B (n : ℕ) (i : L n) := expect (q n i) (fun z => ‖x n i z-y n i z‖^2)
  let A (n : ℕ) (i : L n) := ‖charFun (finiteVectorLaw (q n i) (hq n i) (y n i) : Measure E) u -
        charFun (ν : Measure E) u‖
  have hB (n : ℕ) (i : L n) : 0 ≤ B n i := expect_nonneg (hq n i).nonneg (fun _ => sq_nonneg _)
  have h0 := (Real.continuous_sqrt.tendsto 0).comp hL2
  have h1 : Tendsto (fun n => ‖u‖*Real.sqrt (expect (p n) (B n)) +
      expect (p n) (A n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero,zero_add] using
      (h0.const_mul ‖u‖).add (hcf u)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
  · exact fun n => expect_nonneg (hp n).nonneg (fun _ => norm_nonneg _)
  · intro n
    let X (i : L n) := charFun (finiteVectorLaw (q n i) (hq n i) (x n i) : Measure E) u
    let Y (i : L n) := charFun (finiteVectorLaw (q n i) (hq n i) (y n i) : Measure E) u
    let a := charFun (ν : Measure E) u
    have hpoint (i : L n) : ‖X i-a‖ ≤ ‖u‖*Real.sqrt (B n i)+A n i := by
      rw [show X i-a=(X i-Y i)+(Y i-a) by ring]
      exact (norm_add_le _ _).trans (add_le_add
        (finiteVectorLaw_charFun_perturbation (hq n i) (x n i) (y n i) u) le_rfl)
    calc
      _ ≤ expect (p n) (fun i => ‖u‖*Real.sqrt (B n i)+A n i) :=
        expect_mono (hp n).nonneg hpoint
      _ = ‖u‖*expect (p n) (fun i => Real.sqrt (B n i))+expect (p n) (A n) := by
        rw [expect_add,expect_const_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
        (expect_sqrt_le_sqrt_expect (hp n) _ (hB n)) (norm_nonneg _)) le_rfl

end
end DMMAC
