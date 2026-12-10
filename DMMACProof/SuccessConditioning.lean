import InfoTheoryLib.Probability.Variance

/-! Finite conditioning on a positive-probability event in Part A. -/
namespace DMMAC
open InfoTheory Finset
open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

noncomputable def eventMass (μ : Ω → ℝ) (S : Ω → Prop) [DecidablePred S] : ℝ :=
  expect μ (fun x => if S x then 1 else 0)

noncomputable def eventMean (μ : Ω → ℝ) (S : Ω → Prop) [DecidablePred S] (f : Ω → ℝ) : ℝ :=
  expect μ (fun x => if S x then f x else 0) / eventMass μ S

noncomputable def eventLaw (μ : Ω → ℝ) (S : Ω → Prop) [DecidablePred S] (x : Ω) : ℝ :=
  (if S x then μ x else 0) / eventMass μ S

theorem eventLaw_isPMF {μ : Ω → ℝ} (hμ : IsPMF μ) (S : Ω → Prop) [DecidablePred S]
    (hp : 0 < eventMass μ S) : IsPMF (eventLaw μ S) := by
  refine ⟨fun x => div_nonneg (by split_ifs <;> simp [hμ.nonneg]) hp.le, ?_⟩
  unfold eventLaw
  rw [← sum_div, div_eq_one_iff_eq hp.ne']
  unfold eventMass InfoTheory.expect
  apply sum_congr rfl
  intro x _
  by_cases hx : S x <;> simp [hx]

theorem expect_eventLaw (μ : Ω → ℝ) (S : Ω → Prop) [DecidablePred S] (f : Ω → ℝ) :
    expect (eventLaw μ S) f = eventMean μ S f := by
  unfold eventMean eventLaw InfoTheory.expect
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  by_cases hx : S x <;> simp [hx, mul_div_assoc]

theorem eventMean_nonneg_le {μ : Ω → ℝ} (hμ : IsPMF μ) (S : Ω → Prop) [DecidablePred S]
    (hp : 0 < eventMass μ S) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    eventMean μ S f ≤ expect μ f / eventMass μ S :=
  div_le_div_of_nonneg_right (expect_mono hμ.nonneg (fun x => by split_ifs <;> simp [hf])) hp.le

theorem eventMean_abs_le_sqrt {μ : Ω → ℝ} (hμ : IsPMF μ) (S : Ω → Prop) [DecidablePred S]
    (hp : 0 < eventMass μ S) (f : Ω → ℝ) :
    |eventMean μ S f| ≤ Real.sqrt (expect μ (fun x => (f x)^2) / eventMass μ S) := by
  have hcond := eventLaw_isPMF hμ S hp
  have hv := variance_nonneg hcond.nonneg f
  rw [variance_eq hcond, expect_eventLaw, expect_eventLaw] at hv
  have hu := eventMean_nonneg_le hμ S hp (fun x => (f x)^2) (fun x => sq_nonneg _)
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)

end DMMAC
