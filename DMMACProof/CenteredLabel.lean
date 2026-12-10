import DMMACProof.LabelEnergy

/-! Coordinates of the conditional mean of the stacked centered symbol indicators. -/
namespace DMMAC
open InfoTheory Finset
open scoped BigOperators
noncomputable section
open Classical

variable {Ω Γ Y : Type*} [Fintype Ω] [Fintype Γ] [Fintype Y] {n : ℕ}

/-- Stack the centered indicators with coordinates indexed by (position,symbol). -/
def centeredIndicatorStack (X : Ω → Fin n → Y) (Q : Fin n → Y → ℝ) (z : Ω) :
    EuclideanSpace ℝ (Fin n × Y) :=
  WithLp.toLp 2 (fun i => (if X z i.1 = i.2 then 1 else 0) - Q i.1 i.2)

/-- The finite conditional expectation, coordinatewise on the fiber L=l.
Its value at an empty-probability fiber is irrelevant to its expected squared norm. -/
def conditionalCenteredStack (μ : Ω → ℝ) (L : Ω → Γ) (X : Ω → Fin n → Y)
    (Q : Fin n → Y → ℝ) (l : Γ) : EuclideanSpace ℝ (Fin n × Y) :=
  WithLp.toLp 2 (fun i =>
    (∑ z, if L z = l then μ z * centeredIndicatorStack X Q z i else 0) / InfoTheory.dist μ L l)

omit [Fintype Γ] [Fintype Y] in
/-- Equation (73), on a label value of positive probability. -/
theorem conditionalCenteredStack_apply (μ : Ω → ℝ) (L : Ω → Γ) (X : Ω → Fin n → Y)
    (Q : Fin n → Y → ℝ) (l : Γ) (hl : 0 < InfoTheory.dist μ L l) (t : Fin n) (y : Y) :
    conditionalCenteredStack μ L X Q l (t,y) = condDist μ (fun z => X z t) L l y - Q t y := by
  have hnum :
      (∑ z, if L z = l then μ z * centeredIndicatorStack X Q z (t,y) else 0) =
        InfoTheory.dist μ (pair L (fun z => X z t)) (l,y) - InfoTheory.dist μ L l * Q t y := by
    simp only [InfoTheory.dist,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    by_cases h₁ : L z = l <;> by_cases h₂ : X z t = y <;>
      simp [centeredIndicatorStack,pair,h₁,h₂]
    ring
  change (∑ z, if L z = l then μ z * centeredIndicatorStack X Q z (t,y) else 0) /
    InfoTheory.dist μ L l = _
  rw [hnum,sub_div,mul_div_cancel_left₀ _ hl.ne']
  rfl

/-- Expected squared Euclidean norm of the stacked conditional means, including
all label values. Each zero-mass label contributes zero. -/
theorem expect_sq_conditionalCenteredStack {μ : Ω → ℝ} (hμ : IsPMF μ) (L : Ω → Γ)
    (X : Ω → Fin n → Y) (Q : Fin n → Y → ℝ) :
    expect μ (fun z => ‖conditionalCenteredStack μ L X Q (L z)‖^2) = labelEnergy μ L X Q := by
  calc
    _ = ∑ l, InfoTheory.dist μ L l * ‖conditionalCenteredStack μ L X Q l‖^2 := by
      simpa only [InfoTheory.expect,mul_comm] using
        (sum_dist_mul μ L (fun l => ‖conditionalCenteredStack μ L X Q l‖^2)).symm
    _ = ∑ l, InfoTheory.dist μ L l * (∑ t, ∑ y, (condDist μ (fun z => X z t) L l y - Q t y)^2) := by
      apply sum_congr rfl
      intro l _
      rcases ((hμ.dist L).nonneg l).eq_or_lt with hz | hl
      · simp [← hz]
      · rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
        simp only [conditionalCenteredStack_apply μ L X Q l hl]
    _ = labelEnergy μ L X Q := by
      unfold labelEnergy
      simp_rw [mul_sum]
      exact sum_comm

/-- The source's centering by the actual unconditioned symbol pmfs in (72)–(74). -/
theorem expected_squared_input_label_shift {μ : Ω → ℝ} (hμ : IsPMF μ) (L : Ω → Γ)
    (X : Ω → Fin n → Y) :
    let Q := fun t => InfoTheory.dist μ (fun z => X z t)
    expect μ (fun z => ‖conditionalCenteredStack μ L X Q (L z)‖^2) = labelEnergy μ L X Q :=
  expect_sq_conditionalCenteredStack hμ L X _

end
end DMMAC
