import InfoTheoryLib.Probability.Conditional

/-! The mean squared change of the coordinate laws under a finite label. -/
namespace DMMAC
open InfoTheory
open scoped BigOperators
noncomputable section

def labelEnergy {Ω Γ Y : Type*} [Fintype Ω] [Fintype Γ] [Fintype Y] {n : ℕ}
    (μ : Ω → ℝ) (L : Ω → Γ) (output : Ω → Fin n → Y) (Q : Fin n → Y → ℝ) : ℝ :=
  ∑ t, ∑ l, InfoTheory.dist μ L l *
    (∑ y, (condDist μ (fun z => output z t) L l y - Q t y)^2)

end
end DMMAC
