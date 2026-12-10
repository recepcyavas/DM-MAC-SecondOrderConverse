import DMMACProof.TimeSharing
import DMMACProof.MixtureCorner

/-! Equations (4)–(6) in terms of the random variables under their joint law. -/

namespace DMMAC

open InfoTheory
open scoped BigOperators

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The three conditional information quantities are averages over the
time-sharing variable, with the two inputs independent conditional on U. -/
theorem timeSharing_information_eq {U : Type*} [Fintype U] (W : Channel X₁ X₂ Y)
    {q : U → ℝ} {a : U → X₁ → ℝ} {b : U → X₂ → ℝ}
    (hq : IsPMF q) (ha : ∀ u, IsPMF (a u)) (hb : ∀ u, IsPMF (b u)) :
    let μ := jointOf q (fun u => macJoint (a u) (b u) W.transition)
    let x₁ := fun z : U × ((X₁ × X₂) × Y) => z.2.1.1
    let x₂ := fun z : U × ((X₁ × X₂) × Y) => z.2.1.2
    let y := fun z : U × ((X₁ × X₂) × Y) => z.2.2
    condMutualInfo μ x₁ y (pair x₂ Prod.fst) = (∑ u, q u * macInfo₁ (a u) (b u) W.transition) ∧
    condMutualInfo μ x₂ y (pair x₁ Prod.fst) = (∑ u, q u * macInfo₂ (a u) (b u) W.transition) ∧
    condMutualInfo μ (pair x₁ x₂) y Prod.fst = ∑ u, q u * macInfo₁₂ (a u) (b u) W.transition := by
  let k := fun u => macJoint (a u) (b u) W.transition
  have hk : IsChannel k := fun u => macJoint_isPMF (ha u) (hb u) W.stochastic
  exact ⟨condMutualInfo_mixture_given hq hk (fun z : (X₁ × X₂) × Y => z.1.1)
      Prod.snd (fun z => z.1.2),
    condMutualInfo_mixture_given hq hk (fun z : (X₁ × X₂) × Y => z.1.2)
      Prod.snd (fun z => z.1.1),
    condMutualInfo_mixture hq hk (Prod.fst : (X₁ × X₂) × Y → _) Prod.snd⟩

/-- A nonnegative rate pair is in the operational capacity region exactly when
the three conditional-information bounds (4)–(6) hold under some law
P_U P_{X₁|U} P_{X₂|U} W, with at most two values of U. -/
theorem mem_capacityRegion_iff_conditional (W : Channel X₁ X₂ Y) (R : ℝ × ℝ) :
    R ∈ capacityRegion W ↔ (0 ≤ R.1 ∧ 0 ≤ R.2) ∧
      ∃ (q : Fin 2 → ℝ) (a : Fin 2 → X₁ → ℝ) (b : Fin 2 → X₂ → ℝ),
        IsPMF q ∧ (∀ u, IsPMF (a u)) ∧ (∀ u, IsPMF (b u)) ∧
          let μ := jointOf q (fun u => macJoint (a u) (b u) W.transition)
          let x₁ := fun z : Fin 2 × ((X₁ × X₂) × Y) => z.2.1.1
          let x₂ := fun z : Fin 2 × ((X₁ × X₂) × Y) => z.2.1.2
          let y := fun z : Fin 2 × ((X₁ × X₂) × Y) => z.2.2
          R.1 ≤ condMutualInfo μ x₁ y (pair x₂ Prod.fst) ∧
          R.2 ≤ condMutualInfo μ x₂ y (pair x₁ Prod.fst) ∧
          R.1 + R.2 ≤ condMutualInfo μ (pair x₁ x₂) y Prod.fst := by
  rw [mem_capacityRegion_iff_two]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨q, a, b, hq, ha, hb, h₁, h₂, hsum⟩
    obtain ⟨e₁, e₂, esum⟩ := timeSharing_information_eq W hq ha hb
    exact ⟨q, a, b, hq, ha, hb, h₁.trans_eq e₁.symm, h₂.trans_eq e₂.symm, hsum.trans_eq esum.symm⟩
  · rintro ⟨q, a, b, hq, ha, hb, h₁, h₂, hsum⟩
    obtain ⟨e₁, e₂, esum⟩ := timeSharing_information_eq W hq ha hb
    exact ⟨q, a, b, hq, ha, hb, h₁.trans_eq e₁, h₂.trans_eq e₂, hsum.trans_eq esum⟩

end DMMAC
