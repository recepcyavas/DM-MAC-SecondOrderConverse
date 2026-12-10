import DMMACProof.Model
import InfoTheoryLib.Network.MACRegion

/-! The pentagon for one product input law in Section II-B of v6.8. -/

namespace DMMAC

open InfoTheory
open scoped BigOperators

/-- An average attains a common upper bound only on maximizing components of positive mass. -/
theorem eq_of_weighted_average_eq {ι : Type*} [Fintype ι] {q x : ι → ℝ} {C : ℝ}
    (hq : IsPMF q) (hx : ∀ i, x i ≤ C) (hmean : ∑ i, q i * x i = C)
    {i : ι} (hi : 0 < q i) : x i = C := by
  have hsum : ∑ j, q j * (C - x j) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq.sum_eq_one, one_mul, hmean, sub_self]
  have hz : q i * (C - x i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hq.nonneg j) (sub_nonneg.mpr (hx j)))).mp hsum i (Finset.mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hi.ne')).symm

/-- Weighted rate in equation (7). -/
def weightedRate (α : ℝ) (R : ℝ × ℝ) : ℝ := R.1 + α * R.2

/-- The two active constraints give the weighted upper bound in equation (8). -/
theorem weightedRate_le_of_le {α a s : ℝ} {R : ℝ × ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (h₁ : R.1 ≤ a) (hsum : R.1 + R.2 ≤ s) :
    weightedRate α R ≤ (1 - α) * a + α * s := by
  calc
    weightedRate α R = (1 - α) * R.1 + α * (R.1 + R.2) := by unfold weightedRate; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hα₁))
      (mul_le_mul_of_nonneg_left hsum hα₀)

/-- With two strictly positive multipliers, equality forces both active constraints to bind. -/
theorem weightedRate_eq_iff_of_le {α a s : ℝ} {R : ℝ × ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (h₁ : R.1 ≤ a) (hsum : R.1 + R.2 ≤ s) :
    weightedRate α R = (1 - α) * a + α * s ↔ R = (a, s - a) := by
  have hrew : weightedRate α R = (1 - α) * R.1 + α * (R.1 + R.2) := by
    unfold weightedRate
    ring
  constructor
  · intro h
    rw [hrew] at h
    have hf : R.1 = a := by
      by_contra hne
      have hlt := add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left (lt_of_le_of_ne h₁ hne) (sub_pos.mpr hα₁))
        (mul_le_mul_of_nonneg_left hsum hα₀.le)
      exact hlt.ne h
    have hs : R.1 + R.2 = s := by
      rw [hf] at h
      have hc := (add_left_cancel h)
      have he := (mul_right_inj' hα₀.ne').mp hc
      simpa only [hf] using he
    exact Prod.ext hf (by dsimp; linarith)
  · rintro rfl
    unfold weightedRate
    dsimp
    ring

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- Nonnegative rates attainable with the product input law, including its boundary. -/
def productPentagon (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : Set (ℝ × ℝ) :=
  {R | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.1 ≤ macInfo₁ p₁ p₂ W.transition ∧
       R.2 ≤ macInfo₂ p₁ p₂ W.transition ∧ R.1 + R.2 ≤ macInfo₁₂ p₁ p₂ W.transition}

/-- The corner with the largest first rate on the sum-rate face. -/
noncomputable def productCorner (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    ℝ × ℝ :=
  (macInfo₁ p₁ p₂ W.transition, macInfo₁₂ p₁ p₂ W.transition - macInfo₁ p₁ p₂ W.transition)

/-- The expression maximized over product input laws in equation (9). -/
noncomputable def productObjective (W : Channel X₁ X₂ Y) (α : ℝ)
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : ℝ :=
  (1 - α) * macInfo₁ p₁ p₂ W.transition + α * macInfo₁₂ p₁ p₂ W.transition

theorem productCorner_snd_eq_mutualInfo (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂) :
    (productCorner W p₁ p₂).2 = mutualInfo (macJoint p₁ p₂ W.transition)
      (fun z => z.1.2) Prod.snd := by
  unfold productCorner
  dsimp only
  rw [macInfo₁₂_eq_add₁ hp₁ hp₂ W.stochastic, add_sub_cancel_right,
    mutualInfo_comm (macJoint_isPMF hp₁ hp₂ W.stochastic)]

theorem productCorner_mem (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂) : productCorner W p₁ p₂ ∈ productPentagon W p₁ p₂ := by
  refine ⟨macInfo₁_nonneg hp₁ hp₂ W.stochastic,
    sub_nonneg.mpr (macInfo₁_le_macInfo₁₂ hp₁ hp₂ W.stochastic), le_rfl, ?_, ?_⟩
  · change macInfo₁₂ p₁ p₂ W.transition - macInfo₁ p₁ p₂ W.transition ≤ _
    linarith [macInfo₁₂_le_add hp₁ hp₂ W.stochastic]
  · unfold productCorner
    dsimp
    linarith

/-- Figure 1: the vertical gap between the maximal second rate and the first-user corner. -/
theorem productCorner_verticalGap (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂) :
    macInfo₂ p₁ p₂ W.transition - (productCorner W p₁ p₂).2 =
      condMutualInfo (macJoint p₁ p₂ W.transition) (fun z => z.1.1) (fun z => z.1.2) Prod.snd := by
  let μ := macJoint p₁ p₂ W.transition
  let x₁ : (X₁ × X₂) × Y → X₁ := fun z => z.1.1
  let x₂ : (X₁ × X₂) × Y → X₂ := fun z => z.1.2
  let y : (X₁ × X₂) × Y → Y := Prod.snd
  have hμ : IsPMF μ := macJoint_isPMF hp₁ hp₂ W.stochastic
  have hswap : mutualInfo μ x₂ (pair y x₁) = mutualInfo μ x₂ (pair x₁ y) :=
    mutualInfo_congr_right hμ x₂ Prod.swap Prod.swap_injective fun _ => rfl
  have hindep : mutualInfo μ x₂ x₁ = 0 := mutualInfo_inputs_eq_zero hp₁ hp₂ W.stochastic
  rw [productCorner_snd_eq_mutualInfo W hp₁ hp₂]
  change condMutualInfo μ x₂ y x₁ - mutualInfo μ x₂ y = condMutualInfo μ x₁ x₂ y
  rw [condMutualInfo_comm hμ x₁ x₂ y]
  linarith [chain_rule_mutualInfo₂ hμ x₂ y x₁, chain_rule_mutualInfo₂ hμ x₂ x₁ y]

theorem weightedRate_productCorner (W : Channel X₁ X₂ Y) (α : ℝ)
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    weightedRate α (productCorner W p₁ p₂) = productObjective W α p₁ p₂ := by
  unfold weightedRate productCorner productObjective
  dsimp
  ring

theorem weightedRate_le_productObjective (W : Channel X₁ X₂ Y) {α : ℝ}
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} {R : ℝ × ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hR : R ∈ productPentagon W p₁ p₂) : weightedRate α R ≤ productObjective W α p₁ p₂ :=
  weightedRate_le_of_le hα₀ hα₁ hR.2.2.1 hR.2.2.2.2

/-- Within this pentagon the maximizing pair is unique for 0 < α < 1. -/
theorem weightedRate_eq_productObjective_iff (W : Channel X₁ X₂ Y) {α : ℝ}
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} {R : ℝ × ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hR : R ∈ productPentagon W p₁ p₂) :
    weightedRate α R = productObjective W α p₁ p₂ ↔ R = productCorner W p₁ p₂ :=
  weightedRate_eq_iff_of_le hα₀ hα₁ hR.2.2.1 hR.2.2.2.2

/-- At α = 1 every point on this pentagon's sum-rate face maximizes the objective. -/
theorem weightedRate_one_eq_productObjective_iff (W : Channel X₁ X₂ Y)
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) (R : ℝ × ℝ) :
    weightedRate 1 R = productObjective W 1 p₁ p₂ ↔ R.1 + R.2 = macInfo₁₂ p₁ p₂ W.transition := by
  simp [weightedRate, productObjective]

end DMMAC
