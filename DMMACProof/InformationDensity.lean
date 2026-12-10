import DMMACProof.Model
import InfoTheoryLib.Networking.AsyncError

/-! Output laws and information densities for the product input law in v6.8, Section II-C. -/

namespace DMMAC

open InfoTheory Finset
open scoped BigOperators

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- Equation (11). The induced output law, before specializing to the maximizing marginals. -/
noncomputable def outputLaw (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : Y → ℝ :=
  outDist (prodDist p₁ p₂) W.transition

/-- Equation (12). This formula specifies a row even at an unused symbol of user 1. -/
noncomputable def outputGivenFirst (W : Channel X₁ X₂ Y) (p₂ : X₂ → ℝ) (x₁ : X₁) : Y → ℝ :=
  outDist p₂ (fun x₂ => W.transition (x₁, x₂))

/-- Equation (13). Average over the independent first input at a fixed second input. -/
noncomputable def outputGivenSecond (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (x₂ : X₂) : Y → ℝ :=
  outDist p₁ (fun x₁ => W.transition (x₁, x₂))

theorem outputLaw_eq_sum (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) (y : Y) :
    outputLaw W p₁ p₂ y = ∑ x₁, ∑ x₂, p₁ x₁ * p₂ x₂ * W.transition (x₁,x₂) y := by
  simp only [outputLaw, outDist, Fintype.sum_prod_type, prodDist]

theorem outputLaw_isPMF (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) : IsPMF (outputLaw W p₁ p₂) :=
  outDist_isPMF (h₁.prodDist h₂) W.stochastic

theorem outputGivenFirst_isChannel (W : Channel X₁ X₂ Y) {p₂ : X₂ → ℝ} (h₂ : IsPMF p₂) :
    IsChannel (outputGivenFirst W p₂) :=
  fun x₁ => outDist_isPMF h₂ (fun x₂ => W.stochastic (x₁,x₂))

theorem outputGivenSecond_isChannel (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} (h₁ : IsPMF p₁) :
    IsChannel (outputGivenSecond W p₁) :=
  fun x₂ => outDist_isPMF h₁ (fun x₁ => W.stochastic (x₁,x₂))

theorem outputLaw_eq_marginal (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    outputLaw W p₁ p₂ = dist (macJoint p₁ p₂ W.transition) Prod.snd :=
  (dist_jointOf_snd (prodDist p₁ p₂) W.transition).symm

/-- The joint marginal of the first input and output factors through (12). -/
theorem outputGivenFirst_joint (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (x₁ : X₁) (y : Y) :
    ∑ x₂, macJoint p₁ p₂ W.transition ((x₁,x₂),y) = p₁ x₁ * outputGivenFirst W p₂ x₁ y := by
  simp only [outputGivenFirst, outDist, macJoint, jointOf, prodDist, mul_sum, mul_assoc]

/-- The joint marginal of the second input and output factors through (13). -/
theorem outputGivenSecond_joint (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (x₂ : X₂) (y : Y) :
    ∑ x₁, macJoint p₁ p₂ W.transition ((x₁,x₂),y) = p₂ x₂ * outputGivenSecond W p₁ x₂ y := by
  simp only [outputGivenSecond, outDist, macJoint, jointOf, prodDist, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

/-- Coordinates 0 and 1 are respectively (14) and (15). Lean's real division and logarithm
supply values on null outcomes. On the support both likelihood ratios are strictly positive. -/
noncomputable def infoDensity (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (z : (X₁ × X₂) × Y) : Fin 2 → ℝ :=
  ![Real.log (W.transition z.1 z.2 / outputGivenSecond W p₁ z.1.2 z.2),
    Real.log (W.transition z.1 z.2 / outputLaw W p₁ p₂ z.2)]

omit [Nonempty Y] in
private theorem output_pos_of_term_pos {X : Type*} [Fintype X] {p : X → ℝ} {V : X → Y → ℝ}
    (hp : IsPMF p) (hV : IsChannel V) {x : X} {y : Y} (h : 0 < p x * V x y) :
    0 < outDist p V y := h.trans_le (single_le_sum (f := fun x => p x * V x y)
    (fun z _ => mul_nonneg (hp.nonneg z) ((hV z).nonneg y)) (mem_univ x))

/-- All probabilities in the two logarithms are positive on the actual joint support. -/
theorem infoDensity_support (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) (z : (X₁ × X₂) × Y)
    (hz : 0 < macJoint p₁ p₂ W.transition z) :
    0 < W.transition z.1 z.2 ∧ 0 < outputGivenSecond W p₁ z.1.2 z.2 ∧
    0 < outputLaw W p₁ p₂ z.2 := by
  change 0 < (p₁ z.1.1 * p₂ z.1.2) * W.transition z.1 z.2 at hz
  have hw := pos_of_mul_pos_right hz (mul_nonneg (h₁.nonneg _) (h₂.nonneg _))
  have hprod := pos_of_mul_pos_left hz hw.le
  have hx₁ := pos_of_mul_pos_left hprod (h₂.nonneg _)
  exact ⟨hw, output_pos_of_term_pos h₁ (fun x₁ => W.stochastic (x₁,z.1.2)) (mul_pos hx₁ hw),
    output_pos_of_term_pos (h₁.prodDist h₂) W.stochastic hz⟩

theorem mean_infoDensity_zero (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    ∑ z, macJoint p₁ p₂ W.transition z * infoDensity W p₁ p₂ z 0 =
      macInfo₁ p₁ p₂ W.transition := by
  rw [macInfo₁_eq_sum_log h₁ h₂ W.stochastic]
  simp only [Fintype.sum_prod_type, macJoint, jointOf, prodDist, infoDensity,
    Matrix.cons_val_zero, outputGivenSecond, outDist, macRatio₁, infoRatio, mul_assoc]

theorem mean_infoDensity_one (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    ∑ z, macJoint p₁ p₂ W.transition z * infoDensity W p₁ p₂ z 1 =
      macInfo₁₂ p₁ p₂ W.transition := by
  rw [macInfo₁₂_eq_sum_log h₁ h₂ W.stochastic]
  simp only [Fintype.sum_prod_type, macJoint, jointOf, prodDist, infoDensity,
    Matrix.cons_val_one, Matrix.cons_val_zero, outputLaw, outDist, macRatio₁₂, infoRatio, mul_assoc]

end DMMAC
