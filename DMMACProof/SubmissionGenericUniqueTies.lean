import DMMACProof.ConverseChannel
import DMMACProof.WeightedCapacity
import InfoTheoryLib.Network.MACBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Product-law ties in the weighted capacity objective -/
namespace DMMAC.Genericity
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {A B Y O : Type*} [Fintype A] [Fintype B] [Fintype Y] [Fintype O]
  [Nonempty A] [Nonempty B] [Nonempty Y]

/-- Keeping the first marginal fixed, the objective is the sum of a linear
function of the second marginal and the entropy of the output times α. -/
theorem productObjective_entropy (W : Channel A B Y) (α : ℝ) {p : A → ℝ} {q : B → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) :
    productObjective W α p q = α*entropy (outputLaw W p q) +
      ∑ b, q b * ((1-α)*entropy (outputGivenSecond W p b) -
        ∑ a, p a * entropy (W.transition (a,b))) := by
  have e : macInfo₁₂ p q W.transition = mutualInfoOf (prodDist p q) W.transition := rfl
  rw [productObjective, macInfo₁_eq_sum hp hq W.stochastic, e,
    mutualInfoOf_eq (hp.prodDist hq) W.stochastic]
  simp_rw [mutualInfoOf_eq hp (fun a => W.stochastic (a,_))]
  change (1-α) * (∑ b, q b * (entropy (outputGivenSecond W p b) - _)) +
    α * (entropy (outputLaw W p q) - ∑ r : A × B, prodDist p q r * entropy (W.transition r)) = _
  rw [Fintype.sum_prod_type, sum_comm (f := fun a b => prodDist p q (a,b) * entropy (W.transition (a,b)))]
  have er (b : B) : ∑ a, prodDist p q (a,b) * entropy (W.transition (a,b)) =
      q b * ∑ a, p a * entropy (W.transition (a,b)) := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by unfold prodDist; ring
  simp_rw [er]
  let H := fun b => entropy (outputGivenSecond W p b)
  let C := fun b => ∑ a, p a * entropy (W.transition (a,b))
  change (1-α)*(∑ b, q b*(H b-C b)) + α*(entropy _-∑ b, q b*C b) =
    α*entropy _ + ∑ b, q b*((1-α)*H b-C b)
  have lin : (∑ b, q b*((1-α)*H b)) = (1-α)*(∑ b, q b*H b) := by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring
  simp only [mul_sub, sum_sub_distrib, lin]
  ring

omit [Nonempty Y] in
theorem strict_entropy_midpoint {p q : Y → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hne : p ≠ q) :
    (1/2:ℝ)*entropy p + (1/2:ℝ)*entropy q < entropy (fun y => (1/2:ℝ)*p y+(1/2:ℝ)*q y) := by
  obtain ⟨y,hy⟩ : ∃ y, p y ≠ q y := by
    by_contra! h
    exact hne (funext h)
  simp only [entropy_eq_sum_negMulLog, mul_sum, ← sum_add_distrib]
  apply sum_lt_sum
  · intro z _
    exact Real.strictConcaveOn_negMulLog.concaveOn.2 (hp.nonneg z) (hq.nonneg z)
      (by norm_num) (by norm_num) (by norm_num)
  · refine ⟨y, mem_univ _, ?_⟩
    exact Real.strictConcaveOn_negMulLog.2 (hp.nonneg y) (hq.nonneg y) hy
      (by norm_num) (by norm_num) (by norm_num)

/-- If the first marginal agrees at two optimizers, so does the output law.
This implication holds without an alphabet threshold and allows boundary
optimizers. -/
theorem sameFirst_optimal_output (W : Channel A B Y) (α : Set.Ioc (0:ℝ) 1)
    {p : A → ℝ} {q q' : B → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hq' : IsPMF q')
    (hopt : productObjective W α p q = weightedCapacity W α)
    (hopt' : productObjective W α p q' = weightedCapacity W α) :
    outputLaw W p q = outputLaw W p q' := by
  by_contra h
  let r := fun b => (1/2:ℝ)*q b+(1/2:ℝ)*q' b
  have hr : IsPMF r := hq.mix hq' (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (by norm_num)
  have he : outputLaw W p r = fun y => (1/2:ℝ)*outputLaw W p q y+(1/2:ℝ)*outputLaw W p q' y := by
    funext y
    simp only [outputLaw_eq_sum, r, mul_sum, ← sum_add_distrib]
    repeat' (apply sum_congr rfl; intro _ _)
    ring
  let f := fun b => (1-α.val)*entropy (outputGivenSecond W p b) -
    ∑ a, p a * entropy (W.transition (a,b))
  have eqr : ∑ b, r b*f b = (1/2:ℝ)*(∑ b, q b*f b)+(1/2:ℝ)*(∑ b, q' b*f b) := by
    simp only [r,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun b _ => by ring
  have ht := strict_entropy_midpoint (outputLaw_isPMF W hp hq) (outputLaw_isPMF W hp hq') h
  have hub := productObjective_le_weightedCapacity W α hp hr
  rw [productObjective_entropy W _ hp hq] at hopt
  rw [productObjective_entropy W _ hp hq'] at hopt'
  rw [productObjective_entropy W _ hp hr, he] at hub
  change α.val*entropy _ + ∑ b, r b*f b ≤ _ at hub
  rw [eqr] at hub
  linarith only [hub, hopt, hopt', mul_lt_mul_of_pos_left ht α.property.1]

/-- The log-odds coordinates distinguish positive probability rows. -/
def logOdds (v : Option O → ℝ) (o : O) := Real.log (v (some o) / v none)

def inverseOdds (l : O → ℝ) : Option O → ℝ :=
  fun y => (match y with | none => 1 | some o => Real.exp (l o)) /
    (1 + ∑ o, Real.exp (l o))

theorem inverseOdds_logOdds {v : Option O → ℝ} (hv : IsPMF v) (hpos : ∀ y, 0 < v y) :
    inverseOdds (logOdds v) = v := by
  have h (o : O) : Real.exp (logOdds v o) = v (some o)/v none :=
    Real.exp_log (div_pos (hpos _) (hpos _))
  have hc := hv.sum_eq_one
  rw [Fintype.sum_option] at hc
  have hsum : 1 + ∑ o, Real.exp (logOdds v o) = 1/v none := by
    simp only [h, ← sum_div]
    field_simp [(hpos none).ne']
    linarith
  funext y
  cases y with
  | none => simp only [inverseOdds, hsum]; field_simp [(hpos none).ne']
  | some o =>
    change Real.exp _ / (1+∑ o, Real.exp (logOdds v o)) = v (some o)
    rw [hsum, h]
    field_simp [(hpos none).ne']

private theorem recover_two_scalars {a b c d x y x' y' : ℝ} (hdet : a*d-b*c ≠ 0)
    (he : a*x+b*y = a*x'+b*y') (he' : c*x+d*y = c*x'+d*y') : x=x' ∧ y=y' := by
  constructor
  · apply mul_left_cancel₀ hdet
    linear_combination d*he - b*he'
  · apply mul_left_cancel₀ hdet
    linear_combination a*he' - c*he

/-- Calibration of the two column intercepts at a tie. Both pairs of
candidate intercepts satisfy the same two row-gradient equations. -/
theorem tie_intercepts_unique {p₁ p₂ p₁' p₂' q q' : ℝ}
    (hminor : p₁*p₂'-p₂*p₁' ≠ 0) (hq : q ≠ 0) (hq' : q' ≠ 0)
    {u v a b a' b' : ℝ}
    (h₁ : p₁*q*(u-a) = p₁'*q'*(u-b)) (h₂ : p₂*q*(v-a) = p₂'*q'*(v-b))
    (h₁' : p₁*q*(u-a') = p₁'*q'*(u-b')) (h₂' : p₂*q*(v-a') = p₂'*q'*(v-b')) :
    a = a' ∧ b = b' := by
  apply recover_two_scalars (a := p₁*q) (b := -(p₁'*q')) (c := p₂*q) (d := -(p₂'*q'))
  · have h := mul_ne_zero (mul_ne_zero hq hq') hminor
    intro he
    apply h
    linear_combination -he
  · linarith only [h₁,h₁']
  · linarith only [h₂,h₂']

/-- Recovery of the omitted rows from the two total output laws, coordinate
by coordinate. The determinant is nonzero even on the input simplex boundary
whenever the selected minor and both active second-user masses are nonzero. -/
theorem omitted_rows_unique {p₁ p₂ p₁' p₂' q q' : ℝ}
    (hminor : p₁*p₂'-p₂*p₁' ≠ 0) (hq : q ≠ 0) (hq' : q' ≠ 0)
    {u v u' v' : ℝ} (he : p₁*q*u+p₂*q*v = p₁*q*u'+p₂*q*v')
    (he' : p₁'*q'*u+p₂'*q'*v = p₁'*q'*u'+p₂'*q'*v') : u=u' ∧ v=v' := by
  apply recover_two_scalars _ he he'
  convert mul_ne_zero (mul_ne_zero hq hq') hminor using 1
  ring_nf

end
end DMMAC.Genericity

