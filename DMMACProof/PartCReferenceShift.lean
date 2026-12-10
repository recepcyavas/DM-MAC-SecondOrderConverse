import DMMACProof.PartCReference
import DMMACProof.OutputLawShift

/-! The change of the information density when its reference is adapted to a cell. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

def marginalL1Shift {I : Type*} [Fintype I] (p q : I → ℝ) : ℝ :=
  ∑ i, |p i - q i|

private theorem marginalL1Shift_nonneg {I : Type*} [Fintype I] (p q : I → ℝ) :
    0 ≤ marginalL1Shift p q := sum_nonneg fun _ _ => abs_nonneg _

private theorem abs_weighted_perturbation {I : Type*} [Fintype I]
    (p q f : I → ℝ) {K : ℝ} (hf : ∀ i, |f i| ≤ K) :
    |∑ i, (p i - q i) * f i| ≤ K*marginalL1Shift p q := by
  apply (abs_sum_le_sum_abs ..).trans
  unfold marginalL1Shift
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul, mul_comm K]
  exact mul_le_mul_of_nonneg_left (hf i) (abs_nonneg _)

private theorem abs_log_diff_le {m a b : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ m⁻¹ * |a-b| := by
  have aux {a b : ℝ} (ha : m ≤ a) (hb : m ≤ b) (h : b ≤ a) :
      |Real.log a - Real.log b| ≤ m⁻¹*|a-b| := by
    have ha' := hm.trans_le ha
    have hb' := hm.trans_le hb
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb' h)),
      abs_of_nonneg (sub_nonneg.mpr h), ← Real.log_div ha'.ne' hb'.ne']
    calc
      _ ≤ a/b-1 := Real.log_le_sub_one_of_pos (div_pos ha' hb')
      _ = (a-b)*b⁻¹ := by rw [sub_mul, mul_inv_cancel₀ hb'.ne',div_eq_mul_inv]
      _ ≤ (a-b)*m⁻¹ :=
        mul_le_mul_of_nonneg_left ((inv_le_inv₀ hb' hm).2 hb) (sub_nonneg.mpr h)
      _ = _ := mul_comm _ _
  by_cases h : b ≤ a
  · exact aux ha hb h
  · rw [abs_sub_comm (Real.log a), abs_sub_comm a b]
    exact aux hb ha (le_of_not_ge h)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

private theorem outputGivenSecond_l1 (W : Channel X₁ X₂ Y) (p p' : X₁ → ℝ) (b : X₂) (y : Y) :
    |outputGivenSecond W p' b y-outputGivenSecond W p b y| ≤ marginalL1Shift p' p := by
  unfold outputGivenSecond outDist
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul]
  have h := abs_weighted_perturbation p' p (fun a => W.transition (a,b) y) (K := (1:ℝ))
    (fun a => by rw [abs_of_nonneg ((W.stochastic (a,b)).nonneg y)]; exact (W.stochastic (a,b)).le_one y)
  exact h.trans_eq (one_mul _)

private theorem outputLaw_l1 (W : Channel X₁ X₂ Y) {p p' : X₁ → ℝ} {q q' : X₂ → ℝ}
    (hp : IsPMF p) (hq' : IsPMF q') (y : Y) :
    |outputLaw W p' q' y-outputLaw W p q y| ≤ marginalL1Shift p' p + marginalL1Shift q' q := by
  let U := ∑ a, (p' a-p a)*outputGivenFirst W q' a y
  let V := ∑ b, (q' b-q b)*outputGivenSecond W p b y
  have he : outputLaw W p' q' y-outputLaw W p q y = U+V := by
    dsimp only [U,V]
    simp_rw [sub_mul]
    rw [sum_sub_distrib,sum_sub_distrib,first_rows_average,first_rows_average,
      second_rows_average,second_rows_average]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have h := abs_weighted_perturbation p' p (fun a => outputGivenFirst W q' a y) (K := (1:ℝ))
      (fun a => by
        have h := outputGivenFirst_isChannel W hq' a
        simpa [abs_of_nonneg (h.nonneg y)] using h.le_one y)
    exact h.trans_eq (one_mul _)
  · have h := abs_weighted_perturbation q' q (fun b => outputGivenSecond W p b y) (K := (1:ℝ))
      (fun b => by
        have h := outputGivenSecond_isChannel W hp b
        simpa [abs_of_nonneg (h.nonneg y)] using h.le_one y)
    exact h.trans_eq (one_mul _)

/-- The channel minimum controls both denominator logarithms. -/
theorem infoDensity_l1_shift (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y)
    {p p' : X₁ → ℝ} {q q' : X₂ → ℝ}
    (hp : IsPMF p) (hp' : IsPMF p') (hq : IsPMF q) (hq' : IsPMF q')
    (z : MACObservation X₁ X₂ Y) (k : Fin 2) :
    |infoDensity W p' q' z k - infoDensity W p q z k| ≤
      (channelMin W)⁻¹*(marginalL1Shift p' p + marginalL1Shift q' q) := by
  have hm := channelMin_pos W hW
  have aux {a b : ℝ} (ha : channelMin W ≤ a) (hb : channelMin W ≤ b)
      (hd : |a-b| ≤ marginalL1Shift p' p + marginalL1Shift q' q) :
      |Real.log (W.transition z.1 z.2 / a) - Real.log (W.transition z.1 z.2 / b)| ≤
      (channelMin W)⁻¹*(marginalL1Shift p' p + marginalL1Shift q' q) := by
    have ha' := hm.trans_le ha
    have hb' := hm.trans_le hb
    rw [Real.log_div (hW _ _).ne' ha'.ne', Real.log_div (hW _ _).ne' hb'.ne']
    rw [show Real.log (W.transition z.1 z.2) - Real.log a -
      (Real.log (W.transition z.1 z.2) - Real.log b) = -(Real.log a-Real.log b) by ring, abs_neg]
    exact (abs_log_diff_le hm ha hb).trans (mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hm.le))
  fin_cases k
  · refine aux (min_le_outputGivenSecond W hp' _ _) (min_le_outputGivenSecond W hp _ _) ?_
    exact (outputGivenSecond_l1 W p p' _ _).trans (le_add_of_nonneg_right (marginalL1Shift_nonneg _ _))
  · exact aux (min_le_outputLaw W hp' hq' _) (min_le_outputLaw W hp hq _) (outputLaw_l1 W hp hq' _)

def cellShiftSize (c : Code X₁ X₂ Y n M₁ M₂) (J : Finset A) (K : Finset B) (t : Fin n) : ℝ :=
  marginalL1Shift (cellInput₁ c J t) (rectInput₁ c A t) +
    marginalL1Shift (cellInput₂ c K t) (rectInput₂ c B t)

theorem cellShiftSize_nonneg (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (t : Fin n) : 0 ≤ cellShiftSize c J K t :=
  add_nonneg (marginalL1Shift_nonneg _ _) (marginalL1Shift_nonneg _ _)

private theorem cellMean_entry {M I : Type*} [Fintype I] (J : Finset M) (hJ : J.Nonempty)
    (w : M → Fin n → I) (p : Fin n → I → ℝ) (t : Fin n) (i : I) :
    (cellMean J (centeredIndicatorStack w p)).ofLp (t,i) = cellSymbolPMF J w t i-p t i := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin n × I) => v (t,i))
    (centered_residual_eq J hJ w p hJ.choose)
  change ((if w hJ.choose t = i then (1:ℝ) else 0)-p t i) -
      (cellMean J (centeredIndicatorStack w p)).ofLp (t,i) =
    (if w hJ.choose t = i then 1 else 0)-cellSymbolPMF J w t i at h
  linarith only [h]

/-- The sum of squared absolute coordinate shifts is controlled by the cell mean energies. -/
theorem cellShiftSize_energy (c : Code X₁ X₂ Y n M₁ M₂)
    {J : Finset A} {K : Finset B} (hJ : J.Nonempty) (hK : K.Nonempty) :
    (∑ t, (cellShiftSize c J K t)^2) ≤
      ((Fintype.card X₁:ℝ)+Fintype.card X₂)*
        (‖cellMean J (centeredIndicatorStack (fun i : A => c.enc₁ i.val) (rectInput₁ c A))‖^2 +
         ‖cellMean K (centeredIndicatorStack (fun i : B => c.enc₂ i.val) (rectInput₂ c B))‖^2) := by
  let U := cellMean J (centeredIndicatorStack (fun i : A => c.enc₁ i.val) (rectInput₁ c A))
  let V := cellMean K (centeredIndicatorStack (fun i : B => c.enc₂ i.val) (rectInput₂ c B))
  change _ ≤ ((Fintype.card X₁:ℝ)+Fintype.card X₂)*(‖U‖^2+‖V‖^2)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro t _
  let f : X₁ ⊕ X₂ → ℝ := Sum.elim (fun a => |U (t,a)|) (fun b => |V (t,b)|)
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (X₁ ⊕ X₂)) (fun _ => (1:ℝ)) f
  have hU (a : X₁) : U (t,a) = cellInput₁ c J t a - rectInput₁ c A t a := cellMean_entry J hJ _ _ _ _
  have hV (b : X₂) : V (t,b) = cellInput₂ c K t b - rectInput₂ c B t b := cellMean_entry K hK _ _ _ _
  simpa [f,Fintype.sum_sum_type,Fintype.card_sum,cellShiftSize,marginalL1Shift,hU,hV] using h

/-- The residual table includes the changes in both one-user coefficients. -/
def cellReferenceResidual (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (t : Fin n) (a : X₁) (b : X₂) (y : Y) (k : Fin 2) : ℝ :=
  (infoDensity W (cellInput₁ c J t) (cellInput₂ c K t) ((a,b),y) k -
    infoDensity W (rectInput₁ c A t) (rectInput₂ c B t) ((a,b),y) k) +
  (∑ b', (cellInput₂ c K t b' - rectInput₂ c B t b') * rectDensityMean W c A B t a b' k) +
  (∑ a', (cellInput₁ c J t a' - rectInput₁ c A t a') * rectDensityMean W c A B t a' b k)

theorem rectDensityMean_abs_le (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y)
    (c : Code X₁ X₂ Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (t : Fin n) (a : X₁) (b : X₂) (k : Fin 2) :
    |rectDensityMean W c A B t a b k| ≤ densityLogBound W := by
  have p := W.stochastic (a,b)
  have h (y : Y) := infoDensity_abs_le W hW (rectInput₁_isPMF c A hA t)
    (rectInput₂_isPMF c B hB t) ((a,b),y) k
  unfold rectDensityMean expect
  refine (abs_sum_le_sum_abs ..).trans ?_
  simp_rw [abs_mul,abs_of_nonneg (p.nonneg _)]
  rw [← mul_one (densityLogBound W), ← p.sum_eq_one, mul_sum]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h y) (p.nonneg y)

theorem cellReferenceResidual_abs_le (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y)
    (c : Code X₁ X₂ Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    {J : Finset A} {K : Finset B} (hJ : J.Nonempty) (hK : K.Nonempty)
    (t : Fin n) (a : X₁) (b : X₂) (y : Y) (k : Fin 2) :
    |cellReferenceResidual W c J K t a b y k| ≤
      ((channelMin W)⁻¹ + densityLogBound W)*cellShiftSize c J K t := by
  have h := infoDensity_l1_shift W hW (rectInput₁_isPMF c A hA t) (cellInput₁_isPMF c hJ t)
    (rectInput₂_isPMF c B hB t) (cellInput₂_isPMF c hK t) ((a,b),y) k
  have h₁ := abs_weighted_perturbation (cellInput₂ c K t) (rectInput₂ c B t)
    (fun b' => rectDensityMean W c A B t a b' k) (fun b' => rectDensityMean_abs_le W hW c hA hB t a b' k)
  have h₂ := abs_weighted_perturbation (cellInput₁ c J t) (rectInput₁ c A t)
    (fun a' => rectDensityMean W c A B t a' b k) (fun a' => rectDensityMean_abs_le W hW c hA hB t a' b k)
  unfold cellReferenceResidual
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add h h₁)) h₂).trans_eq
    (by unfold cellShiftSize; ring)

end
end DMMAC
