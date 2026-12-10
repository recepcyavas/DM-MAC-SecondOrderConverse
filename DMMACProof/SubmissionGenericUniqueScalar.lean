import DMMACProof.SubmissionGenericUniqueRegularity
import DMMACProof.SubmissionGenericUniqueLogit
import DMMACProof.SubmissionConverseOptimality

/-! # An additional equation at an interior tie -/
namespace DMMAC.Genericity
open InfoTheory Filter Topology
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O] [Nonempty A] [Nonempty B]

/-- The contribution of a fixed second-user symbol to the weighted
conditional mean, evaluated with a proposed total output law. -/
def columnValue (x : Coordinates A B O) (α : ℝ) (p : A → ℝ) (j : B) (Q : Option O → ℝ) :=
  let r := rowMixture x (columnWeight p j)
  entropy r - (∑ a, p a*entropy (entry x (a,j))) + α*relEntropyReal r Q

private theorem average_output_test (x : Coordinates A B O) (p : A → ℝ) (j : B) (f : Option O → ℝ) :
    (∑ a, ∑ y, p a*entry x (a,j) y*f y) = ∑ y, rowMixture x (columnWeight p j) y*f y := by
  rw [sum_comm]
  simp only [combined_column, sum_mul]

theorem columnValue_at_maximizer (x : Coordinates A B O) (hx : ∀ r y, 0 < entry x r y)
    (α : Set.Ioc (0:ℝ) 1) {p : A → ℝ} {q : B → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (ha : productObjective (channel x (fun r y => (hx r y).le)) α p q =
      weightedCapacity (channel x (fun r y => (hx r y).le)) α) (j : B) (hj : 0 < q j) :
    columnValue x α p j (rowMixture x (prodDist p q)) =
      weightedCapacity (channel x (fun r y => (hx r y).le)) α := by
  let W := channel x (fun r y => (hx r y).le)
  let R := rowMixture x (columnWeight p j)
  let Q := rowMixture x (prodDist p q)
  have hr : ∀ y, 0 < R y := rowMixture_positive x hx (column_pmf hp j)
  have hQ : ∀ y, 0 < Q y := rowMixture_positive x hx (hp.prodDist hq)
  have hc := (Submission.optimalityConditionalMeansOfAttains W α hp hq ha).2 j hj
  rw [← hc]
  have dens (a : A) (y : Option O) : Submission.weightedInformationDensity W α p q ((a,j),y) =
      Real.log (entry x (a,j) y) - (1-α.val)*Real.log (R y) - α.val*Real.log (Q y) := by
    have ec : outputGivenSecond W p j y = R y := (combined_column x p j y).symm
    have et : outputLaw W p q y = Q y := rfl
    simp only [Submission.weightedInformationDensity,infoDensity,Matrix.cons_val_zero,
      Matrix.cons_val_one,ec,et]
    change (1-α.val)*Real.log (entry x (a,j) y / R y)+
      α.val*Real.log (entry x (a,j) y / Q y) = _
    rw [Real.log_div (hx _ _).ne' (hr _).ne',Real.log_div (hx _ _).ne' (hQ _).ne']
    ring
  let c : ℝ := ∑ a, ∑ y, p a*entry x (a,j) y*Real.log (entry x (a,j) y)
  have es : (∑ a, p a*entropy (entry x (a,j))) = -c := by
    simp only [entropy,c,mul_neg,mul_sum,sum_neg_distrib,mul_assoc]
  have expanded : meanGivenSecond W p (Submission.weightedInformationDensity W α p q) j =
      c-(1-α.val)*(∑ y, R y*Real.log (R y))-α.val*(∑ y, R y*Real.log (Q y)) := by
    rw [← average_output_test x p j (fun y => Real.log (R y)),
      ← average_output_test x p j (fun y => Real.log (Q y))]
    simp only [meanGivenSecond,expect,dens,c,sum_mul,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro y _
    change _ * entry x (a,j) y * p a = _
    ring
  rw [expanded]
  change entropy R - (∑ a, p a*entropy (entry x (a,j))) + α.val*relEntropyReal R Q = _
  rw [es]
  have er (y) := Real.log_div (hr y).ne' (hQ y).ne'
  simp only [entropy,relEntropyReal,er,mul_sub,sum_sub_distrib]
  ring

/-- The scalar equation tested on the analytic parameter space in the
critical dimension. The omitted channel rows do not occur in its two
conditional columns. -/
def tieResidual (x : Coordinates A B O) (α : ℝ) (p p' : A → ℝ) (q q' : B → ℝ)
    (i l : A) (j : B) := let totals := recoverTotals x α p p' q q' i l j
  columnValue x α p j totals.1-columnValue x α p' j totals.2

theorem tieResidual_zero (x : Coordinates A B O) (hx : ∀ r y, 0 < entry x r y)
    (α : Set.Ioc (0:ℝ) 1) {p p' : A → ℝ} {q q' : B → ℝ}
    (hp : IsPMF p) (hp' : IsPMF p') (hq : IsPMF q) (hq' : IsPMF q')
    (ha : productObjective (channel x (fun r y => (hx r y).le)) α p q =
      weightedCapacity (channel x (fun r y => (hx r y).le)) α)
    (ha' : productObjective (channel x (fun r y => (hx r y).le)) α p' q' =
      weightedCapacity (channel x (fun r y => (hx r y).le)) α)
    {i l : A} {j k : B} (hjk : j ≠ k)
    (hminor : p i*p' l-p l*p' i ≠ 0) (hj : 0 < q j) (hj' : 0 < q' j)
    (ht : ∀ r o, prodDist p q r*(logOdds (entry x r) o-columnIntercept x α p q r.2 o) =
      prodDist p' q' r*(logOdds (entry x r) o-columnIntercept x α p' q' r.2 o)) :
    tieResidual (eraseTwoRows x i l k) α p p' q q' i l j = 0 := by
  have h := recoverTotals_eq x hx α hp hp' hq hq' hjk hminor hj.ne' hj'.ne' ht
  have col (P : A → ℝ) (Q : Option O → ℝ) : columnValue (eraseTwoRows x i l k) α P j Q =
      columnValue x α P j Q := by
    simp only [columnValue,erase_column_mixture x P i l hjk, erase_other x i l hjk]
  simp only [tieResidual,h,col,columnValue_at_maximizer x hx α hp hq ha j hj,
    columnValue_at_maximizer x hx α hp' hq' ha' j hj',sub_self]

private theorem analytic_entropy_of_positive {I Y : Type*} [Fintype I] [Fintype Y]
    {v : (I → ℝ) → Y → ℝ} {z : I → ℝ}
    (h : ∀ y, AnalyticAt ℝ (fun u => v u y) z) (hv : ∀ y, 0 < v z y) :
    AnalyticAt ℝ (fun u => entropy (v u)) z := by
  exact (univ.analyticAt_fun_sum (fun y _ => (h y).mul (AnalyticAt.comp
    (f := fun u => v u y) (analyticAt_log (hv y)) (h y)))).neg

private theorem analytic_relEntropy_of_positive {I Y : Type*} [Fintype I] [Fintype Y]
    {v w : (I → ℝ) → Y → ℝ} {z : I → ℝ}
    (h : ∀ y, AnalyticAt ℝ (fun u => v u y) z) (hv : ∀ y, 0 < v z y)
    (h' : ∀ y, AnalyticAt ℝ (fun u => w u y) z) (hw : ∀ y, 0 < w z y) :
    AnalyticAt ℝ (fun u => relEntropyReal (v u) (w u)) z := by
  exact univ.analyticAt_fun_sum fun y _ => (h y).mul (AnalyticAt.comp
    (f := fun u => v u y / w u y) (analyticAt_log (div_pos (hv y) (hw y)))
    ((h y).div (h' y) (hw y).ne'))

variable {I : Type*} [Fintype I] {z : I → ℝ} {X : (I → ℝ) → Coordinates A B O}
    {P P' : (I → ℝ) → A → ℝ} {Q Q' : (I → ℝ) → B → ℝ}

private theorem analytic_columnValue (α : ℝ) (j : B)
    (hX : ∀ ro, AnalyticAt ℝ (fun u => X u ro) z) (hP : ∀ a, AnalyticAt ℝ (fun u => P u a) z)
    {out : (I → ℝ) → Option O → ℝ} (hQ : ∀ y, AnalyticAt ℝ (fun u => out u y) z)
    (hcols : ∀ a y, 0 < entry (X z) (a,j) y)
    (hmean : ∀ y, 0 < rowMixture (X z) (columnWeight (P z) j) y) (hpos : ∀ y, 0 < out z y) :
    AnalyticAt ℝ (fun u => columnValue (X u) α (P u) j (out u)) z := by
  have hm := analytic_rowMixture hX (analytic_columnWeight hP j)
  exact ((analytic_entropy_of_positive hm hmean).sub (univ.analyticAt_fun_sum (fun a _ =>
    (hP a).mul (analytic_entropy_of_positive (fun y => analytic_entry (r := (a,j)) hX y) (hcols a))))).add
      (analyticAt_const.mul (analytic_relEntropy_of_positive hm hmean hQ hpos))

/-- Analyticity on the full parameter domain, including points where the
recovered omitted rows would fail to be channel rows. -/
theorem analytic_tieResidual (α : ℝ)
    (hX : ∀ ro, AnalyticAt ℝ (fun u => X u ro) z)
    (hP : ∀ a, AnalyticAt ℝ (fun u => P u a) z) (hP' : ∀ a, AnalyticAt ℝ (fun u => P' u a) z)
    (hQ : ∀ b, AnalyticAt ℝ (fun u => Q u b) z) (hQ' : ∀ b, AnalyticAt ℝ (fun u => Q' u b) z)
    {i l : A} {j k : B} (hr : RegularTwoRows (X z) (P z) (P' z) (Q z) (Q' z) i l j k)
    (hc : ∀ a y, 0 < entry (X z) (a,j) y) :
    AnalyticAt ℝ (fun u => tieResidual (X u) α (P u) (P' u) (Q u) (Q' u) i l j) z := by
  have he := analytic_recoverTotals α hX hP hP' hQ hQ' hr
  exact (analytic_columnValue α j hX hP (fun y => (he y).1) hc hr.first_column
    (fun y => inverseOdds_pos _ y)).sub
    (analytic_columnValue α j hX hP' (fun y => (he y).2) hc hr.second_column
      (fun y => inverseOdds_pos _ y))

end
end DMMAC.Genericity

