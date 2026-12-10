import DMMACProof.SubmissionGenericUniqueGradient

/-! # Explicit inverse formulas for the omitted channel rows -/
namespace DMMAC.Genericity
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O] [Nonempty A] [Nonempty B]

/-- Cramer's rule, keeping both outputs as ordinary real functions on the
parameter space. -/
def solveTwo (a b c d e f : ℝ) : ℝ × ℝ :=
  ((d*e-b*f)/(a*d-b*c), (a*f-c*e)/(a*d-b*c))

theorem solveTwo_eq {a b c d e f u v : ℝ} (h : a*d-b*c ≠ 0)
    (he : a*u+b*v=e) (hf : c*u+d*v=f) : solveTwo a b c d e f = (u,v) := by
  rw [← he, ← hf]
  apply Prod.ext <;> dsimp [solveTwo] <;> apply (div_eq_iff h).2 <;> ring

/-- Prescribed entries have been erased from a column of the channel chart. -/
def eraseTwoRows (x : Coordinates A B O) (i l : A) (k : B) : Coordinates A B O :=
  fun ro => if ro.1=(i,k) ∨ ro.1=(l,k) then 0 else x ro

theorem erase_other (x : Coordinates A B O) (i l : A) {j k : B} (hjk : j ≠ k)
    (a : A) : entry (eraseTwoRows x i l k) (a,j) = entry x (a,j) := by
  funext y
  cases y <;> simp [entry,eraseTwoRows,hjk]

/-- The two column intercepts determined from two retained channel rows. -/
def recoverIntercepts (x : Coordinates A B O) (p p' : A → ℝ) (q q' : B → ℝ)
    (i l : A) (j : B) (o : O) : ℝ × ℝ :=
  let a := p i*q j
  let b := p' i*q' j
  let c := p l*q j
  let d := p' l*q' j
  solveTwo a (-b) c (-d) ((a-b)*logOdds (entry x (i,j)) o) ((c-d)*logOdds (entry x (l,j)) o)

private theorem recoverIntercepts_eq (x : Coordinates A B O) (α : ℝ)
    (p p' : A → ℝ) (q q' : B → ℝ) (i l : A) (j : B)
    (hminor : p i*p' l-p l*p' i ≠ 0) (hj : q j ≠ 0) (hj' : q' j ≠ 0)
    (ht : ∀ r o, prodDist p q r*(logOdds (entry x r) o-columnIntercept x α p q r.2 o) =
      prodDist p' q' r*(logOdds (entry x r) o-columnIntercept x α p' q' r.2 o))
    (o : O) : recoverIntercepts x p p' q q' i l j o =
      (columnIntercept x α p q j o, columnIntercept x α p' q' j o) := by
  have hi := ht (i,j) o
  have hl := ht (l,j) o
  dsimp only [prodDist] at hi hl
  apply solveTwo_eq
  · have hn := mul_ne_zero (mul_ne_zero hj hj') hminor
    intro e
    apply hn
    linear_combination -e
  · linear_combination -hi
  · linear_combination -hl

theorem erase_column_mixture (x : Coordinates A B O) (p : A → ℝ)
    (i l : A) {j k : B} (hjk : j ≠ k) :
    rowMixture (eraseTwoRows x i l k) (columnWeight p j) = rowMixture x (columnWeight p j) := by
  funext y
  apply sum_congr rfl
  rintro ⟨u,b⟩ _
  by_cases h : b=j
  · subst b
    rw [erase_other x i l hjk u]
  · simp [columnWeight,h]

/-- The total output laws recovered from the retained rows. -/
def recoverTotals (x : Coordinates A B O) (α : ℝ) (p p' : A → ℝ) (q q' : B → ℝ)
    (i l : A) (j : B) : (Option O → ℝ) × (Option O → ℝ) :=
  let intercept := recoverIntercepts x p p' q q' i l j
  (inverseOdds (fun o => ((intercept o).1-(1-α)*logOdds (rowMixture x (columnWeight p j)) o)/α),
   inverseOdds (fun o => ((intercept o).2-(1-α)*logOdds (rowMixture x (columnWeight p' j)) o)/α))

private theorem rowMixture_isPMF (x : Coordinates A B O) (hx : valid x) {w : A × B → ℝ}
    (hw : IsPMF w) : IsPMF (rowMixture x w) := outDist_isPMF hw (channel x hx).stochastic

/-- The recovered total laws equal the true total laws at any tie satisfying
the pivot conditions. -/
theorem recoverTotals_eq (x : Coordinates A B O) (hx : ∀ r y, 0 < entry x r y) (α : Set.Ioc (0:ℝ) 1)
    {p p' : A → ℝ} {q q' : B → ℝ} (hp : IsPMF p) (hp' : IsPMF p') (hq : IsPMF q) (hq' : IsPMF q')
    {i l : A} {j k : B} (hjk : j ≠ k)
    (hminor : p i*p' l-p l*p' i ≠ 0) (hj : q j ≠ 0) (hj' : q' j ≠ 0)
    (ht : ∀ r o, prodDist p q r*(logOdds (entry x r) o-columnIntercept x α p q r.2 o) =
      prodDist p' q' r*(logOdds (entry x r) o-columnIntercept x α p' q' r.2 o)) :
    recoverTotals (eraseTwoRows x i l k) α p p' q q' i l j =
      (rowMixture x (prodDist p q), rowMixture x (prodDist p' q')) := by
  have ei (o : O) : recoverIntercepts (eraseTwoRows x i l k) p p' q q' i l j o =
      (columnIntercept x α p q j o,columnIntercept x α p' q' j o) := by
    rw [← recoverIntercepts_eq x α p p' q q' i l j hminor hj hj' ht o]
    simp only [recoverIntercepts,erase_other x i l hjk]
  have e (P : A → ℝ) (Q : B → ℝ) : (fun o => (columnIntercept x α P Q j o -
      (1-α.val)*logOdds (rowMixture x (columnWeight P j)) o)/α.val) =
      logOdds (rowMixture x (prodDist P Q)) := by
    funext o
    simp [columnIntercept, α.property.1.ne']
  simp only [recoverTotals,ei,erase_column_mixture x _ i l hjk,e]
  rw [inverseOdds_logOdds (rowMixture_isPMF x (fun r y => (hx r y).le) (hp.prodDist hq))
      (rowMixture_positive x hx (hp.prodDist hq)),
    inverseOdds_logOdds (rowMixture_isPMF x (fun r y => (hx r y).le) (hp'.prodDist hq'))
      (rowMixture_positive x hx (hp'.prodDist hq'))]

/-- The recovered channel in free coordinates. Stored entries outside the
omitted two rows are copied without alteration. -/
def reconstructTwoRows (x : Coordinates A B O) (α : ℝ) (p p' : A → ℝ) (q q' : B → ℝ)
    (i l : A) (j k : B) : Coordinates A B O := fun ro =>
  let totals := recoverTotals x α p p' q q' i l j
  let e := totals.1 (some ro.2) - rowMixture x (prodDist p q) (some ro.2)
  let f := totals.2 (some ro.2) - rowMixture x (prodDist p' q') (some ro.2)
  let v := solveTwo (p i*q k) (p l*q k) (p' i*q' k) (p' l*q' k) e f
  if ro.1=(i,k) then v.1 else if ro.1=(l,k) then v.2 else x ro

private theorem erase_mixture_difference (x : Coordinates A B O) (w : A × B → ℝ) (i l : A)
    (hil : i ≠ l) (k : B) (o : O) :
    rowMixture x w (some o) - rowMixture (eraseTwoRows x i l k) w (some o) =
      w (i,k)*x ((i,k),o)+w (l,k)*x ((l,k),o) := by
  simp only [rowMixture, entry, ← sum_sub_distrib]
  have he (r : A × B) : w r*x (r,o)-w r*eraseTwoRows x i l k (r,o) =
      (if r=(i,k) then w (i,k)*x ((i,k),o) else 0) +
      (if r=(l,k) then w (l,k)*x ((l,k),o) else 0) := by
    by_cases h : r=(i,k)
    · subst r
      simp [eraseTwoRows,hil]
    by_cases h' : r=(l,k)
    · subst r
      simp [eraseTwoRows,Ne.symm hil]
    · simp [eraseTwoRows,h,h']
  simp [he,sum_add_distrib]

theorem reconstructTwoRows_eq (x : Coordinates A B O) (hx : ∀ r y, 0 < entry x r y) (α : Set.Ioc (0:ℝ) 1)
    {p p' : A → ℝ} {q q' : B → ℝ} (hp : IsPMF p) (hp' : IsPMF p') (hq : IsPMF q) (hq' : IsPMF q')
    {i l : A} {j k : B} (hjk : j ≠ k)
    (hminor : p i*p' l-p l*p' i ≠ 0) (hj : q j ≠ 0) (hj' : q' j ≠ 0)
    (hk : q k ≠ 0) (hk' : q' k ≠ 0)
    (ht : ∀ r o, prodDist p q r*(logOdds (entry x r) o-columnIntercept x α p q r.2 o) =
      prodDist p' q' r*(logOdds (entry x r) o-columnIntercept x α p' q' r.2 o)) :
    reconstructTwoRows (eraseTwoRows x i l k) α p p' q q' i l j k = x := by
  have hil : i ≠ l := by rintro rfl; simp at hminor
  have htot := recoverTotals_eq x hx α hp hp' hq hq' hjk hminor hj hj' ht
  have det : p i*q k*(p' l*q' k)-p l*q k*(p' i*q' k) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero hk hk') hminor using 1 <;> ring_nf
  funext ro
  obtain ⟨r,o⟩ := ro
  simp only [reconstructTwoRows,htot,erase_mixture_difference x _ i l hil k o]
  simp only [prodDist]
  rw [solveTwo_eq det (u := x ((i,k),o)) (v := x ((l,k),o)) rfl rfl]
  by_cases h : r = (i,k) <;> by_cases h' : r = (l,k) <;> simp_all [eraseTwoRows]

end
end DMMAC.Genericity

