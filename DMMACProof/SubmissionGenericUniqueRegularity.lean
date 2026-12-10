import DMMACProof.SubmissionGenericUniqueInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Regularity of the two-row reconstruction -/
namespace DMMAC.Genericity
open InfoTheory Finset
open scoped BigOperators
open Classical
noncomputable section
variable {A B O T : Type*} [Fintype A] [Fintype B] [Fintype O] [Fintype T]

/-- Regularity conditions on the retained rows and four input laws. -/
structure RegularTwoRows (x : Coordinates A B O) (p p' : A → ℝ) (q q' : B → ℝ)
    (i l : A) (j k : B) : Prop where
  first_row : ∀ y, 0 < entry x (i,j) y
  second_row : ∀ y, 0 < entry x (l,j) y
  first_column : ∀ y, 0 < rowMixture x (columnWeight p j) y
  second_column : ∀ y, 0 < rowMixture x (columnWeight p' j) y
  minor : p i*p' l - p l*p' i ≠ 0
  second_mass_j : q j ≠ 0
  second_mass_j' : q' j ≠ 0
  second_mass_k : q k ≠ 0
  second_mass_k' : q' k ≠ 0

section Analytic
variable {t : T → ℝ} {X : (T → ℝ) → Coordinates A B O}
  {P P' : (T → ℝ) → A → ℝ} {Q Q' : (T → ℝ) → B → ℝ}

theorem analytic_entry {r : A × B} (h : ∀ ro, AnalyticAt ℝ (fun u => X u ro) t) (y : Option O) :
    AnalyticAt ℝ (fun u => entry (X u) r y) t := by
  cases y with
  | none => exact analyticAt_const.sub (univ.analyticAt_fun_sum fun o _ => h (r,o))
  | some o => exact h (r,o)

theorem analytic_rowMixture {w : (T → ℝ) → A × B → ℝ}
    (h : ∀ ro, AnalyticAt ℝ (fun u => X u ro) t) (hw : ∀ r, AnalyticAt ℝ (fun u => w u r) t)
    (y : Option O) : AnalyticAt ℝ (fun u => rowMixture (X u) (w u) y) t := by
  exact univ.analyticAt_fun_sum fun r _ => (hw r).mul (analytic_entry h y)

theorem analytic_columnWeight (h : ∀ a, AnalyticAt ℝ (fun u => P u a) t) (j : B) (r : A × B) :
    AnalyticAt ℝ (fun u => columnWeight (P u) j r) t := by
  by_cases e : r.2=j <;> simp only [columnWeight,e,↓reduceIte]
  · exact h _
  · exact analyticAt_const

private theorem analytic_odds {v : (T → ℝ) → Option O → ℝ}
    (hv : ∀ y, AnalyticAt ℝ (fun u => v u y) t) (hpos : ∀ y, 0 < v t y) (o : O) :
    AnalyticAt ℝ (fun u => logOdds (v u) o) t :=
  AnalyticAt.comp (f := fun u => v u (some o) / v u none) (x := t)
    (analyticAt_log (div_pos (hpos (some o)) (hpos none)))
    ((hv (some o)).div (hv none) (hpos none).ne')

theorem analytic_inverseOdds {L : (T → ℝ) → O → ℝ}
    (hL : ∀ o, AnalyticAt ℝ (fun u => L u o) t) (y : Option O) :
    AnalyticAt ℝ (fun u => inverseOdds (L u) y) t := by
  have e := analyticAt_const (𝕜 := ℝ) (x := t) (v := (1:ℝ))
  have den := e.add (univ.analyticAt_fun_sum (fun o _ => (hL o).rexp'))
  have hnn : 1 + ∑ o, Real.exp (L t o) ≠ 0 := by positivity
  cases y with
  | none => exact e.div den hnn
  | some o => exact (hL o).rexp'.div den hnn

private theorem analytic_solveTwo {a b c d e f : (T → ℝ) → ℝ}
    (ha : AnalyticAt ℝ a t) (hb : AnalyticAt ℝ b t) (hc : AnalyticAt ℝ c t)
    (hd : AnalyticAt ℝ d t) (he : AnalyticAt ℝ e t) (hf : AnalyticAt ℝ f t)
    (hn : a t*d t-b t*c t ≠ 0) :
    AnalyticAt ℝ (fun u => (solveTwo (a u) (b u) (c u) (d u) (e u) (f u)).1) t ∧
    AnalyticAt ℝ (fun u => (solveTwo (a u) (b u) (c u) (d u) (e u) (f u)).2) t :=
  ⟨((hd.mul he).sub (hb.mul hf)).div ((ha.mul hd).sub (hb.mul hc)) hn,
   ((ha.mul hf).sub (hc.mul he)).div ((ha.mul hd).sub (hb.mul hc)) hn⟩

private theorem analytic_recoverIntercepts
    (hX : ∀ ro, AnalyticAt ℝ (fun u => X u ro) t)
    (hP : ∀ a, AnalyticAt ℝ (fun u => P u a) t) (hP' : ∀ a, AnalyticAt ℝ (fun u => P' u a) t)
    (hQ : ∀ b, AnalyticAt ℝ (fun u => Q u b) t) (hQ' : ∀ b, AnalyticAt ℝ (fun u => Q' u b) t)
    {i l : A} {j k : B} (hr : RegularTwoRows (X t) (P t) (P' t) (Q t) (Q' t) i l j k) (o : O) :
    let s := fun u => recoverIntercepts (X u) (P u) (P' u) (Q u) (Q' u) i l j o
    AnalyticAt ℝ (fun u => (s u).1) t ∧ AnalyticAt ℝ (fun u => (s u).2) t := by
  intro s
  have hden : P t i*Q t j*(-(P' t l*Q' t j))-(-(P' t i*Q' t j))*(P t l*Q t j) ≠ 0 := by
    have hn := mul_ne_zero (mul_ne_zero hr.second_mass_j hr.second_mass_j') hr.minor
    intro e
    apply hn
    linear_combination -e
  exact analytic_solveTwo ((hP i).mul (hQ j)) ((hP' i).mul (hQ' j)).neg
    ((hP l).mul (hQ j)) ((hP' l).mul (hQ' j)).neg
    ((((hP i).mul (hQ j)).sub ((hP' i).mul (hQ' j))).mul
      (analytic_odds (fun y => analytic_entry (r := (i,j)) hX y) hr.first_row o))
    ((((hP l).mul (hQ j)).sub ((hP' l).mul (hQ' j))).mul
      (analytic_odds (fun y => analytic_entry (r := (l,j)) hX y) hr.second_row o)) hden

theorem analytic_recoverTotals (α : ℝ)
    (hX : ∀ ro, AnalyticAt ℝ (fun u => X u ro) t)
    (hP : ∀ a, AnalyticAt ℝ (fun u => P u a) t) (hP' : ∀ a, AnalyticAt ℝ (fun u => P' u a) t)
    (hQ : ∀ b, AnalyticAt ℝ (fun u => Q u b) t) (hQ' : ∀ b, AnalyticAt ℝ (fun u => Q' u b) t)
    {i l : A} {j k : B} (hr : RegularTwoRows (X t) (P t) (P' t) (Q t) (Q' t) i l j k)
    (y : Option O) :
    let totals := fun u => recoverTotals (X u) α (P u) (P' u) (Q u) (Q' u) i l j
    AnalyticAt ℝ (fun u => (totals u).1 y) t ∧ AnalyticAt ℝ (fun u => (totals u).2 y) t := by
  intro totals
  have h := analytic_recoverIntercepts hX hP hP' hQ hQ' hr
  constructor
  · apply analytic_inverseOdds _ y
    intro o
    exact ((h o).1.sub (analyticAt_const.mul (analytic_odds
      (analytic_rowMixture hX (analytic_columnWeight hP j)) hr.first_column o))).div_const
  · apply analytic_inverseOdds _ y
    intro o
    exact ((h o).2.sub (analyticAt_const.mul (analytic_odds
      (analytic_rowMixture hX (analytic_columnWeight hP' j)) hr.second_column o))).div_const

private theorem prodDist_fun (p : A → ℝ) (q : B → ℝ) :
    prodDist p q = fun r => p r.1*q r.2 := rfl

theorem analytic_reconstructTwoRows (α : ℝ)
    (hX : ∀ ro, AnalyticAt ℝ (fun u => X u ro) t)
    (hP : ∀ a, AnalyticAt ℝ (fun u => P u a) t) (hP' : ∀ a, AnalyticAt ℝ (fun u => P' u a) t)
    (hQ : ∀ b, AnalyticAt ℝ (fun u => Q u b) t) (hQ' : ∀ b, AnalyticAt ℝ (fun u => Q' u b) t)
    {i l : A} {j k : B} (hr : RegularTwoRows (X t) (P t) (P' t) (Q t) (Q' t) i l j k)
    (ro : (A × B) × O) :
    AnalyticAt ℝ (fun u => reconstructTwoRows (X u) α (P u) (P' u) (Q u) (Q' u) i l j k ro) t := by
  have hden : P t i*Q t k*(P' t l*Q' t k)-(P t l*Q t k)*(P' t i*Q' t k) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero hr.second_mass_k hr.second_mass_k') hr.minor using 1
    ring_nf
  have ht := analytic_recoverTotals α hX hP hP' hQ hQ' hr (some ro.2)
  have hs := analytic_solveTwo ((hP i).mul (hQ k)) ((hP l).mul (hQ k))
    ((hP' i).mul (hQ' k)) ((hP' l).mul (hQ' k))
    (ht.1.sub (analytic_rowMixture hX (fun r => (hP r.1).mul (hQ r.2)) (some ro.2)))
    (ht.2.sub (analytic_rowMixture hX (fun r => (hP' r.1).mul (hQ' r.2)) (some ro.2))) hden
  by_cases e : ro.1=(i,k)
  · simpa only [reconstructTwoRows,ite_eq_left e,Pi.mul_apply,Pi.sub_apply,prodDist_fun] using hs.1
  · by_cases f : ro.1=(l,k)
    · simpa only [reconstructTwoRows,ite_eq_right e,ite_eq_left f,Pi.mul_apply,Pi.sub_apply,prodDist_fun] using hs.2
    · simpa only [reconstructTwoRows,ite_eq_right e,ite_eq_right f] using hX ro

end Analytic
end
end DMMAC.Genericity

