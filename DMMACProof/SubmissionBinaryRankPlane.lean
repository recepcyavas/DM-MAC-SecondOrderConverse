import DMMACProof.ConverseChannel
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Taylor

/-! # Binary inputs and three outputs: the binary column plane -/
namespace DMMAC.Genericity.BinaryPlane
open InfoTheory Finset
open scoped BigOperators
open Classical
noncomputable section

abbrev V := Fin 2 → ℝ
abbrev BIndex := Fin 2

/-- The normalized centered binary score takes values -1/s and s. The second
probability determines every interior Bernoulli law as s ranges over (0,∞). -/
def law (s : ℝ) : BIndex → ℝ := ![s^2/(1+s^2),1/(1+s^2)]
def score (s : ℝ) : BIndex → ℝ := ![-1/s,s]
def skew (s : ℝ) := s-1/s

theorem law_pos {s : ℝ} (hs : 0<s) (i : BIndex) : 0 < law s i := by
  fin_cases i <;> simp [law] <;> positivity

theorem law_pmf (s : ℝ) : IsPMF (law s) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [law] <;> positivity
  · simp only [law,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    field_simp [show 1+s^2 ≠ 0 by positivity]
    ring

theorem parametrize {p : BIndex → ℝ} (hp : IsPMF p) (h : ∀ i,0<p i) :
    ∃ s : ℝ, 0<s ∧ law s=p := by
  let s := Real.sqrt (p 0 / p 1)
  have hs : 0<s := Real.sqrt_pos.mpr (div_pos (h _) (h _))
  have hsq : s^2=p 0/p 1 := Real.sq_sqrt (div_nonneg (h _).le (h _).le)
  have e := hp.sum_eq_one
  rw [Fin.sum_univ_two] at e
  have hd : 1+p 0/p 1 = 1/p 1 := by field_simp [(h 1).ne']; linarith
  refine ⟨s,hs,?_⟩
  funext i
  fin_cases i <;> simp only [law,Matrix.cons_val_zero,Matrix.cons_val_one,hsq,hd] <;>
    field_simp [(h 1).ne'] <;> rfl

private theorem expectation_formula (s t : ℝ) (h : BIndex → BIndex → ℝ) :
    (∑ i, ∑ j, law s i * law t j * h i j) =
      ((s^2*t^2*h 0 0+s^2*h 0 1)+(t^2*h 1 0+h 1 1))/((1+s^2)*(1+t^2)) := by
  simp only [Fin.sum_univ_two,law,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hs : 1+s^2 ≠ 0 := by positivity
  have ht : 1+t^2 ≠ 0 := by positivity
  field_simp

def average (s t : ℝ) (h : BIndex → BIndex → ℝ) :=
  ∑ i, ∑ j, law s i*law t j*h i j

def linearInput (s t lam mu : ℝ) (v : V) (i j : BIndex) :=
  v 0*(lam*score s i+mu*score t j)+v 1*score s i*score t j

def linearColumn (t mu : ℝ) (v : V) (j : BIndex) := mu*v 0*score t j

def positiveTable (s t lam mu : ℝ) (v : V) :=
  ∀ i j, 0 < 1+linearInput s t lam mu v i j

def phi (s t lam mu α : ℝ) (v : V) : V :=
  fun r => average s t fun i j =>
    (if r=0 then score s i else score t j)*(1+linearInput s t lam mu v i j) *
    (Real.log (1+linearInput s t lam mu v i j) -
      (1-α)*Real.log (1+linearColumn t mu v j))

def basis (r : Fin 2) : V := fun i => if i=r then 1 else 0

def hessian (s t lam mu α : ℝ) (a b : V) : V := fun r =>
  average s t fun i j =>
    (if r=0 then score s i else score t j) *
      (linearInput s t lam mu a i j*linearInput s t lam mu b i j -
        (1-α)*(linearInput s t lam mu a i j*linearColumn t mu b j +
          linearInput s t lam mu b i j*linearColumn t mu a j -
          linearColumn t mu a j*linearColumn t mu b j))

theorem conditional_column (s t lam mu : ℝ) (hs : 0<s) (v : V) (j : BIndex) :
    (∑ i, law s i * (1+linearInput s t lam mu v i j)) = 1+linearColumn t mu v j := by
  simp only [Fin.sum_univ_two,law,linearInput,linearColumn,score,Matrix.cons_val_zero,Matrix.cons_val_one]
  have hd : 1+s^2 ≠ 0 := by positivity
  field_simp [hs.ne',hd]
  ring

theorem positive_column {s t lam mu : ℝ} (hs : 0<s) {v : V}
    (h : positiveTable s t lam mu v) (j : BIndex) : 0 < 1+linearColumn t mu v j := by
  rw [← conditional_column s t lam mu hs v j]
  exact sum_pos (fun i _ => mul_pos (law_pos hs i) (h i j)) univ_nonempty

set_option maxHeartbeats 2500000 in
theorem hessian_coordinates (s t lam mu α : ℝ) (hs : 0<s) (ht : 0<t) :
    hessian s t lam mu α (basis 0) (basis 0) = ![skew s*lam^2,α*skew t*mu^2] ∧
    hessian s t lam mu α (basis 0) (basis 1) = ![α*mu,lam] ∧
    hessian s t lam mu α (basis 1) (basis 1) = ![skew s,skew t] := by
  have hs' : 1+s^2 ≠ 0 := by positivity
  have ht' : 1+t^2 ≠ 0 := by positivity
  constructor
  · funext r
    fin_cases r <;> simp [hessian,average,law,score,basis,linearInput,linearColumn,skew]
      <;> field_simp [hs.ne',ht.ne',hs',ht'] <;> ring
  constructor
  · funext r
    fin_cases r <;> simp [hessian,average,law,score,basis,linearInput,linearColumn,skew]
      <;> field_simp [hs.ne',ht.ne',hs',ht'] <;> ring
  · funext r
    fin_cases r <;> simp [hessian,average,law,score,basis,linearInput,linearColumn,skew]
      <;> field_simp [hs.ne',ht.ne',hs',ht'] <;> ring

def wedge (u v : V) := u 0*v 1-u 1*v 0

/-- The two leading determinant coefficients at the skewness-one witness,
for 0<α<1. -/
theorem interior_minor_coefficients (α : ℝ) (h₀ : 0<α) (h₁ : α<1) :
    let U : V := ![1,α]
    let V' : V := ![α,1]
    let Z : V := ![1,1]
    wedge U (2 • V'-Z) ≠ 0 ∧ wedge (2 • V'-U) Z ≠ 0 := by
  dsimp only [wedge,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.sub_apply,Pi.smul_apply,
    nsmul_eq_mul]
  constructor
  · have h := mul_pos (show 0<2*α+1 by linarith) (sub_pos.mpr h₁)
    intro e
    norm_num [two_smul] at e
    nlinarith
  · intro e
    norm_num [two_smul] at e
    linarith

/-- At α=1 the direction (1,2) has both leading minors nonzero. -/
theorem endpoint_minor_coefficients :
    let U : V := ![1,4]
    let V' : V := ![2,1]
    let Z : V := ![1,1]
    wedge U (2 • V'-Z) = -11 ∧ wedge (2 • V'-U) Z = 5 := by
  norm_num [wedge,Pi.sub_apply,Pi.smul_apply]

theorem exists_unit_skew : ∃ s : ℝ, 0<s ∧ skew s=1 := by
  let s := (1+Real.sqrt 5)/2
  have hs : 0<s := by dsimp [s]; positivity
  have he : s^2-s=1 := by
    dsimp [s]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5)]
  refine ⟨s,hs,?_⟩
  unfold skew
  field_simp [hs.ne']
  linarith

end
end DMMAC.Genericity.BinaryPlane

