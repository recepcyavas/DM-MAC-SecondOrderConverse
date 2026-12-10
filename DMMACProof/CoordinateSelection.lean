import DMMACProof.MemorylessMoments
import DMMACProof.QuadraticAlgebra

/-! The coordinate-selection identity in the block Hanson--Wright estimate. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

/-- Coordinate form of a quadratic statistic on a finite index set. -/
def coordinateForm {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, Q i j * (x i * x j)

theorem coordinateForm_eq_quadEval {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (x : ι → ℝ) :
    coordinateForm Q x = quadEval Q (WithLp.toLp 2 x) := by
  simp [coordinateForm,quadEval,quadPair,quadOuter,Fintype.sum_prod_type]

variable {D : Type*} [Fintype D] [Nonempty D] {n : ℕ}

/-- Each position chooses a coordinate independently and uniformly. -/
def selectorLaw (D : Type*) [Fintype D] (n : ℕ) : (Fin n → D) → ℝ :=
  prodPMF (fun _ => uniformPMF D)

theorem selectorLaw_isPMF : IsPMF (selectorLaw D n) :=
  prodPMF_isPMF (fun _ => uniformPMF_isPMF)

/-- The expectation of a two-coordinate table under independent uniform selectors. -/
theorem selectorPairMean (s t : Fin n) (hst : s ≠ t) (f : D → D → ℝ) :
    (∑ k, selectorLaw D n k * f (k s) (k t)) =
      (1 / (Fintype.card D : ℝ)^2) * ∑ a, ∑ b, f a b := by
  classical
  let w := selectorLaw D n
  let e (a x : D) : ℝ := if x = a then 1 else 0
  have hpair (a b : D) : (∑ k, w k * (e a (k s) * e b (k t))) = 1 / (Fintype.card D : ℝ)^2 := by
    have h := sum_prod_mul_apply_mul_apply (P := fun _ : Fin n => uniformPMF D)
      (fun _ => uniformPMF_isPMF) s t (e a) (e b)
    simpa [w, selectorLaw, prodPMF, e, hst, uniformPMF, mul_ite, pow_two] using h
  have expand (k : Fin n → D) : f (k s) (k t) = ∑ a, ∑ b, (e a (k s)*e b (k t))*f a b := by
    simp [e,ite_mul,mul_ite]
  change (∑ k, w k * _) = _
  simp_rw [expand, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  rw [sum_comm]
  apply sum_congr rfl; intro b _
  calc
    _ = ∑ k, (w k * (e a (k s) * e b (k t))) * f a b :=
      sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [←sum_mul,hpair]

/-- Equation (274). Distinct blocks survive independent coordinate selection
with probability 1/d². The entries within a diagonal block do not contribute. -/
theorem block_coordinate_selection (Q : Matrix (Fin n × D) (Fin n × D) ℝ)
    (hz : ∀ s a b, Q (s,a) (s,b) = 0) (x : Fin n × D → ℝ) :
    coordinateForm Q x = (Fintype.card D : ℝ)^2 * ∑ k, selectorLaw D n k *
      coordinateForm (Q.submatrix (fun t => (t,k t)) (fun t => (t,k t))) (fun t => x (t,k t)) := by
  classical
  let g (s t : Fin n) (a b : D) := Q (s,a) (t,b) * (x (s,a) * x (t,b))
  have hterm (s t : Fin n) :
      (∑ k, selectorLaw D n k * g s t (k s) (k t)) =
        (1 / (Fintype.card D : ℝ)^2) * ∑ a, ∑ b, g s t a b := by
    by_cases h : s = t
    · subst t; simp [g,hz]
    · exact selectorPairMean s t h (g s t)
  have hsum : (∑ k, selectorLaw D n k * (∑ s, ∑ t, g s t (k s) (k t))) =
      (1 / (Fintype.card D : ℝ)^2) * coordinateForm Q x := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    unfold coordinateForm
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    apply sum_congr rfl; intro s _
    rw [sum_comm]
    simp_rw [hterm]
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
  change coordinateForm Q x = (Fintype.card D : ℝ)^2 * ∑ k, selectorLaw D n k *
    (∑ s, ∑ t, g s t (k s) (k t))
  rw [hsum]
  have hd : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end
end DMMAC
