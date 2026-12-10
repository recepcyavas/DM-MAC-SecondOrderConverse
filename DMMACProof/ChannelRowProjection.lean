import DMMACProof.PairCellObservation
import DMMACProof.LinearCellBounds
import DMMACProof.FiniteCovarianceBounds

/-! Passing the Part A covariance bound through a memoryless channel with one input fixed. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section
variable {M X Y : Type*} [Fintype M] [Fintype X] [Fintype Y] {n : ℕ}

/-- A sequence of probability rows centered at the same reference used for the output indicators. -/
def centeredChannelRows (R q : Fin n → Y → ℝ) : EuclideanSpace ℝ (Fin n × Y) :=
  WithLp.toLp 2 fun i => R i.1 i.2 - q i.1 i.2

theorem centeredChannelRows_norm_sq_le {R q : Fin n → Y → ℝ} (hR : ∀ t, IsPMF (R t))
    (hq : ∀ t, IsPMF (q t)) : ‖centeredChannelRows R q‖^2 ≤ 2*(n:ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  calc _ ≤ ∑ _t : Fin n, (2:ℝ) := sum_le_sum fun t _ => pmfShiftSq_le_two (hR t) (hq t)
       _ = _ := by simp [mul_comm]

private theorem inner_centeredChannelRows (v : EuclideanSpace ℝ (Fin n × Y)) (R q : Fin n → Y → ℝ) :
    ⟪v,centeredChannelRows R q⟫_ℝ =
      (∑ t, ∑ y, R t y * v (t,y)) - (∑ t, ∑ y, q t y * v (t,y)) := by
  simp [centeredChannelRows, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type,
    sub_mul, sum_sub_distrib]

omit [Fintype M] in
private theorem inner_indicator (u : EuclideanSpace ℝ (Fin n × X))
    (word : M → Fin n → X) (p : Fin n → X → ℝ) (m : M) :
    ⟪u,centeredIndicatorStack word p m⟫_ℝ =
      (∑ t, u (t,word m t)) - (∑ t, ∑ x, p t x * u (t,x)) := by
  change ⟪u, centeredChannelRows (fun t x => if word m t = x then 1 else 0) p⟫_ℝ = _
  rw [inner_centeredChannelRows]
  simp [ite_mul]

def rowTest (R : Fin n → X → Y → ℝ) (v : EuclideanSpace ℝ (Fin n × Y)) :
    EuclideanSpace ℝ (Fin n × X) :=
  WithLp.toLp 2 fun a => ∑ y, R a.1 a.2 y * v (a.1,y)

theorem rowTest_norm_le (R : Fin n → X → Y → ℝ) (hR : ∀ t x, IsPMF (R t x))
    (v : EuclideanSpace ℝ (Fin n × Y)) :
    ‖rowTest R v‖^2 ≤ (Fintype.card X:ℝ) * ‖v‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum]
  apply sum_le_sum
  intro t _
  calc
    _ ≤ ∑ _x : X, ∑ y, (v (t,y))^2 := by
      apply sum_le_sum
      intro x _
      let g := fun y => v (t,y)
      have h := variance_nonneg (hR t x).nonneg g
      rw [variance_eq (hR t x)] at h
      have hu : rowTest R v (t,x) = expect (R t x) g := by
        unfold rowTest expect
        exact sum_congr rfl fun y _ => mul_comm _ _
      rw [hu]
      exact (sub_nonneg.mp h).trans (sum_le_sum fun y _ =>
        mul_le_of_le_one_right (sq_nonneg _) ((hR t x).le_one _))
    _ = _ := by simp

/-- With one input word fixed, the variance of an output-row projection costs only the
alphabet size of the varying input. The covariance hypothesis is exactly the Part A cell bound. -/
theorem rowProjection_variance_le (J : Finset M) (hJ : J.Nonempty) (word : M → Fin n → X)
    (p : Fin n → X → ℝ) (q : Fin n → Y → ℝ) (R : Fin n → X → Y → ℝ)
    (hR : ∀ t x, IsPMF (R t x)) {β : ℝ} (hβ : 0 ≤ β)
    (hcov : CellCovBound β J (centeredIndicatorStack word p)) (v : EuclideanSpace ℝ (Fin n × Y)) :
    variance (cellUniform J) (fun m => ⟪v,centeredChannelRows (fun t => R t (word m t)) q⟫_ℝ) ≤
      2*β*((Fintype.card X:ℝ) * ‖v‖^2) := by
  let u := rowTest R v
  let Z := centeredIndicatorStack word p
  let d := (∑ t, ∑ x, p t x * u (t,x)) - (∑ t, ∑ y, q t y * v (t,y))
  have hval (m : M) : ⟪v,centeredChannelRows (fun t => R t (word m t)) q⟫_ℝ = ⟪u,Z m⟫_ℝ + d := by
    rw [inner_centeredChannelRows, inner_indicator]
    dsimp [d,u,rowTest]
    ring
  have hmean : meanVec (cellUniform J) Z = cellMean J Z := by
    ext i
    change expect (cellUniform J) _ = _
    rw [expect_cellUniform, cellMean_apply]
  have hvar : variance (cellUniform J) (fun m => ⟪v,centeredChannelRows (fun t => R t (word m t)) q⟫_ℝ) =
      cellAvg J (fun m => (centeredProj J Z u m)^2) := by
    simp_rw [hval]
    rw [variance, expect_add, expect_const (cellUniform_isPMF J hJ), expect_innerVec, hmean,
      expect_cellUniform]
    apply QCalc.avg_congr
    intro m _
    unfold centeredProj
    rw [inner_sub_right]
    ring
  rw [hvar]
  exact (hcov u).trans (mul_le_mul_of_nonneg_left (rowTest_norm_le R hR v) (by positivity))

end
end DMMAC
