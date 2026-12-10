import DMMACProof.FiniteCovarianceBounds
import DMMACProof.BlockMatrices

/-! The squared covariance in one column is controlled by its diagonal entry. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section

theorem expect_cauchy_sq {M : Type*} [Fintype M] (p : M → ℝ) (hp : ∀ m, 0 ≤ p m)
    (f g : M → ℝ) :
    (expect p (fun m => f m * g m))^2 ≤
      expect p (fun m => (f m)^2) * expect p (fun m => (g m)^2) := by
  let f' := fun m => Real.sqrt (p m)*f m
  let g' := fun m => Real.sqrt (p m)*g m
  have h := sum_mul_sq_le_sq_mul_sq univ f' g'
  have h₁ : ∑ m, f' m*g' m = expect p (fun m => f m*g m) := by
    unfold expect
    apply sum_congr rfl
    intro m _
    calc f' m*g' m = (Real.sqrt (p m))^2*(f m*g m) := by dsimp [f',g']; ring
         _ = (f m*g m)*p m := by rw [Real.sq_sqrt (hp m),mul_comm]
  have h₂ : ∑ m, (f' m)^2 = expect p (fun m => (f m)^2) := by
    unfold expect
    apply sum_congr rfl
    intro m _
    dsimp [f']
    rw [mul_pow,Real.sq_sqrt (hp m),mul_comm]
  have h₃ : ∑ m, (g' m)^2 = expect p (fun m => (g m)^2) := by
    unfold expect
    apply sum_congr rfl
    intro m _
    dsimp [g']
    rw [mul_pow,Real.sq_sqrt (hp m),mul_comm]
  rwa [h₁,h₂,h₃] at h

theorem covariance_column_energy {M I : Type*} [Fintype M] [Fintype I] {p : M → ℝ} (hp : IsPMF p)
    (V : M → EuclideanSpace ℝ I) {b : ℝ} (hb : 0 ≤ b)
    (hcap : ∀ v, variance p (fun m => ⟪v,V m⟫_ℝ) ≤ b*‖v‖^2) (i : I) :
    let K := finiteCovariance p (fun m k => V m k)
    (∑ j, (K j i)^2) ≤ b*K i i := by
  intro K
  let v : EuclideanSpace ℝ I := WithLp.toLp 2 fun j => K j i
  let Z := fun m => V m - meanVec p V
  have hZ (m : M) (j : I) : Z m j = V m j - expect p (fun x => V x j) := rfl
  have hc (j : I) : expect p (fun m => Z m j * Z m i) = K j i := by
    simp only [hZ]
    unfold K
    simp only [finiteCovariance,Matrix.of_apply,sub_mul,mul_sub,expect_sub,expect_add,
      expect_const_mul,expect_const hp,mul_comm (V _ _) (expect p _)]
    ring
  have hnorm : ‖v‖^2 = ∑ j, (K j i)^2 := EuclideanSpace.real_norm_sq_eq v
  have hcross : expect p (fun m => ⟪v,Z m⟫_ℝ * Z m i) = ‖v‖^2 := by
    rw [hnorm]
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,sum_mul,expect_sum]
    apply sum_congr rfl
    intro j _
    have he : (fun m => Z m j * v j * Z m i) = fun m => v j * (Z m j * Z m i) := by
      funext m; ring
    rw [he,expect_const_mul,hc]
    change K j i*K j i = _
    ring
  have hvar : expect p (fun m => ⟪v,Z m⟫_ℝ^2) = variance p (fun m => ⟪v,V m⟫_ℝ) := by
    unfold variance
    simp_rw [expect_innerVec,← inner_sub_right]
    rfl
  have hs : (‖v‖^2)^2 ≤ b*‖v‖^2*K i i := by
    have h := expect_cauchy_sq p hp.nonneg (fun m => ⟪v,Z m⟫_ℝ) (fun m => Z m i)
    rw [hcross,hvar,show (fun m => (Z m i)^2) = (fun m => Z m i * Z m i) by
      funext m; rw [pow_two], hc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hcap v)
      (by rw [← hc]; exact expect_nonneg hp.nonneg (fun m => mul_self_nonneg _)))
  rw [← hnorm]
  by_cases v0 : ‖v‖ = 0
  · have hi : 0 ≤ K i i := by
      rw [← hc]
      exact expect_nonneg hp.nonneg (fun m => mul_self_nonneg _)
    simp [v0,mul_nonneg hb hi]
  · have hv : 0 < ‖v‖^2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm v0))
    apply le_of_mul_le_mul_left _ hv
    nlinarith only [hs]

end
end DMMAC
