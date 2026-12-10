import DMMACProof.SubgaussianTensorMoments

/-! Moment estimates for an independent random cumulant tensor. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section

private theorem sum_power_as_tuple {D : Type*} [Fintype D] (f : D → ℝ) (k : ℕ) :
    (∑ d, f d)^k = ∑ i : Fin k → D, ∏ j, f (i j) := by
  calc
    _ = ∏ _j : Fin k, ∑ d, f d := by simp
    _ = _ := Fintype.prod_sum (fun (_ : Fin k) d => f d)

private theorem independent_dot_moment {M N D : Type*} [Fintype M] [Fintype N] [Fintype D]
    (p : M → ℝ) (q : N → ℝ) (A : M → D → ℝ) (B : N → D → ℝ) (k : ℕ) :
    expect (prodDist p q) (fun z => (∑ d, A z.1 d*B z.2 d)^k) =
      ∑ i : Fin k → D, tensorMoment p A k i * tensorMoment q B k i := by
  simp_rw [sum_power_as_tuple]
  rw [expect_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [prod_mul_distrib]
  rw [expect_prod_fst]
  simp_rw [expect_const_mul]
  unfold tensorMoment expect
  rw [sum_mul]
  apply sum_congr rfl
  intro m _
  ring

/-- The Appendix C contraction estimate before substituting in the blocklength
scales. No regularity of the tensor law beyond independence is required. -/
theorem random_tensor_contraction_moment {M N D : Type*} [Fintype M] [Fintype N] [Fintype D]
    {p : M → ℝ} {q : N → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (r k : ℕ) (C : M → (Fin r → D) → ℝ) (Z : N → D → ℝ) {L b B : ℝ}
    (hL : 0 < L) (hb : 0 < b) (hB : 0 ≤ B)
    (hC : ∀ m, ∑ i, (C m i)^2 ≤ B)
    (hZ : ∀ n, ∑ d, (Z n d)^2 ≤ L)
    (hmgf : ∀ (v : D → ℝ) (t : ℝ),
      expect q (fun n => Real.exp (t*(∑ d, v d*Z n d))) ≤
        Real.exp (b*(∑ d, (v d)^2)*t^2)) :
    (expect (prodDist p q) (fun z => (∑ i : Fin r → D, C z.1 i*(∏ a, Z z.2 (i a)))^k))^2 ≤
      B^k * ((2*Real.exp 1*((r*k).factorial:ℝ))*(Real.sqrt (b*L))^(r*k)) := by
  let Z' (n : N) (i : Fin r → D) := ∏ a, Z n (i a)
  have he := independent_dot_moment p q C Z' k
  change (expect (prodDist p q) (fun z => (∑ i : Fin r → D, C z.1 i * Z' z.2 i)^k))^2 ≤ _
  rw [he]
  refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
  have h₁ : (∑ i : Fin k → Fin r → D, (tensorMoment p C k i)^2) ≤ B^k := by
    rw [tensorMoment_normSq,← expect_const (hp.prodDist hp) (B^k)]
    apply expect_mono (hp.prodDist hp).nonneg
    intro z
    have hnorm := sum_mul_sq_le_sq_mul_sq univ (C z.1) (C z.2)
    have hsq : (∑ i, C z.1 i * C z.2 i)^2 ≤ B^2 := by
      rw [pow_two B]
      exact hnorm.trans (mul_le_mul (hC z.1) (hC z.2) (sum_nonneg fun _ _ => sq_nonneg _) hB)
    have habs : |∑ i, C z.1 i*C z.2 i| ≤ B :=
      (sq_le_sq₀ (abs_nonneg _) hB).1 (by simpa only [sq_abs] using hsq)
    exact (le_abs_self _).trans (by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) habs _)
  have h₂ : (∑ i : Fin k → Fin r → D, (tensorMoment q Z' k i)^2) ≤
      (2*Real.exp 1*((r*k).factorial:ℝ))*(Real.sqrt (b*L))^(r*k) := by
    rw [tensorMoment_normSq]
    have h := tensorMoment_subgaussian_bound hq Z hb hL hZ hmgf (r*k)
    rw [tensorMoment_normSq] at h
    have hpt (z : N × N) : ∑ i, Z' z.1 i * Z' z.2 i = (∑ d, Z z.1 d*Z z.2 d)^r := by
      unfold Z'
      simp_rw [← prod_mul_distrib]
      exact (sum_power_as_tuple (fun d => Z z.1 d*Z z.2 d) r).symm
    simpa only [hpt,← pow_mul] using h
  exact mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg hB _)

end
end DMMAC
