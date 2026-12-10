import DMMACProof.QuadraticNotation

/-! Cauchy--Schwarz for the off-diagonal terms of the bilinear second moment. -/
namespace DMMAC
open Finset
open scoped BigOperators
noncomputable section

/-- One sum over pairs of positions and two finite coordinate sets. The
cardinality factors depend only on the alphabets. -/
theorem covariance_cross_sum_bound {T I J : Type*} [Fintype T] [Fintype I] [Fintype J]
    (A : T → I → ℝ) (B : T → J → ℝ) :
    ((∑ t, ∑ i, ∑ j, |A t i| * |B t j|)^2) ≤
      (Fintype.card J:ℝ)*(Fintype.card I:ℝ) *
        (∑ t, ∑ i, (A t i)^2) * (∑ t, ∑ j, (B t j)^2) := by
  let f (u : T × I × J) := |A u.1 u.2.1|
  let g (u : T × I × J) := |B u.1 u.2.2|
  have hf : ∑ u : T × I × J, (f u)^2 = (Fintype.card J:ℝ)*(∑ t, ∑ i, (A t i)^2) := by
    simp only [Fintype.sum_prod_type,f,sq_abs,sum_const,card_univ,nsmul_eq_mul,mul_sum]
  have hg : ∑ u : T × I × J, (g u)^2 = (Fintype.card I:ℝ)*(∑ t, ∑ j, (B t j)^2) := by
    simp only [Fintype.sum_prod_type,g,sq_abs,sum_const,card_univ,nsmul_eq_mul,mul_sum]
  have h := sum_mul_sq_le_sq_mul_sq univ f g
  rw [hf,hg] at h
  have he : (Fintype.card J:ℝ)*(∑ t, ∑ i, (A t i)^2) * ((Fintype.card I:ℝ)*(∑ t, ∑ j, (B t j)^2)) =
      (Fintype.card J:ℝ)*(Fintype.card I:ℝ) * (∑ t, ∑ i, (A t i)^2)*(∑ t, ∑ j, (B t j)^2) := by ring
  rw [he] at h
  simpa only [f,g,Fintype.sum_prod_type] using h

end
end DMMAC
