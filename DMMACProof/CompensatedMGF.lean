import DMMACProof.ProductVariance

/-! The compensated moment-generating identity in Appendix C. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
noncomputable section
variable {M N : Type*} [Fintype M] [Fintype N]

/-- Center a conditional Gaussian row at its conditional mean. A Gaussian
marginal gives the exact compensated identity, even when the rows differ. -/
theorem compensated_mgf_identity {p : M → ℝ} {q : N → ℝ} (hq : IsPMF q)
    (J : M × N → ℝ) (G : M × N → ℝ → ℝ) (s : N → ℝ)
    (hGauss : ∀ n t, expect p (fun m => G (m,n) t) = Real.exp (s n*t^2/2))
    (t : ℝ) :
    let centered := fun z => Real.exp (-t*J z) * G z t
    expect (prodDist p q) (fun z =>
      Real.exp (t*J z-s z.2*t^2/2)*centered z) = 1 := by
  intro centered
  rw [expect_prod_snd]
  have he (z : M × N) : Real.exp (t*J z-s z.2*t^2/2)*centered z =
      Real.exp (-(s z.2*t^2/2))*G z t := by
    dsimp [centered]
    rw [← mul_assoc,← Real.exp_add]
    congr 2
    ring
  simp_rw [he,expect_const_mul,hGauss,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  exact expect_const hq 1

end
end DMMAC
