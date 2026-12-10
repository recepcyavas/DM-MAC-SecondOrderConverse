import DMMACProof.OutputSuccessBounds
import DMMACProof.CovarianceColumnEnergy

/-! The average conditional variance is sufficient for transport through
the success event. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
noncomputable section

variable {Ω L : Type*} [Fintype Ω] [Fintype L]

theorem eventMean_lower_of_label_variance {μ : Ω → ℝ} (hμ : IsPMF μ)
    (S : Ω → Prop) [DecidablePred S] (hp : 0 < eventMass μ S)
    (lab : Ω → L) (g : L → Ω → ℝ) :
    let m := fun l => expect (condDist μ id lab l) (g l)
    let V := expect (dist μ lab) (fun l => variance (condDist μ id lab l) (g l))
    eventMean μ S (fun x => m (lab x)) - Real.sqrt (V/eventMass μ S) ≤
      eventMean μ S (fun x => g (lab x) x) := by
  intro m V
  let r (x : Ω) := g (lab x) x-m (lab x)
  have hV : expect μ (fun x => (r x)^2) = V := by
    change expect μ (fun x => (g (lab x) (id x)-m (lab x))^2) = _
    rw [expect_label_rows hμ lab id (fun l x => (g l x-m l)^2)]
    simp only [V,expect,variance,m,mul_comm]
  have hr := (abs_le.mp (eventMean_abs_le_sqrt hμ S hp r)).1
  rw [hV,← expect_eventLaw] at hr
  change -Real.sqrt (V/eventMass μ S) ≤ expect (eventLaw μ S)
    (fun x => g (lab x) x-m (lab x)) at hr
  rw [expect_sub] at hr
  rw [← expect_eventLaw,← expect_eventLaw]
  linarith only [hr]

/-- Jensen's inequality for a square-root error term. -/
theorem expect_sqrt_mul_le {p : Ω → ℝ} (hp : IsPMF p) (f : Ω → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x, 0 ≤ f x) :
    expect p (fun x => Real.sqrt (c*f x)) ≤ Real.sqrt (c*expect p f) := by
  have h := expect_cauchy_sq p hp.nonneg (fun x => Real.sqrt (c*f x)) (fun _ => 1)
  simp only [mul_one,one_pow,expect_const hp] at h
  simp_rw [Real.sq_sqrt (mul_nonneg hc (hf _)),expect_const_mul] at h
  exact Real.le_sqrt_of_sq_le h

end
end DMMAC
