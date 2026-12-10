import DMMACProof.LabelQuadratic
import DMMACProof.SuccessConditioning

/-! Finite conditioning and absorption in (102)–(103). -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
noncomputable section

/-- Transport a cellwise mean lower bound through a possibly dependent success event.
The cost of the centered statistic is governed by its within-cell variance. -/
theorem success_lower_of_cell_moments {Ω L : Type*} [Fintype Ω] [Fintype L]
    {μ : Ω → ℝ} (hμ : IsPMF μ) (S : Ω → Prop) [DecidablePred S] (hp : 0 < eventMass μ S)
    (label : Ω → L) (g : L → Ω → ℝ) (energy shift : L → ℝ)
    {b v : ℝ} (hb : 0 ≤ b) (hs : ∀ l, 0 ≤ shift l)
    (hm : ∀ l, energy l - b * shift l ≤ expect (condDist μ id label l) (g l))
    (hv : ∀ l, variance (condDist μ id label l) (g l) ≤ v) :
    eventMean μ S (fun x => energy (label x)) -
        b * (expect μ (fun x => shift (label x)) / eventMass μ S) -
        Real.sqrt (v / eventMass μ S) ≤ eventMean μ S (fun x => g (label x) x) := by
  let m (l : L) := expect (condDist μ id label l) (g l)
  let r (x : Ω) := g (label x) x - m (label x)
  have hres : expect μ (fun x => (r x)^2) ≤ v := by
    change expect μ (fun x => (g (label x) (id x) - m (label x))^2) ≤ v
    rw [expect_label_rows hμ label id (fun l x => (g l x - m l)^2)]
    have hdist := hμ.dist label
    calc
      _ ≤ ∑ l, InfoTheory.dist μ label l * v := sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (hv l) (hdist.nonneg l)
      _ = v := by rw [← sum_mul,hdist.sum_eq_one,one_mul]
  have hdev := (abs_le.mp ((eventMean_abs_le_sqrt hμ S hp r).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hres hp.le)))).1
  have hshift := eventMean_nonneg_le hμ S hp (fun x => shift (label x)) (fun x => hs _)
  let post := eventLaw μ S
  have hmean := expect_mono (eventLaw_isPMF hμ S hp).nonneg (fun x => hm (label x))
  change expect post (fun x => energy (label x)-b*shift (label x)) ≤ expect post (fun x => m (label x)) at hmean
  rw [expect_sub,expect_const_mul] at hmean
  simp only [← expect_eventLaw] at hdev hshift ⊢
  change -_ ≤ expect post (fun x => g (label x) x - m (label x)) at hdev
  rw [expect_sub] at hdev
  change expect post (fun x => shift (label x)) ≤ _ at hshift
  change expect post (fun x => energy (label x)) - _ - _ ≤ expect post (fun x => g (label x) x)
  linarith only [hmean,hdev,mul_le_mul_of_nonneg_left hshift hb]

/-- Combining the two evaluations of the statistic yields the finite bound in (103). -/
theorem output_energy_absorb {e g k loss τ b : ℝ} (hτ : 0 < τ) (he : 0 ≤ e)
    (hsmall : b*τ ≤ 1/2) (hupper : τ*g - b*τ^2*e ≤ k) (hlower : e-loss ≤ g) :
    e ≤ 2*k/τ + 2*loss := by
  have h1 := mul_le_mul_of_nonneg_left hlower hτ.le
  have h2 := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hτ.le he)
  calc e ≤ (2*k+2*loss*τ)/τ := (le_div_iff₀ hτ).2 (by nlinarith only [h1,h2,hupper])
       _ = _ := by field_simp

end
end DMMAC
