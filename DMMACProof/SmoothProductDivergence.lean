import DMMACProof.ReferenceSmoothing
import DMMACProof.MemorylessMoments

/-! Product-reference divergence comparison using the posterior one-letter support. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section
variable {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y]

/-- Domination of the coordinate laws implies absolute continuity with respect
to the product of the dominating laws. -/
theorem absCont_prodPMF_of_marginal_dom {μ : (I → Y) → ℝ} (hμ : IsPMF μ)
    {q : I → Y → ℝ} {p : ℝ} (hp : 0 < p)
    (hdom : ∀ t y, InfoTheory.dist μ (fun z => z t) y ≤ q t y/p) :
    AbsCont μ (prodPMF q) := by
  intro z hz
  by_contra hn
  have hu : 0 < μ z := lt_of_le_of_ne (hμ.nonneg z) (Ne.symm hn)
  have hq (t : I) : 0 < q t (z t) :=
    (div_pos_iff_of_pos_right hp).1 ((dist_pos hμ (fun z => z t) hu).trans_le (hdom t (z t)))
  exact (prod_pos fun t _ => hq t).ne' hz

/-- The divergence to the original product is at most the divergence to the
smoothed product plus the mixture weight times the number of coordinates,
divided by the success probability. -/
theorem relEntropyReal_prodPMF_smooth_sub_le {μ : (I → Y) → ℝ} (hμ : IsPMF μ)
    {q s : I → Y → ℝ} (hs : ∀ t, IsPMF (s t)) {p τ : ℝ} (hp : 0 < p)
    (hτ : 0 ≤ τ) (hτ' : τ < 1)
    (hdom : ∀ t y, InfoTheory.dist μ (fun z => z t) y ≤ q t y/p) :
    relEntropyReal μ (prodPMF q) -
      relEntropyReal μ (prodPMF (fun t => smoothPMF τ (q t) (s t))) ≤ (Fintype.card I:ℝ)*τ/p := by
  let Q := fun t => smoothPMF τ (q t) (s t)
  have hq (z : I → Y) (hz : 0 < μ z) (t : I) : 0 < q t (z t) :=
    (div_pos_iff_of_pos_right hp).1 ((dist_pos hμ (fun z => z t) hz).trans_le (hdom t (z t)))
  have hpt (z : I → Y) :
      μ z*(Real.log (μ z/prodPMF q z)-Real.log (μ z/prodPMF Q z)) =
        μ z*(∑ t, Real.log (Q t (z t)/q t (z t))) := by
    by_cases hz : μ z = 0
    · simp [hz]
    · have hz' : 0 < μ z := lt_of_le_of_ne (hμ.nonneg z) (Ne.symm hz)
      have hQ (t : I) : 0 < Q t (z t) :=
        smoothPMF_pos_of_original hτ hτ' (hs t).nonneg (hq z hz' t)
      have hqprod : 0 < prodPMF q z := prod_pos (fun t _ => hq z hz' t)
      have hQprod : 0 < prodPMF Q z := prod_pos (fun t _ => hQ t)
      apply congrArg (fun x : ℝ => μ z*x)
      rw [Real.log_div hz hqprod.ne',Real.log_div hz hQprod.ne']
      simp_rw [fun t => Real.log_div (hQ t).ne' (hq z hz' t).ne']
      rw [sum_sub_distrib]
      unfold prodPMF
      rw [Real.log_prod (fun t _ => (hq z hz' t).ne'),
        Real.log_prod (fun t _ => (hQ t).ne')]
      ring
  have hcoord (t : I) :
      expect μ (fun z => Real.log (Q t (z t)/q t (z t))) ≤ τ/p := by
    let ν := InfoTheory.dist μ (fun z => z t)
    have hν : IsPMF ν := hμ.dist _
    have he : expect μ (fun z => Real.log (Q t (z t)/q t (z t))) =
        ∑ y, ν y*Real.log (Q t y/q t y) := by
      rw [sum_dist_mul]
      simp only [expect,mul_comm]
    rw [he]
    calc
      _ ≤ ∑ y, (τ/p)*s t y := by
        apply sum_le_sum
        intro y _
        by_cases hy : ν y = 0
        · rw [hy,zero_mul]
          exact mul_nonneg (div_nonneg hτ hp.le) ((hs t).nonneg y)
        · have hpq := (lt_of_le_of_ne (hν.nonneg y) (Ne.symm hy)).trans_le (hdom t y)
          have hqy := (div_pos_iff_of_pos_right hp).1 hpq
          have hst := (hs t).nonneg y
          calc
            _ ≤ ν y*(τ*s t y/q t y) := mul_le_mul_of_nonneg_left
              (log_smoothPMF_div_le hτ hτ' (hs t).nonneg hqy) (hν.nonneg y)
            _ ≤ (q t y/p)*(τ*s t y/q t y) := mul_le_mul_of_nonneg_right (hdom t y)
              (div_nonneg (mul_nonneg hτ hst) hqy.le)
            _ = _ := by field_simp <;> ring
      _ = _ := by rw [← mul_sum,(hs t).sum_eq_one,mul_one]
  change relEntropyReal μ (prodPMF q) - relEntropyReal μ (prodPMF Q) ≤ _
  calc
    _ = expect μ (fun z => ∑ t, Real.log (Q t (z t)/q t (z t))) := by
      rw [relEntropyReal_eq_expect,relEntropyReal_eq_expect,← expect_sub]
      unfold expect
      apply sum_congr rfl
      intro z _
      exact (mul_comm _ _).trans ((hpt z).trans (mul_comm _ _))
    _ = ∑ t, expect μ (fun z => Real.log (Q t (z t)/q t (z t))) := by rw [expect_sum]
    _ ≤ ∑ _t : I, τ/p := sum_le_sum (fun t _ => hcoord t)
    _ = _ := by simp [nsmul_eq_mul,mul_div_assoc]

end
end DMMAC

