import DMMACProof.SuccessConditioning
import InfoTheoryLib.Entropy.Conditional
import InfoTheoryLib.RelativeEntropy.Basic

/-! A finite label's entropy cost after conditioning on a successful event. -/
namespace DMMAC

open InfoTheory Finset
open scoped BigOperators

noncomputable section

variable {Ω L Y : Type*} [Fintype Ω] [Fintype L] [Fintype Y]

private theorem eventLaw_absCont {μ : Ω → ℝ} (S : Ω → Prop) [DecidablePred S] :
    AbsCont (eventLaw μ S) μ := by
  intro w hw
  by_cases hs : S w <;> simp [eventLaw,hs,hw]

omit [Fintype L] in
private theorem dist_absCont_of_absCont {μ ν : Ω → ℝ} (hμ : IsPMF μ)
    (h : AbsCont ν μ) (label : Ω → L) : AbsCont (dist ν label) (dist μ label) := by
  classical
  intro a ha
  unfold InfoTheory.dist
  apply sum_eq_zero
  intro w _
  by_cases hw : label w = a
  · have h0 := eq_zero_of_dist_eq_zero hμ label (hw ▸ ha : dist μ label (label w) = 0)
    simp [hw,h w h0]
  · simp [hw]

private theorem divergence_dist_eq_expect (ν : Ω → ℝ) (F : Ω → L) (q : L → ℝ) :
    relEntropyReal (dist ν F) q = expect ν (fun w => Real.log (dist ν F (F w) / q (F w))) := by
  simpa only [relEntropyReal, InfoTheory.expect, mul_comm] using
    sum_dist_mul ν F (fun a => Real.log (dist ν F a / q a))

/-- The label marginal in the denominator is taken before conditioning on S,
whereas its conditional probability in the numerator is evaluated after conditioning. -/
def labelCorrection (μ : Ω → ℝ) (S : Ω → Prop) [DecidablePred S]
    (label : Ω → L) (out : Ω → Y) : ℝ :=
  eventMean μ S (fun w => Real.log
    (condDist (eventLaw μ S) label out (out w) (label w) / dist μ label (label w)))

/-- Equation (label), for an arbitrary finite experiment and any output
reference q dominating the success-conditioned output distribution.
Absolute continuity includes unused label values. -/
theorem event_label_divergence {μ : Ω → ℝ} (hμ : IsPMF μ)
    (S : Ω → Prop) [DecidablePred S] (hp : 0 < eventMass μ S)
    (label : Ω → L) (out : Ω → Y) {q : Y → ℝ} (hq : IsPMF q)
    (hdom : AbsCont (dist (eventLaw μ S) out) q) :
    let ν := eventLaw μ S
    let j := dist ν (pair label out)
    let ref := prodDist (dist μ label) q
    AbsCont j ref ∧
      relEntropyReal j ref = relEntropyReal (dist ν out) q + labelCorrection μ S label out ∧
      relEntropyReal j ref ≤ relEntropyReal (dist ν out) q + entropyRV μ label / eventMass μ S := by
  intro ν j ref
  have hν : IsPMF ν := eventLaw_isPMF hμ S hp
  have hs : AbsCont ν μ := eventLaw_absCont S
  have hl : AbsCont (dist ν label) (dist μ label) := dist_absCont_of_absCont hμ hs label
  have hj : AbsCont j ref := by
    rintro ⟨a,y⟩ hz
    change dist μ label a * q y = 0 at hz
    rcases mul_eq_zero.mp hz with hz | hz
    · exact dist_pair_eq_zero_of_left hν label out (hl a hz) y
    · exact dist_pair_eq_zero_of_right hν label out (hdom y hz) a
  let corr (w : Ω) := Real.log (condDist ν label out (out w) (label w) / dist μ label (label w))
  let surprise (w : Ω) := -Real.log (dist μ label (label w))
  have ec : labelCorrection μ S label out = expect ν corr := (expect_eventLaw μ S corr).symm
  have happ (w : Ω) (hw : 0 < ν w) : 0 < dist μ label (label w) :=
    dist_pos hμ label ((hμ.nonneg w).lt_of_ne (fun e => hw.ne' (hs w e.symm)))
  have hchain : relEntropyReal j ref = relEntropyReal (dist ν out) q + labelCorrection μ S label out := by
    rw [ec, divergence_dist_eq_expect, divergence_dist_eq_expect]
    unfold InfoTheory.expect
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    rcases (hν.nonneg w).eq_or_lt with hz | hw
    · simp [← hz]
    · have hy := dist_pos hν out hw
      have hq' := (hq.nonneg (out w)).lt_of_ne (fun e => hy.ne' (hdom _ e.symm))
      have hπ := happ w hw
      have hj' : 0 < dist ν (pair label out) (label w,out w) := dist_pos hν (pair label out) hw
      have hcond := condDist_pos hν label out hw
      change Real.log (dist ν (pair label out) (label w,out w) /
        (dist μ label (label w) * q (out w))) * ν w = Real.log (dist ν out (out w)/q (out w)) * ν w +
          Real.log (condDist ν label out (out w) (label w)/dist μ label (label w)) * ν w
      rw [Real.log_div hj'.ne' (mul_pos hπ hq').ne', Real.log_mul hπ.ne' hq'.ne',
        Real.log_div hy.ne' hq'.ne', Real.log_div hcond.ne' hπ.ne',
        ← dist_pair_swap ν label out (label w) (out w), log_dist_pair_eq hν out label hw]
      ring
  have hsurprise : expect μ surprise = entropyRV μ label := by
    rw [entropyRV_eq]
    simp [InfoTheory.expect,surprise,sum_neg_distrib,mul_comm]
  have hc : expect ν corr ≤ expect ν surprise := by
    apply sum_le_sum
    intro w _
    rcases (hν.nonneg w).eq_or_lt with hz | hw
    · simp [← hz]
    · refine mul_le_mul_of_nonneg_right ?_ hw.le
      have hcond := condDist_pos hν label out hw
      have hle := (condDist_isPMF hν label out (dist_pos hν out hw).ne').le_one (label w)
      dsimp [corr,surprise]
      rw [Real.log_div hcond.ne' (happ w hw).ne']
      linarith [Real.log_nonpos hcond.le hle]
  have hnonneg (w : Ω) : 0 ≤ surprise w :=
    neg_nonneg.mpr (Real.log_nonpos ((hμ.dist label).nonneg _) ((hμ.dist label).le_one _))
  have hbound := eventMean_nonneg_le hμ S hp surprise hnonneg
  rw [hsurprise, ← expect_eventLaw] at hbound
  exact ⟨hj,hchain,hchain.trans_le (add_le_add le_rfl (ec.trans_le (hc.trans hbound)))⟩

end
end DMMAC
