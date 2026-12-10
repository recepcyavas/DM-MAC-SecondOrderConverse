import DMMACProof.MemorylessMoments
import DMMACProof.SuccessConditioning

/-! A finite mixture of product output laws, as in Lemma 1 of v6.8.
The mean tests and the output noise are estimated separately. -/
namespace DMMAC
open InfoTheory Finset
open scoped BigOperators
noncomputable section

variable {Y M Z : Type*} [Fintype Y] [Fintype M] [Fintype Z] {n : ℕ}

/-- The estimate before choosing the schedule ηₙ. The table T represents the
one-letter means as sums of tests on the messages. -/
theorem transferWordEstimate (q : M → ℝ) (hq : IsPMF q) (K : M → Fin n → Y → ℝ)
    (hK : ∀ m t, IsPMF (K m t)) (S : M × (Fin n → Y) → Prop) [DecidablePred S]
    (f : M → Fin n → Y → ℝ) (hf : ∀ m t y, |f m t y| ≤ 1)
    (T : Fin n → Z → M → ℝ) (d : ℝ)
    (hmean : ∀ m t, InfoTheory.expect (K m t) (f m t) = ∑ x, T t x m)
    (hp : 0 < eventMass (jointOf q (fun m => prodPMF (K m))) S)
    (htest : ∀ t x, |eventMean (jointOf q (fun m => prodPMF (K m))) S (fun z => T t x z.1) -
      InfoTheory.expect (jointOf q (fun m => prodPMF (K m))) (fun z => T t x z.1)| ≤ d) :
    let μ := jointOf q (fun m => prodPMF (K m))
    let F := fun z : M × (Fin n → Y) => ∑ t, f z.1 t (z.2 t)
    |eventMean μ S F - InfoTheory.expect μ F| ≤ (n:ℝ) * Fintype.card Z * d +
      Real.sqrt (n / eventMass μ S) := by
  intro μ F
  let B := fun z : M × (Fin n → Y) => ∑ t, ∑ x, T t x z.1
  let H := fun z : M × (Fin n → Y) => wordResidual (K z.1) (f z.1) z.2
  let ν := eventLaw μ S
  have hμ : IsPMF μ := jointOf_isPMF hq (fun m => prodPMF_isPMF (hK m))
  have hF : F = fun z => H z + B z := by
    funext z
    dsimp [F,H,B,wordResidual]
    simp_rw [hmean]
    rw [sum_sub_distrib, sub_add_cancel]
  have hzero : InfoTheory.expect μ H = 0 := by
    rw [finite_joint_expect]
    change InfoTheory.expect q (fun m => InfoTheory.expect (prodPMF (K m)) (wordResidual (K m) (f m))) = 0
    simp_rw [wordResidual_mean (hK _)]
    simpa using expect_const hq 0
  have hsecond : InfoTheory.expect μ (fun z => (H z)^2) ≤ (n:ℝ) := by
    rw [finite_joint_expect, ← expect_const hq (n:ℝ)]
    exact expect_mono hq.nonneg (fun m => wordResidual_secondMoment_le (hK m) (f m) (hf m))
  have hnoise : |InfoTheory.expect ν H| ≤ Real.sqrt (n / eventMass μ S) := by
    rw [expect_eventLaw]
    exact (eventMean_abs_le_sqrt hμ S hp H).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hsecond hp.le))
  let diff := fun t x => InfoTheory.expect ν (fun z => T t x z.1) -
    InfoTheory.expect μ (fun z => T t x z.1)
  have hd (t x) : |diff t x| ≤ d := by
    simpa only [diff,ν,expect_eventLaw] using htest t x
  have hb : |InfoTheory.expect ν B - InfoTheory.expect μ B| ≤ (n:ℝ) * Fintype.card Z * d := by
    calc
      _ = |∑ t, ∑ x, diff t x| := by simp only [B,diff,expect_sum,sum_sub_distrib]
      _ ≤ ∑ t, |∑ x, diff t x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : Fin n, ∑ x : Z, d := by
        apply sum_le_sum
        intro t _
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => hd t x)
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  rw [← expect_eventLaw, hF, expect_add, expect_add, hzero, zero_add, add_sub_assoc]
  exact (abs_add_le _ _).trans ((add_le_add hnoise hb).trans_eq (add_comm ..))

end
end DMMAC
