import DMMACProof.LabelEnergy
import InfoTheoryLib.Network.MACConverse
import InfoTheoryLib.StateChannel.Basic
import InfoTheoryLib.RelativeEntropy.Pinsker
import InfoTheoryLib.RelativeEntropy.Conditional
import InfoTheoryLib.Entropy.Collision

/-! Pinsker's inequality and tensorization for the labeled output in Part A.
No independence is imposed on the law of the output word. -/
namespace DMMAC
open InfoTheory Finset
open scoped BigOperators
noncomputable section

variable {Ω Γ Y : Type*} [Fintype Ω] [Fintype Γ] [Fintype Y]

def conditionalReferenceKL (μ : Ω → ℝ) (L : Ω → Γ) (F : Ω → Y) (q : Y → ℝ) :=
  ∑ l, InfoTheory.dist μ L l * relEntropyReal (condDist μ F L l) q

private theorem conditionalReferenceKL_eq (μ : Ω → ℝ) (hμ : IsPMF μ) (L : Ω → Γ)
    (F : Ω → Y) (q : Y → ℝ) (hq : ∀ y, 0 < q y) :
    conditionalReferenceKL μ L F q = -condEntropy μ F L - ∑ ω, μ ω * Real.log (q (F ω)) := by
  have hcross :
      (∑ l, InfoTheory.dist μ L l * ∑ y, condDist μ F L l y * Real.log (q y)) =
        ∑ ω, μ ω * Real.log (q (F ω)) := by
    simp_rw [mul_sum, ← mul_assoc, dist_mul_condDist hμ F L]
    rw [sum_comm, ← sum_dist_mul μ F (fun y => Real.log (q y))]
    apply sum_congr rfl
    intro y _
    rw [← sum_mul, sum_dist_pair_left]
  rw [← hcross]
  unfold conditionalReferenceKL condEntropy condEntropyAt
  rw [← sum_neg_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  have h := neg_entropy_sub_relEntropyReal (p := condDist μ F L l) (r := q)
    (fun y hy => ((hq y).ne' hy).elim)
  linear_combination -(InfoTheory.dist μ L l) * h

/-- Sum of the conditional coordinate divergences is at most the conditional
divergence of the word from the product of the reference distributions. -/
theorem conditionalKL_tensorization {n : ℕ} (μ : Ω → ℝ) (hμ : IsPMF μ) (L : Ω → Γ)
    (F : Ω → Fin n → Y) (Q : Fin n → Y → ℝ) (hQ : ∀ t y, 0 < Q t y) :
    (∑ t, conditionalReferenceKL μ L (fun z => F z t) (Q t)) ≤
      conditionalReferenceKL μ L F (prodPMF Q) := by
  have hprod : ∀ v, 0 < prodPMF Q v := fun v => Finset.prod_pos fun t _ => hQ t (v t)
  rw [conditionalReferenceKL_eq μ hμ L F _ hprod]
  simp_rw [conditionalReferenceKL_eq μ hμ L _ _ (hQ _)]
  have hcross : (∑ ω, μ ω * Real.log (prodPMF Q (F ω))) =
      ∑ t, ∑ ω, μ ω * Real.log (Q t (F ω t)) := by
    simp only [prodPMF, Real.log_prod (fun i _ => (hQ i _).ne'), mul_sum]
    exact sum_comm
  rw [hcross, sum_sub_distrib, sum_neg_distrib]
  linarith only [condEntropy_pi_le_sum hμ F L]

/-- The label's marginal divergence accounts for the difference in this comparison. -/
theorem conditionalKL_le_joint {μ : Ω → ℝ} (hμ : IsPMF μ)
    (L : Ω → Γ) (F : Ω → Y) {p : Γ → ℝ} (hp : IsPMF p) {q : Y → ℝ} (hq : IsPMF q)
    (hac : AbsCont (InfoTheory.dist μ (pair L F)) (prodDist p q)) :
    conditionalReferenceKL μ L F q ≤ relEntropyReal (InfoTheory.dist μ (pair L F)) (prodDist p q) := by
  let P := InfoTheory.dist μ (pair L F)
  let Q := prodDist p q
  have hP : IsPMF P := hμ.dist _
  have hQ : IsPMF Q := hp.prodDist hq
  have hmP : marg P = InfoTheory.dist μ L := funext (sum_dist_pair_right μ L F)
  have hmQ : marg Q = p := by
    funext l
    simp [marg,Q,prodDist,←mul_sum,hq.sum_eq_one]
  have hm := relEntropyReal_nonneg (marg_isPMF hP) (marg_isPMF hQ) (absCont_marg hQ.nonneg hac)
  have hc : conditionalReferenceKL μ L F q = condRelEntropy P Q := by
    rw [condRelEntropy_eq_sum_relEntropy, conditionalReferenceKL, hmP]
    apply sum_congr rfl
    intro l _
    by_cases hl : InfoTheory.dist μ L l = 0
    · simp [hl]
    · have hpl : p l ≠ 0 := by
        intro hz
        exact hl (by rw [← hmP]; exact absCont_marg hQ.nonneg hac l (by rwa [hmQ]))
      have hleft : condPMF P l = condDist μ F L l := by funext y; simp [condPMF,condDist,hmP,P]
      have hright : condPMF Q l = q := by
        funext y
        change (p l * q y) / marg Q l = q y
        rw [hmQ]
        field_simp
      rw [hleft,hright]
  change _ ≤ relEntropyReal P Q
  rw [chain_rule_relEntropy hP.nonneg hQ.nonneg hac, hc]
  linarith

/-- Conditional Euclidean squared shifts are controlled by twice the joint KL
in nats, even if a label is absent in either law. -/
theorem labelEnergy_le_jointKL {n : ℕ} (μ : Ω → ℝ) (hμ : IsPMF μ) (L : Ω → Γ)
    (F : Ω → Fin n → Y) {p : Γ → ℝ} (hp : IsPMF p) (Q : Fin n → Y → ℝ)
    (hQ : ∀ t, IsPMF (Q t)) (hqpos : ∀ t y, 0 < Q t y)
    (hac : AbsCont (InfoTheory.dist μ (pair L F)) (prodDist p (prodPMF Q))) :
    labelEnergy μ L F Q ≤ 2 * relEntropyReal (InfoTheory.dist μ (pair L F)) (prodDist p (prodPMF Q)) := by
  calc
    _ ≤ ∑ t, ∑ l, (2:ℝ) * (InfoTheory.dist μ L l *
        relEntropyReal (condDist μ (fun z => F z t) L l) (Q t)) := by
      apply sum_le_sum
      intro t _
      apply sum_le_sum
      intro l _
      by_cases hl : InfoTheory.dist μ L l = 0
      · simp [hl]
      · let a := condDist μ (fun z => F z t) L l
        have hdist := pinsker (condDist_isPMF hμ (fun z => F z t) L hl) (hQ t)
          (fun y hy => ((hqpos t y).ne' hy).elim)
        have he : ∑ y, (a y - Q t y)^2 ≤ (l1Dist a (Q t))^2 := by
          simpa only [sq_abs, l1Dist] using
            (sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun y => |a y-Q t y|) (fun _ _ => abs_nonneg _))
        have h2 : ∑ y, (a y-Q t y)^2 ≤ 2*relEntropyReal a (Q t) := by
          change l1Dist a (Q t)^2 / 2 ≤ relEntropyReal a (Q t) at hdist
          linarith
        have hh := mul_le_mul_of_nonneg_left h2 (dist_nonneg hμ L l)
        linarith only [hh]
    _ = 2 * ∑ t, conditionalReferenceKL μ L (fun z => F z t) (Q t) := by
      simp only [conditionalReferenceKL, mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((conditionalKL_tensorization μ hμ L F Q hqpos).trans
        (conditionalKL_le_joint hμ L F hp (prodPMF_isPMF hQ) hac)) (by norm_num)

end
end DMMAC
