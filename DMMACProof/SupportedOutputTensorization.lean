import DMMACProof.OutputTensorization
import DMMACProof.RetainedOutputSupport

/-! Tensorization of the retained output divergence, with support on the
observed outputs as the only requirement on the reference. -/
namespace DMMAC

open InfoTheory Finset
noncomputable section

variable {Ω Γ Y : Type*} [Fintype Ω] [Fintype Γ] [Fintype Y]

private theorem conditional_ref_supported {μ : Ω → ℝ} (hμ : IsPMF μ)
    (L : Ω → Γ) (F : Ω → Y) {q : Y → ℝ} (hac : AbsCont (dist μ F) q) (l : Γ) :
    AbsCont (condDist μ F L l) q := by
  classical
  intro y hy
  have hpair : dist μ (pair L F) (l,y) = 0 := by
    apply le_antisymm _ ((hμ.dist (pair L F)).nonneg _)
    calc
      _ ≤ ∑ x, dist μ (pair L F) (x,y) :=
        single_le_sum (fun x _ => (hμ.dist (pair L F)).nonneg (x,y)) (mem_univ l)
      _ = dist μ F y := sum_dist_pair_left μ L F y
      _ = 0 := hac y hy
  simp only [condDist,hpair,zero_div]

private theorem conditionalReferenceKL_supported (μ : Ω → ℝ) (hμ : IsPMF μ) (L : Ω → Γ)
    (F : Ω → Y) (q : Y → ℝ) (hq : AbsCont (dist μ F) q) :
    conditionalReferenceKL μ L F q = -condEntropy μ F L - ∑ ω, μ ω * Real.log (q (F ω)) := by
  have hcross :
      (∑ l, dist μ L l * ∑ y, condDist μ F L l y * Real.log (q y)) =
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
    (conditional_ref_supported hμ L F hq l)
  linear_combination -(dist μ L l)*h

private theorem reference_at_supported_outcome {n : ℕ} {μ : Ω → ℝ} (hμ : IsPMF μ)
    (F : Ω → Fin n → Y) {Q : Fin n → Y → ℝ} (hq : AbsCont (dist μ F) (prodPMF Q))
    (ω : Ω) (hw : 0 < μ ω) (t : Fin n) :
    Q t (F ω t) ≠ 0 := by
  intro ht
  have hProd : prodPMF Q (F ω) = 0 := prod_eq_zero (mem_univ t) ht
  exact (dist_pos hμ F hw).ne' (hq _ hProd)

private theorem coordinate_ref_supported {n : ℕ} {μ : Ω → ℝ} (hμ : IsPMF μ)
    (F : Ω → Fin n → Y) {Q : Fin n → Y → ℝ} (hq : AbsCont (dist μ F) (prodPMF Q))
    (t : Fin n) : AbsCont (dist μ (fun z => F z t)) (Q t) := by
  classical
  intro y hy
  unfold InfoTheory.dist
  apply sum_eq_zero
  intro ω _
  by_cases h : F ω t = y
  · rw [if_pos h]
    apply le_antisymm _ (hμ.nonneg ω)
    by_contra! hw
    exact reference_at_supported_outcome hμ F hq ω hw t (h ▸ hy)
  · rw [if_neg h]

theorem conditionalKL_tensorization_supported {n : ℕ} (μ : Ω → ℝ) (hμ : IsPMF μ)
    (L : Ω → Γ) (F : Ω → Fin n → Y) (Q : Fin n → Y → ℝ)
    (hq : AbsCont (dist μ F) (prodPMF Q)) :
    (∑ t, conditionalReferenceKL μ L (fun z => F z t) (Q t)) ≤
      conditionalReferenceKL μ L F (prodPMF Q) := by
  rw [conditionalReferenceKL_supported μ hμ L F _ hq]
  have hc (t : Fin n) := conditionalReferenceKL_supported μ hμ L (fun z => F z t)
    (Q t) (coordinate_ref_supported hμ F hq t)
  simp_rw [hc]
  have hcross : (∑ ω, μ ω * Real.log (prodPMF Q (F ω))) =
      ∑ t, ∑ ω, μ ω * Real.log (Q t (F ω t)) := by
    calc
      _ = ∑ ω, μ ω * ∑ t, Real.log (Q t (F ω t)) := by
        apply sum_congr rfl
        intro ω _
        by_cases hz : μ ω = 0
        · simp [hz]
        · have hpos := lt_of_le_of_ne (hμ.nonneg ω) (Ne.symm hz)
          rw [prodPMF,Real.log_prod (fun i _ => reference_at_supported_outcome hμ F hq ω hpos i)]
      _ = _ := by simp only [mul_sum]; exact sum_comm
  rw [hcross, sum_sub_distrib, sum_neg_distrib]
  linarith only [condEntropy_pi_le_sum hμ F L]

/-- Twice the joint KL controls the conditional coordinate shifts. This
version uses the support hypothesis on the joint law instead of strict
positivity in the product of the reference output laws. -/
theorem labelEnergy_le_jointKL_supported {n : ℕ} (μ : Ω → ℝ) (hμ : IsPMF μ)
    (L : Ω → Γ) (F : Ω → Fin n → Y) {p : Γ → ℝ} (hp : IsPMF p)
    (Q : Fin n → Y → ℝ) (hQ : ∀ t, IsPMF (Q t))
    (hac : AbsCont (dist μ (pair L F)) (prodDist p (prodPMF Q))) :
    labelEnergy μ L F Q ≤ 2 * relEntropyReal (dist μ (pair L F)) (prodDist p (prodPMF Q)) := by
  have hw : AbsCont (dist μ F) (prodPMF Q) := by
    intro y hy
    rw [← sum_dist_pair_left μ L F y]
    exact sum_eq_zero fun l _ => hac (l,y) (by simp [prodDist,hy])
  calc
    _ ≤ ∑ t, ∑ l, (2:ℝ) * (dist μ L l *
        relEntropyReal (condDist μ (fun z => F z t) L l) (Q t)) := by
      apply sum_le_sum
      intro t _
      apply sum_le_sum
      intro l _
      by_cases hl : dist μ L l = 0
      · simp [hl]
      · let a := condDist μ (fun z => F z t) L l
        have hdist := pinsker (condDist_isPMF hμ (fun z => F z t) L hl) (hQ t)
          (conditional_ref_supported hμ L _ (coordinate_ref_supported hμ F hw t) l)
        have he : ∑ y, (a y - Q t y)^2 ≤ (l1Dist a (Q t))^2 := by
          simpa only [sq_abs,l1Dist] using
            (sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun y => |a y-Q t y|)
              (fun _ _ => abs_nonneg _))
        have h2 : ∑ y, (a y-Q t y)^2 ≤ 2*relEntropyReal a (Q t) := by
          change l1Dist a (Q t)^2 / 2 ≤ relEntropyReal a (Q t) at hdist
          linarith
        have hh := mul_le_mul_of_nonneg_left h2 (dist_nonneg hμ L l)
        linarith only [hh]
    _ = 2 * ∑ t, conditionalReferenceKL μ L (fun z => F z t) (Q t) := by
      simp only [conditionalReferenceKL,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((conditionalKL_tensorization_supported μ hμ L F Q hw).trans
        (conditionalKL_le_joint hμ L F hp (prodPMF_isPMF hQ) hac)) (by norm_num)

end
end DMMAC
