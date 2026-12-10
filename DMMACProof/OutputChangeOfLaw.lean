import DMMACProof.RetainedLabelDivergence
import DMMACProof.RetainedPartitionLaw
import InfoTheoryLib.RelativeEntropy.Gibbs

/-! Change of law for a statistic of the cell labels and the output word. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section

/-- Finite Gibbs variational inequality, with the reference exponential moment normalized to one. -/
theorem expect_le_kl_of_exp_le_one {T : Type*} [Fintype T] {p q : T → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (hac : AbsCont p q) (f : T → ℝ)
    (hm : expect q (fun x => Real.exp (f x)) ≤ 1) :
    expect p f ≤ relEntropyReal p q := by
  have h := neg_log_sum_le_relEntropyReal_add hp hq.nonneg hac (fun x => -f x)
  simp only [neg_neg, mul_neg, sum_neg_distrib] at h
  have hmag : (∑ x, q x * Real.exp (f x)) ≤ 1 := by
    simpa only [InfoTheory.expect, mul_comm] using hm
  have hl := Real.log_nonpos (sum_nonneg (fun x _ => mul_nonneg (hq.nonneg x) (Real.exp_pos _).le)) hmag
  have he : expect p f = ∑ x, p x * f x := by simp only [InfoTheory.expect, mul_comm]
  linarith only [h,hl,he]

/-- The label is sampled from its original law independently of the reference outputs. -/
theorem compensate_by_label {L T : Type*} [Fintype L] [Fintype T] {p : L → ℝ} {q : T → ℝ}
    (hp : IsPMF p) (g : L → T → ℝ) (s : L → ℝ)
    (h : ∀ l, expect q (fun y => Real.exp (g l y)) ≤ Real.exp (s l)) :
    expect (prodDist p q) (fun z => Real.exp (g z.1 z.2 - s z.1)) ≤ 1 := by
  have hc (l : L) : expect q (fun y => Real.exp (g l y - s l)) ≤ 1 := by
    have he : expect q (fun y => Real.exp (g l y - s l)) =
        expect q (fun y => Real.exp (g l y)) / Real.exp (s l) := by
      simp only [InfoTheory.expect, Real.exp_sub, div_mul_eq_mul_div, sum_div]
    rw [he]
    exact (div_le_one (Real.exp_pos _)).2 (h l)
  calc
    _ = ∑ l, p l * expect q (fun y => Real.exp (g l y-s l)) := by
      simp only [InfoTheory.expect,prodDist,Fintype.sum_prod_type,mul_sum]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro y _
      ring
    _ ≤ ∑ l, p l * 1 := sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hc l) (hp.nonneg l)
    _ = _ := by simpa using hp.sum_eq_one

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

/-- The variational step of (99), for an arbitrary test on the two labels and the word. -/
theorem retained_label_exp_transfer {Γ Δ : Type*} [Fintype Γ] [Fintype Δ]
    (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hW : ∀ x y, 0 < W.transition x y) (hp : 0 < rectSuccess W c A B)
    (l₁ : A → Γ) (l₂ : B → Δ) (test : Γ × Δ → (Fin n → Y) → ℝ)
    (mgf : let μ := retainedJoint W c A B
           let T := fun z : RectangleObservation A B Y n => (l₁ z.1.1,l₂ z.1.2)
           expect (prodDist (InfoTheory.dist μ T) (rectOutputReference W c A B))
             (fun v => Real.exp (test v.1 v.2)) ≤ 1) :
    let μ := retainedJoint W c A B
    let L₁ := fun z : RectangleObservation A B Y n => l₁ z.1.1
    let L₂ := fun z : RectangleObservation A B Y n => l₂ z.1.2
    eventMean μ (retainedSuccess c A B) (fun z => test (L₁ z,L₂ z) z.2) ≤
      rectOutputDivergence W c A B + (entropyRV μ L₁+entropyRV μ L₂) / rectSuccess W c A B := by
  intro μ L₁ L₂
  let T := pair L₁ L₂
  let post := successPosterior W c A B
  let reference := prodDist (InfoTheory.dist μ T) (rectOutputReference W c A B)
  have hμ := retainedJoint_isPMF W c hA hB
  have hj := (successPosterior_isPMF W c hA hB hp).dist (pair T Prod.snd)
  have href : IsPMF reference := (hμ.dist T).prodDist (rectOutputReference_isPMF W c A B hA hB)
  obtain ⟨hac,_,hkl⟩ := retained_label_divergence W c hA hB hW hp (fun ij => (l₁ ij.1,l₂ ij.2))
  have ht := expect_le_kl_of_exp_le_one hj href hac (fun v => test v.1 v.2) mgf
  have hpush : expect (InfoTheory.dist post (pair T Prod.snd)) (fun v => test v.1 v.2) =
      expect post (fun z => test (L₁ z,L₂ z) z.2) := by
    simpa only [InfoTheory.expect,mul_comm,T,pair] using
      (sum_dist_mul post (pair T Prod.snd) (fun v => test v.1 v.2))
  rw [← expect_eventLaw]
  refine hpush.ge.trans (ht.trans (hkl.trans ?_))
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (entropyRV_pair_le_add hμ L₁ L₂) hp.le)

end
end DMMAC
