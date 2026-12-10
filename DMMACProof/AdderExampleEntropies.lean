import DMMACProof.AdderExampleChannels
import InfoTheoryLib.Entropy.Collision
import InfoTheoryLib.RelativeEntropy.Pinsker

/-! Strict entropy maxima for the two binary sums used in Section V. -/
namespace DMMAC

open InfoTheory Real Finset

def adderSumLaw (a b : ℝ) : Fin 3 → ℝ :=
  ![(1-a)*(1-b),a*(1-b)+(1-a)*b,a*b]

noncomputable def adderNoiseLaw (a b : ℝ) : Fin 4 → ℝ :=
  ![(1-a)*(1-b)/2,(1-a*b)/2,(1-(1-a)*(1-b))/2,a*b/2]

private theorem adderSumLaw_isPMF {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) : IsPMF (adderSumLaw a b) := by
  have ha₀ := ha.1
  have hb₀ := hb.1
  have ha₁ := sub_nonneg.mpr ha.2
  have hb₁ := sub_nonneg.mpr hb.2
  constructor
  · intro i
    fin_cases i <;> simp [adderSumLaw] <;> positivity
  · simp [adderSumLaw,Fin.sum_univ_three]
    ring

private theorem adderNoiseLaw_isPMF {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) : IsPMF (adderNoiseLaw a b) := by
  have ha₀ := ha.1
  have hb₀ := hb.1
  have ha₁ := sub_nonneg.mpr ha.2
  have hb₁ := sub_nonneg.mpr hb.2
  have hc : 0 ≤ 1-a*b := sub_nonneg.mpr (calc
    a*b ≤ 1*b := mul_le_mul_of_nonneg_right ha.2 hb₀
    _ ≤ 1 := by simpa only [one_mul] using hb.2)
  have hd : 0 ≤ 1-(1-a)*(1-b) := sub_nonneg.mpr (calc
    (1-a)*(1-b) ≤ 1*(1-b) := mul_le_mul_of_nonneg_right (sub_le_self _ ha₀) hb₁
    _ ≤ 1 := by simpa only [one_mul] using (sub_le_self (1:ℝ) hb₀))
  constructor
  · intro i
    fin_cases i <;> simp [adderNoiseLaw] <;> positivity
  · simp [adderNoiseLaw,Fin.sum_univ_four]
    ring

private theorem log_quarter : log (1/4 : ℝ) = -2*log 2 := by
  rw [show (1/4:ℝ) = ((2:ℝ)^2)⁻¹ by norm_num,log_inv,log_pow]
  norm_num

private theorem log_half : log (1/2 : ℝ) = -log 2 := by
  rw [one_div,log_inv]

private theorem log_eighth : log (1/8 : ℝ) = -3*log 2 := by
  rw [show (1/8:ℝ) = ((2:ℝ)^3)⁻¹ by norm_num,log_inv,log_pow]
  norm_num

private theorem log_three_eighths : log (3/8 : ℝ) = log 3 - 3*log 2 := by
  rw [show (3/8:ℝ) = 3*(1/8) by ring,log_mul (by norm_num) (by norm_num),log_eighth]
  ring

private theorem abs_sub_pair (p q r : ℝ) :
    |p-q| ≤ |p-r| + |q-r| := by
  simpa only [abs_sub_comm r q] using (abs_sub_le p r q)

private theorem entropy_gap_from_l1 {X : Type*} [Fintype X] {p r : X → ℝ}
    (hp : IsPMF p) (hr : IsPMF r) (hrp : ∀ i, 0 < r i)
    (s : ℝ) (hL : |s| ≤ l1Dist p r) :
    entropy p - entropy r + s^2/2 ≤ ∑ i, (r i-p i)*log (r i) := by
  have hac : AbsCont p r := fun i hi => ((hrp i).ne' hi).elim
  have h := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) hL 2)
    (by norm_num : (0:ℝ) ≤ 2)).trans (pinsker hp hr hac)
  rw [sq_abs] at h
  have hP := neg_entropy_sub_relEntropyReal hac
  have hR := neg_entropy_sub_relEntropyReal (p := r) (r := r) (fun _ hi => hi)
  rw [relEntropyReal_self,sub_zero] at hR
  simp only [sub_mul,sum_sub_distrib]
  linarith only [h,hP,hR]

/-- Strictly quadratic entropy gap for the sum of the two input bits. -/
theorem adderSumLaw_entropy_gap {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    entropy (adderSumLaw a b) ≤ entropy (adderSumLaw (1/2) (1/2)) -
      (1-log 2)*(a+b-1)^2/2 - log 2*(a-b)^2/2 := by
  let p := adderSumLaw a b
  let r : Fin 3 → ℝ := ![1/4,1/2,1/4]
  have hr : r = adderSumLaw (1/2) (1/2) := by
    funext i
    fin_cases i <;> norm_num [r,adderSumLaw]
  have hrpos (i : Fin 3) : 0 < r i := by fin_cases i <;> norm_num [r]
  have hL : |a+b-1| ≤ l1Dist p r := by
    have h := abs_sub_pair (p 2) (p 0) (1/4)
    have hdiff : p 2-p 0 = a+b-1 := by simp [p,adderSumLaw]; ring
    rw [hdiff] at h
    rw [l1Dist,Fin.sum_univ_three]
    simp only [r,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons]
    linarith only [h,abs_nonneg (p 1-1/2)]
  have hrP : IsPMF r := by
    rw [hr]
    exact adderSumLaw_isPMF (by norm_num) (by norm_num)
  have h := entropy_gap_from_l1 (adderSumLaw_isPMF ha hb)
    hrP hrpos (a+b-1) hL
  have hcross : (∑ i, (r i-p i)*log (r i)) = log 2*((a+b-1)^2-(a-b)^2)/2 := by
    simp only [Fin.sum_univ_three,r,p,adderSumLaw,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,log_quarter,log_half]
    ring
  rw [hcross,hr] at h
  nlinarith only [h]

/-- Strictly quadratic entropy gap when independent fair binary noise is
added to the sum of the two input bits. -/
theorem adderNoiseLaw_entropy_gap {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    entropy (adderNoiseLaw a b) ≤ entropy (adderNoiseLaw (1/2) (1/2)) -
      (2-log 3)*(a+b-1)^2/4 - log 3*(a-b)^2/4 := by
  let p := adderNoiseLaw a b
  let r : Fin 4 → ℝ := ![1/8,3/8,3/8,1/8]
  have hr : r = adderNoiseLaw (1/2) (1/2) := by
    funext i
    fin_cases i <;> norm_num [r,adderNoiseLaw]
  have hrpos (i : Fin 4) : 0 < r i := by fin_cases i <;> norm_num [r]
  have hL : |a+b-1| ≤ l1Dist p r := by
    have hend := abs_sub_pair (p 3) (p 0) (1/8)
    have hin := abs_sub_pair (p 2) (p 1) (3/8)
    have h₁ : p 3-p 0 = (a+b-1)/2 := by simp [p,adderNoiseLaw]; ring
    have h₂ : p 2-p 1 = (a+b-1)/2 := by simp [p,adderNoiseLaw]; ring
    rw [h₁,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hend
    rw [h₂,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hin
    rw [l1Dist,Fin.sum_univ_four]
    simp only [r,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
    linarith only [hend,hin]
  have hrP : IsPMF r := by
    rw [hr]
    exact adderNoiseLaw_isPMF (by norm_num) (by norm_num)
  have h := entropy_gap_from_l1 (adderNoiseLaw_isPMF ha hb)
    hrP hrpos (a+b-1) hL
  have hcross : (∑ i, (r i-p i)*log (r i)) = log 3*((a+b-1)^2-(a-b)^2)/4 := by
    simp only [Fin.sum_univ_four,r,p,adderNoiseLaw,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,
      log_eighth,log_three_eighths]
    ring
  rw [hcross,hr] at h
  nlinarith only [h]

theorem adderSumLaw_uniform_entropy : entropy (adderSumLaw (1/2) (1/2)) = (3/2)*log 2 := by
  have hr : adderSumLaw (1/2) (1/2) = ![1/4,1/2,1/4] := by
    funext i
    fin_cases i <;> norm_num [adderSumLaw]
  rw [hr,entropy_eq_sum_negMulLog,Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,negMulLog,log_quarter,log_half]
  ring

theorem adderNoiseLaw_uniform_entropy :
    entropy (adderNoiseLaw (1/2) (1/2)) = 3*log 2-(3/4)*log 3 := by
  have hr : adderNoiseLaw (1/2) (1/2) = ![1/8,3/8,3/8,1/8] := by
    funext i
    fin_cases i <;> norm_num [adderNoiseLaw]
  rw [hr,entropy_eq_sum_negMulLog,Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,negMulLog,log_eighth,log_three_eighths]
  ring

end DMMAC
