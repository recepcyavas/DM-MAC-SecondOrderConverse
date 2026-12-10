import DMMACProof.RectangleScales

/-! Passing from local continuity to averages over the retained positions. -/
namespace DMMAC
open Filter Finset Topology
open scoped BigOperators
open Classical
noncomputable section

theorem finite_average_error {n : ℕ} (hn : 0 < n) (F : Fin n → ℝ) (a C ε : ℝ)
    (hε : 0 ≤ ε) (bad : Finset (Fin n)) (hBound : ∀ t, |F t-a| ≤ C)
    (hGood : ∀ t, t ∉ bad → |F t-a| ≤ ε) :
    |(∑ t, F t)/(n:ℝ)-a| ≤ ε+C*((bad.card:ℝ)/(n:ℝ)) := by
  have hreal : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (∑ t, F t)/(n:ℝ)-a = (∑ t, (F t-a))/(n:ℝ) := by
    rw [sum_sub_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  rw [he,abs_div,abs_of_pos hreal]
  have hs : |∑ t, (F t-a)| ≤ ε*(n:ℝ)+C*bad.card := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ t, (ε+(if t ∈ bad then C else 0)) := by
        apply sum_le_sum
        intro t _
        by_cases ht : t ∈ bad
        · simpa [ht] using (hBound t).trans (by linarith : C ≤ ε+C)
        · simpa [ht] using hGood t ht
      _ = _ := by
        rw [sum_add_distrib,← sum_filter]
        have hi : univ.filter (fun t => t ∈ bad) = bad := by ext; simp
        rw [hi]
        simp [mul_comm]
  exact (div_le_div_of_nonneg_right hs hreal.le).trans_eq (by rw [add_div]; field_simp)

/-- A uniform bound and local control away from sublinear exceptional sets
suffice for convergence of the normalized finite-position average. -/
theorem average_of_good_positions (F : ∀ n : ℕ, Fin n → ℝ) (a C : ℝ)
    (hBound : ∀ n t, |F n t-a| ≤ C)
    (hLocal : ∀ ε : ℝ, 0 < ε → ∃ bad : ∀ n : ℕ, Finset (Fin n),
      Tendsto (fun n => ((bad n).card:ℝ)/(n:ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ∀ t, t ∉ bad n → |F n t-a| ≤ ε) :
    Tendsto (fun n => (∑ t, F n t)/(n:ℝ)) atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨bad,hbad,hgood⟩ := hLocal (ε/2) (half_pos hε)
  have htail : Tendsto (fun n => C*((bad n).card:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using hbad.const_mul C
  have hevent := eventually_ge_atTop (1:ℕ)
  have hm : ∀ᶠ n : ℕ in atTop, dist ((∑ t, F n t)/(n:ℝ)) a < ε := by
    filter_upwards [htail.eventually_lt_const (half_pos hε),hgood,hevent] with n hC hg hn
    have hb := finite_average_error (show 0 < n by omega) (F n) a C (ε/2) (half_pos hε).le
      (bad n) (hBound n) hg
    rw [Real.dist_eq]
    linarith only [hb,show C*(↑(bad n).card/(n:ℝ)) < ε/2 by simpa only [mul_div_assoc] using hC]
  exact eventually_atTop.1 hm

end
end DMMAC
