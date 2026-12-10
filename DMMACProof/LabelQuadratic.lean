import DMMACProof.LabelEnergy
import DMMACProof.MemorylessMoments

/-! The finite label statistic in Lemma 3, before specializing either measure
to the uniform retained messages or their success-conditioned distribution. -/
namespace DMMAC
open InfoTheory Finset
open scoped BigOperators
noncomputable section

variable {Ω Γ Y : Type*} [Fintype Ω] [Fintype Γ] [Fintype Y] {n : ℕ}

/-- Expand an expectation over a label and observation into conditional rows.
Null labels have zero weight in this identity. -/
theorem expect_label_rows {μ : Ω → ℝ} (hμ : IsPMF μ) (L : Ω → Γ) (O : Ω → Y)
    (F : Γ → Y → ℝ) :
    InfoTheory.expect μ (fun z => F (L z) (O z)) =
      ∑ l, InfoTheory.dist μ L l * InfoTheory.expect (condDist μ O L l) (F l) := by
  let test := fun z : Γ × Y => F z.1 z.2
  calc
    _ = ∑ z, μ z * test (pair L O z) := sum_congr rfl (fun z _ => mul_comm _ _)
    _ = ∑ u, InfoTheory.dist μ (pair L O) u * test u := (sum_dist_mul μ (pair L O) test).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro l _
      simp only [InfoTheory.expect, mul_sum, test]
      apply sum_congr rfl
      intro y _
      rw [← dist_mul_condDist hμ O L l y]
      ring

/-- Squared Euclidean distance between two real vectors indexed by Y. -/
def rowSq (p q : Y → ℝ) : ℝ := ∑ y, (p y - q y)^2

/-- One summand of T: the realized output is y, its reference row is q,
and the unconditioned row given the label is p. -/
def labelQuadratic (p q : Y → ℝ) (y : Y) : ℝ :=
  2 * ((p y - q y) - InfoTheory.expect q (fun v => p v - q v)) - rowSq p q

/-- The displayed statistic agrees with its centered-indicator form in the paper. -/
theorem labelQuadratic_eq_indicator [DecidableEq Y] (p q : Y → ℝ) (y : Y) :
    labelQuadratic p q y = 2 * (∑ v, (p v - q v) * ((if y = v then 1 else 0) - q v)) - rowSq p q := by
  classical
  simp [labelQuadratic, InfoTheory.expect, mul_sub, mul_ite, sum_sub_distrib]

/-- Evaluating T_t under another conditional row replaces the centered
indicator by the difference between that row and q. -/
private theorem row_expect {r : Y → ℝ} (hr : IsPMF r) (p q : Y → ℝ) :
    InfoTheory.expect r (labelQuadratic p q) =
      2 * (∑ y, (p y-q y)*(r y-q y)) - rowSq p q := by
  unfold labelQuadratic
  rw [expect_sub, expect_const_mul, expect_sub, expect_const hr, expect_const hr]
  simp only [InfoTheory.expect, mul_sub, sum_sub_distrib]

theorem labelQuadratic_mean {p : Y → ℝ} (hp : IsPMF p) (q : Y → ℝ) :
    InfoTheory.expect p (labelQuadratic p q) = rowSq p q := by
  rw [row_expect hp]
  change 2 * (∑ y, (p y-q y)*(p y-q y)) - (∑ y, (p y-q y)^2) = _
  simp only [← sq, rowSq]
  ring

theorem labelQuadratic_mean_le {r : Y → ℝ} (hr : IsPMF r) (p q : Y → ℝ) :
    InfoTheory.expect r (labelQuadratic p q) ≤ rowSq r q := by
  rw [row_expect hr]
  unfold rowSq
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_le_sum (fun y _ => by nlinarith [sq_nonneg ((p y-q y)-(r y-q y))])

/-- Even a null label, where the formal conditional law is the zero vector,
gives a summand bounded by six. -/
theorem labelQuadratic_abs_le_six {p q : Y → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y ≤ 1)
    (hq : IsPMF q) (y : Y) : |labelQuadratic p q y| ≤ 6 := by
  have hple (z : Y) : p z ≤ 1 := (single_le_sum (fun i _ => hp0 i) (mem_univ z)).trans hp1
  have habs (z : Y) : |p z - q z| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hp0 z,hq.le_one z], by linarith [hple z,hq.nonneg z]⟩
  have hmean := abs_le.mp (bounded_expect_abs hq habs)
  have hs0 : 0 ≤ rowSq p q := sum_nonneg (fun z _ => sq_nonneg _)
  have hs2 : rowSq p q ≤ 2 := by
    calc
      _ ≤ ∑ z, (p z+q z) := sum_le_sum (fun z _ => by
        nlinarith [mul_nonneg (hp0 z) (sub_nonneg.mpr (hple z)),
          mul_nonneg (hq.nonneg z) (sub_nonneg.mpr (hq.le_one z)), mul_nonneg (hp0 z) (hq.nonneg z)])
      _ ≤ 2 := by rw [sum_add_distrib, hq.sum_eq_one]; linarith
  have hy := abs_le.mp (habs y)
  dsimp [labelQuadratic]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def labelTerm (μ : Ω → ℝ) (L : Ω → Γ) (O : Ω → Fin n → Y) (Q : Fin n → Y → ℝ)
    (t : Fin n) (l : Γ) : Y → ℝ :=
  labelQuadratic (condDist μ (fun z => O z t) L l) (Q t)

def labelStatistic (μ : Ω → ℝ) (L : Ω → Γ) (O : Ω → Fin n → Y) (Q : Fin n → Y → ℝ)
    (z : Ω) : ℝ := ∑ t, labelTerm μ L O Q t (L z) (O z t)

omit [Fintype Γ] in
theorem labelTerm_abs {μ : Ω → ℝ} (hμ : IsPMF μ) (L : Ω → Γ) (O : Ω → Fin n → Y)
    {Q : Fin n → Y → ℝ} (hQ : ∀ t, IsPMF (Q t)) (t : Fin n) (l : Γ) (y : Y) :
    |labelTerm μ L O Q t l y| ≤ 6 := by
  apply labelQuadratic_abs_le_six (fun v => condDist_nonneg hμ _ _ _ v) _ (hQ t)
  by_cases hl : InfoTheory.dist μ L l = 0
  · simp [condDist, hl]
  · exact (condDist_isPMF hμ _ _ hl).sum_eq_one.le

theorem labelStatistic_mean {μ : Ω → ℝ} (hμ : IsPMF μ) (L : Ω → Γ) (O : Ω → Fin n → Y)
    (Q : Fin n → Y → ℝ) :
    InfoTheory.expect μ (labelStatistic μ L O Q) = labelEnergy μ L O Q := by
  unfold labelStatistic labelEnergy
  rw [expect_sum]
  apply sum_congr rfl
  intro t _
  rw [expect_label_rows hμ L (fun z => O z t) (labelTerm μ L O Q t)]
  apply sum_congr rfl
  intro l _
  by_cases hl : InfoTheory.dist μ L l = 0
  · simp [hl]
  · rw [labelTerm, labelQuadratic_mean (condDist_isPMF hμ _ _ hl)]
    rfl

theorem labelStatistic_mean_le (μ : Ω → ℝ) {ν : Ω → ℝ} (hν : IsPMF ν) (L : Ω → Γ)
    (O : Ω → Fin n → Y) (Q : Fin n → Y → ℝ) :
    InfoTheory.expect ν (labelStatistic μ L O Q) ≤ labelEnergy ν L O Q := by
  unfold labelStatistic labelEnergy
  rw [expect_sum]
  apply sum_le_sum
  intro t _
  rw [expect_label_rows hν L (fun z => O z t) (labelTerm μ L O Q t)]
  apply sum_le_sum
  intro l _
  by_cases hl : InfoTheory.dist ν L l = 0
  · simp [hl]
  · exact mul_le_mul_of_nonneg_left (labelQuadratic_mean_le (condDist_isPMF hν _ _ hl) _ _)
      (dist_nonneg hν _ _)

end
end DMMAC
