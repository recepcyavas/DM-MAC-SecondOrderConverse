module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The two-dimensional Gaussian orthant and the supremum in Section II-C of v6.8. -/

@[expose] public section

namespace DMMAC

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal ProbabilityTheory

/-- Upper orthant, including its boundary. Coordinate zero is user 1 and coordinate one is the sum. -/
def thresholdOrthant (b : Fin 2 → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | b 0 ≤ x 0 ∧ b 1 ≤ x 1}

theorem isClosed_thresholdOrthant (b : Fin 2 → ℝ) : IsClosed (thresholdOrthant b) := by
  exact (isClosed_le continuous_const (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 0))).inter
    (isClosed_le continuous_const (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 1)))

/-- The probability requirement on the two active thresholds, in equation (18). -/
noncomputable def gaussianFeasible (V : Matrix (Fin 2) (Fin 2) ℝ) (ε : Ioo (0 : ℝ) 1)
    (b : Fin 2 → ℝ) : Prop :=
  1 - ε.1 ≤ (multivariateGaussian 0 V).real (thresholdOrthant b)

/-- The matrix parameter of the centered Gaussian is its covariance on the PSD cone,
including singular boundary points. -/
theorem gaussianThreshold_covariance {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.PosSemidef)
    (i j : Fin 2) :
    cov[fun x : EuclideanSpace ℝ (Fin 2) => x i, fun x => x j; multivariateGaussian 0 V] = V i j :=
  covariance_eval_multivariateGaussian hV i j

def thresholdObjective (α : ℝ) (b : Fin 2 → ℝ) : ℝ :=
  (1 - α) * b 0 + α * b 1

/-- The feasible weighted threshold values in the definition of the second-order coefficient. -/
def thresholdValues (V : Matrix (Fin 2) (Fin 2) ℝ) (ε : Ioo (0 : ℝ) 1)
    (α : Ioc (0 : ℝ) 1) : Set ℝ :=
  thresholdObjective α.1 '' {b | gaussianFeasible V ε b}

/-- Equation (22). In particular this definition does not require a maximizing threshold pair. -/
noncomputable def gaussianCoefficient (V : Matrix (Fin 2) (Fin 2) ℝ) (ε : Ioo (0 : ℝ) 1)
    (α : Ioc (0 : ℝ) 1) : ℝ :=
  sSup (thresholdValues V ε α)

private theorem exists_large_ball (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    {d : ℝ} (hd : d < 1) : ∃ r : ℕ, d < μ.real (Metric.closedBall 0 (r : ℝ)) := by
  have hm : Monotone (fun n : ℕ => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n : ℝ)) :=
    fun _ _ h => Metric.closedBall_subset_closedBall (by exact_mod_cast h)
  have ht : Tendsto (fun n : ℕ => μ (Metric.closedBall 0 (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Metric.iUnion_closedBall_nat, measure_univ] using
      (tendsto_measure_iUnion_atTop (μ := μ) hm)
  have ht' : Tendsto (fun n : ℕ => μ.real (Metric.closedBall 0 (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.toReal_one, Measure.real] using
      ((ENNReal.tendsto_toReal (a := 1) (by simp)).comp ht)
  exact (ht'.eventually (lt_mem_nhds hd)).exists

private theorem coord_abs_le_of_mem_ball {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (h : x ∈ Metric.closedBall 0 r) (i : Fin 2) : |x i| ≤ r := by
  have hnorm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall] using h
  exact (show |x i| ≤ ‖x‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i).trans hnorm

theorem exists_gaussianFeasible (V : Matrix (Fin 2) (Fin 2) ℝ) (ε : Ioo (0 : ℝ) 1) :
    ∃ b, gaussianFeasible V ε b := by
  let μ := multivariateGaussian 0 V
  obtain ⟨r, hr⟩ := exists_large_ball μ (show 1 - ε.1 < 1 by linarith [ε.2.1])
  refine ⟨fun _ => -(r : ℝ), hr.le.trans (measureReal_mono ?_)⟩
  intro x hx
  exact ⟨(abs_le.mp (coord_abs_le_of_mem_ball hx 0)).1, (abs_le.mp (coord_abs_le_of_mem_ball hx 1)).1⟩

/-- Both coordinates admit a common upper bound for each fixed tolerance below one. -/
theorem gaussianFeasible_bdd_coords (V : Matrix (Fin 2) (Fin 2) ℝ) (ε : Ioo (0 : ℝ) 1) :
    ∃ r : ℝ, ∀ b, gaussianFeasible V ε b → b 0 ≤ r ∧ b 1 ≤ r := by
  let μ := multivariateGaussian 0 V
  obtain ⟨r, hr⟩ := exists_large_ball μ ε.2.2
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
  have hcompl : μ.real Sᶜ < 1 - ε.1 := by
    rw [measureReal_compl Metric.isClosed_closedBall.measurableSet, probReal_univ]
    linarith
  refine ⟨r, fun b hb => ?_⟩
  obtain ⟨x, hx, hxS⟩ : (thresholdOrthant b ∩ S).Nonempty := by
    by_contra hn
    have hsub : thresholdOrthant b ⊆ Sᶜ :=
      fun y hy hS => hn ⟨y, hy, hS⟩
    exact (not_lt_of_ge (hb.trans (measureReal_mono hsub))) hcompl
  exact ⟨hx.1.trans ((le_abs_self _).trans (coord_abs_le_of_mem_ball hxS 0)),
    hx.2.trans ((le_abs_self _).trans (coord_abs_le_of_mem_ball hxS 1))⟩

theorem thresholdValues_nonempty (V : Matrix (Fin 2) (Fin 2) ℝ) (ε : Ioo (0 : ℝ) 1)
    (α : Ioc (0 : ℝ) 1) : (thresholdValues V ε α).Nonempty := by
  obtain ⟨b, hb⟩ := exists_gaussianFeasible V ε
  exact ⟨_, b, hb, rfl⟩

theorem thresholdValues_bddAbove (V : Matrix (Fin 2) (Fin 2) ℝ) (ε : Ioo (0 : ℝ) 1)
    (α : Ioc (0 : ℝ) 1) : BddAbove (thresholdValues V ε α) := by
  obtain ⟨r, hr⟩ := gaussianFeasible_bdd_coords V ε
  refine ⟨r, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨h0, h1⟩ := hr b hb
  calc
    thresholdObjective α.1 b ≤ (1 - α.1) * r + α.1 * r :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr α.2.2))
        (mul_le_mul_of_nonneg_left h1 α.2.1.le)
    _ = r := by ring

theorem gaussianCoefficient_isLUB (V : Matrix (Fin 2) (Fin 2) ℝ) (ε : Ioo (0 : ℝ) 1)
    (α : Ioc (0 : ℝ) 1) : IsLUB (thresholdValues V ε α) (gaussianCoefficient V ε α) :=
  isLUB_csSup (thresholdValues_nonempty V ε α) (thresholdValues_bddAbove V ε α)

/-- At zero covariance all mass is at the origin; both threshold endpoints are included. -/
theorem gaussianFeasible_zero_iff (ε : Ioo (0 : ℝ) 1) (b : Fin 2 → ℝ) :
    gaussianFeasible 0 ε b ↔ b 0 ≤ 0 ∧ b 1 ≤ 0 := by
  have hμ : multivariateGaussian 0 (0 : Matrix (Fin 2) (Fin 2) ℝ) =
      Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) := by
    simp [multivariateGaussian]
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ thresholdOrthant b ↔ b 0 ≤ 0 ∧ b 1 ≤ 0 := Iff.rfl
  rw [gaussianFeasible, hμ, Measure.real, Measure.dirac_apply' _ (isClosed_thresholdOrthant b).measurableSet]
  by_cases h : b 0 ≤ 0 ∧ b 1 ≤ 0
  · simp [Set.indicator_of_mem (hzero.2 h), h, ε.2.1.le]
  · simp [Set.indicator_of_notMem (fun h' => h (hzero.1 h')), h, ε.2.2]

theorem gaussianCoefficient_zero (ε : Ioo (0 : ℝ) 1) (α : Ioc (0 : ℝ) 1) :
    gaussianCoefficient 0 ε α = 0 := by
  have hzero : IsGreatest (thresholdValues 0 ε α) 0 := by
    constructor
    · refine ⟨fun _ => 0, (gaussianFeasible_zero_iff _ _).2 ⟨le_rfl, le_rfl⟩, ?_⟩
      simp [thresholdObjective]
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨h₀, h₁⟩ := (gaussianFeasible_zero_iff _ _).1 hb
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr α.2.2) h₀)
        (mul_nonpos_of_nonneg_of_nonpos α.2.1.le h₁)
  exact hzero.csSup_eq

end DMMAC
