import DMMACProof.CoordinateSelection
import DMMACProof.BlockMatrices

/-! Appendix B, equations (274)--(275), and the block estimate of Lemma 5. -/
namespace DMMAC
open Finset MeasureTheory ProbabilityTheory InfoTheory
open scoped BigOperators
noncomputable section
universe u

/-- Scalar external input: the off-diagonal MGF estimate in the proof of
Vershynin, *High-Dimensional Probability*, second edition, Theorem 6.2.2,
Step 2. Bounded centered variables have uniformly bounded subgaussian norm.
The premise only requires nonnegative parameters. -/
def ScalarHansonWrightMGF : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (n : ℕ) (Ω : Type u) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Fin n → Ω → ℝ),
    (∀ t, Measurable (x t)) → iIndepFun x μ → (∀ t, ∫ ω, x t ω ∂μ = 0) →
    (∀ᵐ ω ∂μ, ∀ t, |x t ω| ≤ 1) →
    ∀ (Q : Matrix (Fin n) (Fin n) ℝ), Q.IsSymm → (∀ t, Q t t = 0) →
    ∀ s : ℝ, 0 ≤ s → s * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ ≤ a →
      ∫ ω, Real.exp (s * coordinateForm Q (fun t => x t ω)) ∂μ ≤
        Real.exp (b * s^2 * quadFrobSq Q)

private theorem exp_quad_integrable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (x : I → Ω → ℝ)
    (hx : ∀ i, Measurable (x i)) (hb : ∀ᵐ ω ∂μ, ∀ i, |x i ω| ≤ 1)
    (Q : Matrix I I ℝ) (s : ℝ) :
    Integrable (fun ω => Real.exp (s * coordinateForm Q (fun i => x i ω))) μ := by
  apply Integrable.of_bound (by unfold coordinateForm; fun_prop) (Real.exp (|s| * ∑ i, ∑ j, |Q i j|))
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold coordinateForm
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,abs_mul]
  simpa using mul_le_mul_of_nonneg_left
    (mul_le_mul (hω i) (hω j) (abs_nonneg _) zero_le_one) (abs_nonneg (Q i j))

/-- Jensen's inequality over the independent selectors, equation (275) before
integrating the random input. The argument is valid for either sign of τ. -/
theorem block_exp_coordinate_selection {D : Type*} [Fintype D] [Nonempty D] {n : ℕ}
    (Q : Matrix (Fin n × D) (Fin n × D) ℝ) (hz : ∀ t i j, Q (t,i) (t,j) = 0)
    (x : Fin n × D → ℝ) (τ : ℝ) :
    Real.exp (τ * coordinateForm Q x) ≤ ∑ k, selectorLaw D n k *
      Real.exp (((Fintype.card D : ℝ)^2 * τ) * coordinateForm (pickMatrix Q k) (fun t => x (t,k t))) := by
  classical
  have hw : IsPMF (selectorLaw D n) := selectorLaw_isPMF
  let f (k : Fin n → D) := ((Fintype.card D : ℝ)^2 * τ) * coordinateForm (pickMatrix Q k) (fun t => x (t,k t))
  have h := convexOn_exp.map_sum_le (t := univ) (fun k _ => hw.1 k) hw.2
    (p := f) (fun _ _ => Set.mem_univ _)
  calc
    _ = Real.exp (∑ k, selectorLaw D n k * f k) := by
      congr 1
      rw [block_coordinate_selection Q hz, Finset.mul_sum, Finset.mul_sum]
      apply sum_congr rfl
      intro k _
      dsimp only [f,pickMatrix]
      ring
    _ ≤ _ := h

set_option maxHeartbeats 600000 in
/-- Lemma 5 (93). The only concentration input is the scalar independent-coordinate
estimate. The coordinates within each block may be arbitrarily dependent. -/
theorem block_hansonWright_mgf (D : Type*) [Fintype D] [Nonempty D] [DecidableEq D]
    (source : ScalarHansonWrightMGF.{u}) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (n : ℕ) (Ω : Type u) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin n → Ω → D → ℝ),
      (∀ t, Measurable (X t)) → iIndepFun X μ → (∀ t i, ∫ ω, X t ω i ∂μ = 0) →
      (∀ᵐ ω ∂μ, ∀ t i, |X t ω i| ≤ 1) →
      ∀ (Q : Matrix (Fin n × D) (Fin n × D) ℝ), Q.IsSymm →
        (∀ t i j, Q (t,i) (t,j) = 0) → ∀ τ : ℝ,
        |τ| * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ ≤ a →
        ∫ ω, Real.exp (τ * coordinateForm Q (fun p => X p.1 ω p.2)) ∂μ ≤
          Real.exp (b * τ^2 * quadFrobSq Q) := by
  obtain ⟨A,B,hA,hB,scalar⟩ := source
  let d : ℝ := Fintype.card D
  have hd : 0 < d := by unfold d; exact_mod_cast Fintype.card_pos
  refine ⟨A/d^2, B*d^4, by positivity, by positivity, ?_⟩
  intro n Ω _ μ _ X hx hind hzero hb Q hQ hz τ hτ
  classical
  let w := selectorLaw D n
  let s := d^2 * τ
  let z (k : Fin n → D) (t : Fin n) (ω : Ω) := X t ω (k t)
  let F (k : Fin n → D) (ω : Ω) := Real.exp (s * coordinateForm (pickMatrix Q k) (fun t => z k t ω))
  have hw : IsPMF w := selectorLaw_isPMF
  have hzm (k : Fin n → D) (t : Fin n) : Measurable (z k t) :=
    (measurable_pi_apply (k t)).comp (hx t)
  have hzb (k : Fin n → D) : ∀ᵐ ω ∂μ, ∀ t, |z k t ω| ≤ 1 := by
    filter_upwards [hb] with ω hω using fun t => hω t (k t)
  have hI (k : Fin n → D) : Integrable (F k) μ :=
    exp_quad_integrable μ _ (hzm k) (hzb k) _ _
  have hsumI (k : Fin n → D) : Integrable (fun ω => w k * F k ω) μ :=
    (hI k).const_mul _
  have hJ (ω : Ω) : Real.exp (τ * coordinateForm Q (fun p => X p.1 ω p.2)) ≤ ∑ k, w k * F k ω :=
    block_exp_coordinate_selection Q hz (fun p => X p.1 ω p.2) τ
  have hscalar (k : Fin n → D) : ∫ ω, F k ω ∂μ ≤ Real.exp ((B*d^4) * τ^2 * quadFrobSq Q) := by
    have hindk : iIndepFun (z k) μ :=
      hind.comp (fun t v => v (k t)) (fun t => measurable_pi_apply _)
    have hsk : |s| * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (pickMatrix Q k)‖ ≤ A := by
      calc
        _ ≤ |s| * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ :=
          mul_le_mul_of_nonneg_left (pickMatrix_opNorm_le Q k) (abs_nonneg _)
        _ = (|τ| * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖) * d^2 := by
          simp only [s, abs_mul, abs_of_nonneg (sq_nonneg d)]; ring
        _ ≤ A := (le_div_iff₀ (sq_pos_of_pos hd)).mp hτ
    have applyScalar := scalar n Ω μ (z k) (hzm k) hindk (fun t => hzero t (k t)) (hzb k)
    have signed : ∫ ω, F k ω ∂μ ≤ Real.exp (B * s^2 * quadFrobSq (pickMatrix Q k)) := by
      by_cases hs : 0 ≤ s
      · rw [abs_of_nonneg hs] at hsk
        exact applyScalar _ (pickMatrix_symm hQ k) (pickMatrix_zero_diag hz k) s hs hsk
      · have hneg : s < 0 := lt_of_not_ge hs
        rw [abs_of_neg hneg] at hsk
        have negh := applyScalar (-(pickMatrix Q k)) (pickMatrix_symm hQ k).neg
          (fun t => by simp [pickMatrix_zero_diag hz k t]) (-s) (by linarith)
          (by simpa only [map_neg,norm_neg] using hsk)
        have formNeg (x : Fin n → ℝ) : coordinateForm (-(pickMatrix Q k)) x =
            -coordinateForm (pickMatrix Q k) x := by simp [coordinateForm,←sum_neg_distrib]
        have frobNeg : quadFrobSq (-(pickMatrix Q k)) = quadFrobSq (pickMatrix Q k) := by
          simp [quadFrobSq]
        simpa only [F,formNeg,neg_mul_neg,neg_sq,frobNeg] using negh
    apply signed.trans
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ B * s^2 * quadFrobSq Q :=
        mul_le_mul_of_nonneg_left (pickMatrix_frobSq_le Q k) (by positivity)
      _ = _ := by dsimp [s]; ring
  have hwhole : Integrable (fun ω => Real.exp (τ * coordinateForm Q (fun p => X p.1 ω p.2))) μ := by
    have hcoord (p : Fin n × D) : Measurable (fun ω => X p.1 ω p.2) :=
      (measurable_pi_apply p.2).comp (hx p.1)
    have hcoordB : ∀ᵐ ω ∂μ, ∀ p : Fin n × D, |X p.1 ω p.2| ≤ 1 := by
      filter_upwards [hb] with ω hω using fun p => hω p.1 p.2
    exact exp_quad_integrable μ (fun (p : Fin n × D) ω => X p.1 ω p.2) hcoord hcoordB Q τ
  calc
    _ ≤ ∫ ω, ∑ k, w k * F k ω ∂μ :=
      integral_mono hwhole (integrable_finsetSum _ fun k _ => hsumI k) hJ
    _ = ∑ k, w k * ∫ ω, F k ω ∂μ := by
      rw [integral_finsetSum _ fun k _ => hsumI k]
      simp_rw [integral_const_mul]
    _ ≤ ∑ k, w k * Real.exp ((B*d^4) * τ^2 * quadFrobSq Q) :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hscalar k) (hw.1 _)
    _ = _ := by rw [←sum_mul, hw.2, one_mul]

end
end DMMAC
