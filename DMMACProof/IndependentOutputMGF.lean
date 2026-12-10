import DMMACProof.BlockQuadraticMGF
import DMMACProof.CenteredLabel

/-! Specialization of Lemma 5 to the independent product output law. -/
namespace DMMAC
open Finset MeasureTheory ProbabilityTheory InfoTheory
open scoped BigOperators ENNReal
noncomputable section
universe u

variable {Y : Type u} [Fintype Y] {n : ℕ}

private def symbolPMF (q : Y → ℝ) (hq : IsPMF q) : PMF Y :=
  PMF.ofFintype (fun y => ENNReal.ofReal (q y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hq.nonneg y), hq.sum_eq_one, ENNReal.ofReal_one])

private def outputProductMeasure [MeasurableSpace Y] (q : Fin n → Y → ℝ) (hq : ∀ t, IsPMF (q t)) :
    Measure (Fin n → Y) := Measure.pi (fun t => (symbolPMF (q t) (hq t)).toMeasure)

private instance outputProductProbability [MeasurableSpace Y] (q : Fin n → Y → ℝ) (hq : ∀ t, IsPMF (q t)) :
    IsProbabilityMeasure (outputProductMeasure q hq) := by unfold outputProductMeasure; infer_instance

private theorem outputProductIntegral [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (q : Fin n → Y → ℝ) (hq : ∀ t, IsPMF (q t)) (f : (Fin n → Y) → ℝ) :
    ∫ y, f y ∂(outputProductMeasure q hq) = ∑ y, prodPMF q y * f y := by
  rw [integral_fintype .of_finite]
  apply sum_congr rfl
  intro y _
  rw [smul_eq_mul,measureReal_def]
  congr 1
  simp only [outputProductMeasure,Measure.pi_singleton,ENNReal.toReal_prod,prodPMF]
  apply prod_congr rfl
  intro t _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal ((hq t).nonneg _)

private def centeredOutputSymbol [DecidableEq Y] (q : Fin n → Y → ℝ) (t : Fin n) (z i : Y) : ℝ :=
  (if z = i then 1 else 0) - q t i

private theorem centeredOutputMean [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (q : Fin n → Y → ℝ) (hq : ∀ t, IsPMF (q t)) (t : Fin n) (i : Y) :
    ∫ y, centeredOutputSymbol q t (y t) i ∂(outputProductMeasure q hq) = 0 := by
  rw [outputProductIntegral, sum_prodPMF_mul_eval hq t (fun z => centeredOutputSymbol q t z i)]
  simp [centeredOutputSymbol,mul_sub,Finset.sum_sub_distrib,mul_ite,←sum_mul,(hq t).sum_eq_one]

private theorem centeredOutputBound [DecidableEq Y] (q : Fin n → Y → ℝ) (hq : ∀ t, IsPMF (q t))
    (t : Fin n) (z i : Y) : |centeredOutputSymbol q t z i| ≤ 1 := by
  have hlo := (hq t).nonneg i
  have hup := (hq t).le_one i
  apply abs_le.mpr
  by_cases he : z = i
  · simp only [centeredOutputSymbol,ite_eq_left he]
    constructor <;> linarith only [hlo,hup]
  · simp only [centeredOutputSymbol,ite_eq_right he]
    constructor <;> linarith only [hlo,hup]

private theorem centeredOutputIndependent [DecidableEq Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (q : Fin n → Y → ℝ) (hq : ∀ t, IsPMF (q t)) :
    iIndepFun (fun t (y : Fin n → Y) => centeredOutputSymbol q t (y t)) (outputProductMeasure q hq) :=
  iIndepFun_pi (X := centeredOutputSymbol q) (fun _ => Measurable.of_discrete.aemeasurable)

private theorem centeredOutputForm [DecidableEq Y] (q : Fin n → Y → ℝ)
    (Q : Matrix (Fin n × Y) (Fin n × Y) ℝ) (y : Fin n → Y) :
    coordinateForm Q (fun p => centeredOutputSymbol q p.1 (y p.1) p.2) =
      quadEval Q (centeredIndicatorStack id q y) := by
  rw [coordinateForm_eq_quadEval]
  congr 1
  ext p
  by_cases he : y p.1 = p.2 <;> simp [centeredOutputSymbol,centeredIndicatorStack,he]

/-- The finite application, for a fixed law, of an estimate valid for arbitrary blocks. -/
private theorem applyOutputBlockEstimate [DecidableEq Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    (q : Fin n → Y → ℝ) (hq : ∀ t, IsPMF (q t)) (Q : Matrix (Fin n × Y) (Fin n × Y) ℝ)
    (τ b : ℝ)
    (bound : ∀ (X : Fin n → (Fin n → Y) → Y → ℝ),
      (∀ t, Measurable (X t)) → iIndepFun X (outputProductMeasure q hq) →
      (∀ t i, ∫ y, X t y i ∂(outputProductMeasure q hq) = 0) →
      (∀ᵐ y ∂(outputProductMeasure q hq), ∀ t i, |X t y i| ≤ 1) →
      ∫ y, Real.exp (τ * coordinateForm Q (fun p => X p.1 y p.2)) ∂(outputProductMeasure q hq) ≤
        Real.exp (b * τ^2 * quadFrobSq Q)) :
    ∑ y, prodPMF q y * Real.exp (τ * quadEval Q (centeredIndicatorStack id q y)) ≤
      Real.exp (b * τ^2 * quadFrobSq Q) := by
  have h := bound (fun t y => centeredOutputSymbol q t (y t))
    (fun t => (Measurable.of_discrete (f := centeredOutputSymbol q t)).comp (measurable_pi_apply t))
    (centeredOutputIndependent q hq) (centeredOutputMean q hq)
    (Filter.Eventually.of_forall (fun y t i => centeredOutputBound q hq t (y t) i))
  simpa only [outputProductIntegral,centeredOutputForm] using h

/-- Under a product law the centered output indicators form independent *blocks*.
The constants depend only on the alphabet size and the scalar Hanson--Wright
constants. The symbol laws may vary with position and may be point masses. -/
theorem independent_output_mgf (Y : Type u) [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (source : ScalarHansonWrightMGF.{u}) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (n : ℕ) (q : Fin n → Y → ℝ), (∀ t, IsPMF (q t)) →
      ∀ (Q : Matrix (Fin n × Y) (Fin n × Y) ℝ), Q.IsSymm →
      (∀ t i j, Q (t,i) (t,j) = 0) → ∀ τ : ℝ,
      |τ| * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ ≤ a →
      ∑ y, prodPMF q y * Real.exp (τ * quadEval Q (centeredIndicatorStack id q y)) ≤
        Real.exp (b * τ^2 * quadFrobSq Q) := by
  obtain ⟨a,b,ha,hb,H⟩ := block_hansonWright_mgf Y source
  refine ⟨a,b,ha,hb,?_⟩
  intro n q hq Q hQ hz τ hτ
  let : MeasurableSpace Y := ⊤
  let : DiscreteMeasurableSpace Y := inferInstanceAs (@DiscreteMeasurableSpace Y ⊤)
  apply applyOutputBlockEstimate q hq Q τ b
  intro X hm hi hmean hbound
  exact H n (Fin n → Y) (outputProductMeasure q hq) X hm hi hmean hbound Q hQ hz τ hτ

end
end DMMAC
