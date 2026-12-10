import DMMACProof.RetainedObservation
import DMMACProof.InformationDensity

/-! Per-position input marginals and information densities of the retained code. -/
namespace DMMAC
open InfoTheory Finset
open scoped BigOperators
noncomputable section
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

def rectInput₁ (c : Code X₁ X₂ Y n M₁ M₂) (A : Finset (Fin M₁)) (t : Fin n) : X₁ → ℝ :=
  InfoTheory.dist (uniformPMF A) (fun i : A => c.enc₁ i.val t)

def rectInput₂ (c : Code X₁ X₂ Y n M₁ M₂) (B : Finset (Fin M₂)) (t : Fin n) : X₂ → ℝ :=
  InfoTheory.dist (uniformPMF B) (fun j : B => c.enc₂ j.val t)

omit [Fintype X₂] [Fintype Y] [Nonempty X₁] [Nonempty X₂] [Nonempty Y] in
theorem rectInput₁_isPMF (c : Code X₁ X₂ Y n M₁ M₂) (A : Finset (Fin M₁))
    (hA : A.Nonempty) (t : Fin n) : IsPMF (rectInput₁ c A t) := by
  let : Nonempty A := hA.coe_sort
  exact uniformPMF_isPMF.dist _

omit [Fintype X₁] [Fintype Y] [Nonempty X₁] [Nonempty X₂] [Nonempty Y] in
theorem rectInput₂_isPMF (c : Code X₁ X₂ Y n M₁ M₂) (B : Finset (Fin M₂))
    (hB : B.Nonempty) (t : Fin n) : IsPMF (rectInput₂ c B t) := by
  let : Nonempty B := hB.coe_sort
  exact uniformPMF_isPMF.dist _

def rectDensity (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (t : Fin n)
    (z : RectangleObservation A B Y n) (j : Fin 2) : ℝ :=
  infoDensity W (rectInput₁ c A t) (rectInput₂ c B t)
    ((c.enc₁ z.1.1.val t, c.enc₂ z.1.2.val t), z.2 t) j

def rectDensitySum (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (j : Fin 2)
    (z : RectangleObservation A B Y n) : ℝ := ∑ t, rectDensity W c A B t z j

def rectWeightedDensitySum (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (α : ℝ)
    (z : RectangleObservation A B Y n) : ℝ :=
  ∑ t, ((1-α)*rectDensity W c A B t z 0 + α*rectDensity W c A B t z 1)

def channelMin (W : Channel X₁ X₂ Y) : ℝ :=
  (univ : Finset ((X₁ × X₂) × Y)).inf' univ_nonempty (fun z => W.transition z.1 z.2)

theorem channelMin_le (W : Channel X₁ X₂ Y) (x : X₁ × X₂) (y : Y) :
    channelMin W ≤ W.transition x y := Finset.inf'_le _ (mem_univ (x,y))

theorem channelMin_pos (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y) :
    0 < channelMin W := (Finset.lt_inf'_iff univ_nonempty).2 (fun z _ => hW z.1 z.2)

def densityLogBound (W : Channel X₁ X₂ Y) : ℝ := Real.log (1 / channelMin W)

theorem channelMin_le_one (W : Channel X₁ X₂ Y) : channelMin W ≤ 1 := by
  let x : X₁ × X₂ := Classical.choice inferInstance
  let y : Y := Classical.choice inferInstance
  exact (channelMin_le W x y).trans ((W.stochastic x).le_one y)

theorem densityLogBound_nonneg (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y) :
    0 ≤ densityLogBound W := Real.log_nonneg ((le_div_iff₀ (channelMin_pos W hW)).2
      (by simpa using channelMin_le_one W))

private theorem min_le_average {I : Type*} [Fintype I] (p w : I → ℝ) (hp : IsPMF p)
    {a : ℝ} (h : ∀ i, a ≤ w i) : a ≤ ∑ i, p i * w i := by
  calc
    a = (∑ i, p i) * a := by rw [hp.sum_eq_one, one_mul]
    _ ≤ _ := by rw [sum_mul]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.nonneg i)

theorem min_le_outputLaw (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) (y : Y) : channelMin W ≤ outputLaw W p₁ p₂ y :=
  min_le_average _ _ (h₁.prodDist h₂) (fun x => channelMin_le W x y)

theorem min_le_outputGivenSecond (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ}
    (h₁ : IsPMF p₁) (x₂ : X₂) (y : Y) : channelMin W ≤ outputGivenSecond W p₁ x₂ y :=
  min_le_average _ _ h₁ (fun a => channelMin_le W (a,x₂) y)

theorem positive_outputLaw (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y)
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂) (y : Y) :
    0 < outputLaw W p₁ p₂ y := (channelMin_pos W hW).trans_le (min_le_outputLaw W hp₁ hp₂ y)

theorem positive_outputGivenSecond (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y)
    {p₁ : X₁ → ℝ} (hp₁ : IsPMF p₁) (x₂ : X₂) (y : Y) :
    0 < outputGivenSecond W p₁ x₂ y := (channelMin_pos W hW).trans_le (min_le_outputGivenSecond W hp₁ x₂ y)

/-- Uniform over all input marginals, including unused input symbols. -/
theorem infoDensity_abs_le (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y)
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂)
    (z : (X₁ × X₂) × Y) (k : Fin 2) : |infoDensity W p₁ p₂ z k| ≤ densityLogBound W := by
  have hmin := channelMin_pos W hW
  have aux {a b : ℝ} (ha : channelMin W ≤ a) (ha' : a ≤ 1)
      (hb : channelMin W ≤ b) (hb' : b ≤ 1) : |Real.log (a/b)| ≤ densityLogBound W := by
    have ha0 := hmin.trans_le ha
    have hb0 := hmin.trans_le hb
    rw [densityLogBound, one_div, Real.log_inv, Real.log_div ha0.ne' hb0.ne']
    have hla := Real.log_le_log hmin ha
    have hlb := Real.log_le_log hmin hb
    have hla' := Real.log_nonpos ha0.le ha'
    have hlb' := Real.log_nonpos hb0.le hb'
    exact abs_le.2 ⟨by linarith, by linarith⟩
  fin_cases k
  · exact aux (channelMin_le W _ _) ((W.stochastic _).le_one _) (min_le_outputGivenSecond W h₁ _ _)
      ((outputGivenSecond_isChannel W h₁ _).le_one _)
  · exact aux (channelMin_le W _ _) ((W.stochastic _).le_one _) (min_le_outputLaw W h₁ h₂ _)
      ((outputLaw_isPMF W h₁ h₂).le_one _)

end
end DMMAC
