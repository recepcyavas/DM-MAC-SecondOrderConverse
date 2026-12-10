import DMMACProof.SubmissionGenericUniqueRegularity

/-! # Positive simplex coordinates for the equality case -/
namespace DMMAC.Genericity
open InfoTheory Finset
open scoped BigOperators
open Classical
noncomputable section

variable {A I : Type*} [Fintype A] [Fintype I]

abbrev Off (i : A) := {a : A // a ≠ i}

def fullLogit (i : A) (g : Off i → ℝ) (a : A) : ℝ :=
  if h : a=i then 0 else g ⟨a,h⟩

def positiveLaw (i : A) (g : Off i → ℝ) (a : A) : ℝ :=
  Real.exp (fullLogit i g a) / ∑ b, Real.exp (fullLogit i g b)

private theorem normalizer_pos (i : A) (g : Off i → ℝ) : 0 < ∑ b, Real.exp (fullLogit i g b) :=
  (Real.exp_pos _).trans_le (single_le_sum (f := fun b => Real.exp (fullLogit i g b))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ i))

theorem positiveLaw_pos (i : A) (g : Off i → ℝ) (a : A) : 0 < positiveLaw i g a :=
  div_pos (Real.exp_pos _) (normalizer_pos i g)

theorem positiveLaw_isPMF (i : A) (g : Off i → ℝ) : IsPMF (positiveLaw i g) :=
  ⟨fun a => (positiveLaw_pos i g a).le, by
    simp only [positiveLaw,← sum_div,div_self (normalizer_pos i g).ne']⟩

theorem positiveLaw_from_pmf (i : A) {p : A → ℝ} (hp : IsPMF p) (hpos : ∀ a, 0 < p a) :
    positiveLaw i (fun a => Real.log (p a.val/p i)) = p := by
  have he (b : A) : Real.exp (fullLogit i (fun a => Real.log (p a.val/p i)) b) = p b/p i := by
    by_cases h : b=i
    · simp [fullLogit,h, (hpos i).ne']
    · simp [fullLogit,h,Real.exp_log (div_pos (hpos b) (hpos i))]
  funext a
  simp only [positiveLaw, he, ← sum_div,hp.sum_eq_one]
  field_simp [(hpos i).ne']

theorem positiveLaw_ratio (i : A) (g : Off i → ℝ) (a : A) :
    positiveLaw i g a / positiveLaw i g i = Real.exp (fullLogit i g a) := by
  unfold positiveLaw
  rw [show fullLogit i g i = 0 by simp [fullLogit],Real.exp_zero]
  field_simp [(normalizer_pos i g).ne']

theorem positiveLaw_analytic (i : A) {g : (I → ℝ) → Off i → ℝ} (z : I → ℝ)
    (ha : ∀ a, AnalyticAt ℝ (fun u => g u a) z) (a : A) :
    AnalyticAt ℝ (fun u => positiveLaw i (g u) a) z := by
  have hr (a : A) : AnalyticAt ℝ (fun u => fullLogit i (g u) a) z := by
    by_cases e : a=i
    · simp only [fullLogit,dite_eq_left e]; exact analyticAt_const
    · simp only [fullLogit,dite_eq_right e]; exact ha _
  exact (hr a).rexp'.div (univ.analyticAt_fun_sum (fun b _ => (hr b).rexp')) (normalizer_pos i _).ne'

/-- When `i` is the first-law reference symbol and `l` is the second-law
reference symbol, a positive pivot minor is a single strict linear
inequality on the logit coordinates. -/
theorem positive_minor_iff (i l : A) (hil : i ≠ l) (g : Off i → ℝ) (g' : Off l → ℝ) :
    0 < positiveLaw i g i*positiveLaw l g' l - positiveLaw i g l*positiveLaw l g' i ↔
      g ⟨l,hil.symm⟩ + g' ⟨i,hil⟩ < 0 := by
  have h₁ := positiveLaw_ratio i g l
  have h₂ := positiveLaw_ratio l g' i
  simp only [fullLogit,dite_eq_right hil.symm] at h₁
  simp only [fullLogit,dite_eq_right hil] at h₂
  rw [← Real.exp_lt_one_iff, Real.exp_add,← h₁,← h₂,div_mul_div_comm,
    div_lt_one (mul_pos (positiveLaw_pos i g i) (positiveLaw_pos l g' l))]
  exact sub_pos

variable {O : Type*} [Fintype O]

theorem inverseOdds_pos (g : O → ℝ) (y : Option O) : 0 < inverseOdds g y := by
  have hd : 0 < 1+∑ o, Real.exp (g o) := by positivity
  cases y with
  | none => exact div_pos one_pos hd
  | some o => exact div_pos (Real.exp_pos _) hd

theorem inverseOdds_isPMF (g : O → ℝ) : IsPMF (inverseOdds g) := by
  refine ⟨fun y => (inverseOdds_pos g y).le,?_⟩
  rw [Fintype.sum_option]
  simp only [inverseOdds,← sum_div,← add_div]
  exact div_self (by positivity)

end
end DMMAC.Genericity

