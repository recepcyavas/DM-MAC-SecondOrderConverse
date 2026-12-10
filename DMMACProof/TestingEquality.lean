import DMMACProof.MaximalErrorComparison

/-! A zero-variance boundary case in the testing expansion in the Wei–Kosut proof. -/
namespace DMMAC

open InfoTheory Set
open scoped BigOperators

/-- Type-II acceptance probabilities of finite randomized tests whose acceptance
probability under the first law is at least 1−ε. -/
def testingCosts {Y : Type*} [Fintype Y] (p q : Y → ℝ) (ε : Ioo (0:ℝ) 1) : Set ℝ :=
  {x | ∃ T : Y → ℝ, (∀ y, 0 ≤ T y ∧ T y ≤ 1) ∧
    1-ε.1 ≤ (∑ y, p y * T y) ∧ (∑ y, q y * T y) = x}

/-- For identical laws, the optimal randomized test accepts with probability
1−ε. The identity holds at every blocklength, since the outcome alphabet is arbitrary. -/
theorem testingCosts_same_isLeast {Y : Type*} [Fintype Y] {p : Y → ℝ}
    (hp : IsPMF p) (ε : Ioo (0:ℝ) 1) : IsLeast (testingCosts p p ε) (1-ε.1) := by
  have h : (∑ y, p y * (1-ε.1)) = 1-ε.1 := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  refine ⟨⟨fun _ => 1-ε.1, fun _ => ⟨sub_nonneg.mpr ε.2.2.le, by linarith [ε.2.1]⟩, h.ge, h⟩, ?_⟩
  rintro _ ⟨T,_,hpower,rfl⟩
  exact hpower

/-- Strict positivity of a channel does not imply positive divergence variance.
A singleton alphabet already gives a positive channel whose likelihood ratio is one. -/
theorem exists_positive_zero_noiseVariance :
    ∃ (W : Channel Unit Unit Unit) (p₁ p₂ : Unit → ℝ),
      (∀ x y, 0 < W.transition x y) ∧ IsPMF p₁ ∧ IsPMF p₂ ∧ noiseSumVariance W p₁ p₂ = 0 := by
  let W : Channel Unit Unit Unit :=
    ⟨fun _ _ => 1, fun _ => ⟨fun _ => zero_le_one, by simp⟩⟩
  let p : Unit → ℝ := fun _ => 1
  have hp : IsPMF p := ⟨fun _ => zero_le_one, by simp [p]⟩
  refine ⟨W,p,p,fun _ _ => zero_lt_one,hp,hp,?_⟩
  simp [noiseSumVariance,W,p,infoDensity,outputLaw,outDist,prodDist]

end DMMAC
