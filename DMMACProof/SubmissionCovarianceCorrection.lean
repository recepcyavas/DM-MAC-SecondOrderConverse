import DMMACProof.SubmissionGaussianComparison
import DMMACProof.Achievability
import DMMACProof.GaussianSumCoefficient

/-! The covariance correction in Proposition 2. -/
namespace DMMAC.Submission
open Finset hiding expect
open InfoTheory Set
open scoped NNReal
noncomputable section

private theorem expect_eq_support {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : IsPMF p)
    (f g : Ω → ℝ) (h : ∀ x, 0 < p x → f x = g x) : expect p f = expect p g := by
  apply sum_congr rfl
  intro x _
  rcases (hp.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · rw [h x hx]

/-- A two-dimensional random vector with a constant weighted sum varies along
the line spanned by (a, -(1-a)). The variance factor includes both centering and scaling. -/
theorem covariance_of_constant_weight {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : IsPMF p)
    (f : Ω → Fin 2 → ℝ) (a C : ℝ) (ha : 0 < a)
    (hf : ∀ x, 0 < p x → (1-a)*f x 0 + a*f x 1 = C) :
    ∃ c : ℝ≥0, finiteCovariance p f = transverseCovariance a c := by
  let m (i : Fin 2) := expect p (fun x => f x i)
  let t (x : Ω) := (f x 0-m 0)/a
  have hm : (1-a)*m 0 + a*m 1 = C := by
    have h := expect_eq_support p hp (fun x => (1-a)*f x 0 + a*f x 1) (fun _ => C) hf
    simpa [expect_add,expect_const_mul,expect_const hp,m] using h
  have hc (x : Ω) (hx : 0 < p x) (i : Fin 2) : f x i - m i = t x * transverse a i := by
    fin_cases i
    · change f x 0-m 0 = (f x 0-m 0)/a*a
      field_simp
    · change f x 1-m 1 = (f x 0-m 0)/a*(-(1-a))
      field_simp
      linarith only [hf x hx,hm]
  let c := expect p (fun x => (t x)^2)
  refine ⟨⟨c,expect_nonneg hp.nonneg (fun x => sq_nonneg _)⟩,?_⟩
  ext i j
  change expect p (fun x => f x i*f x j) - m i*m j = c * transverse a i * transverse a j
  calc
    _ = expect p (fun x => (f x i-m i)*(f x j-m j)) := by
      have he (x : Ω) : (f x i-m i)*(f x j-m j) =
          f x i*f x j - m i*f x j - m j*f x i + m i*m j := by ring
      simp_rw [he]
      rw [expect_add,expect_sub,expect_sub,expect_const_mul,expect_const_mul,expect_const hp]
      change _ = _ - m i*m j - m j*m i + m i*m j
      ring
    _ = expect p (fun x => (transverse a i * transverse a j) * (t x)^2) := by
      apply expect_eq_support p hp
      intro x hx
      rw [hc x hx i,hc x hx j]
      ring
    _ = _ := by rw [expect_const_mul]; dsimp only [c]; ring

/-- The abstract comparison, including the two equality cases and arbitrary singular V. -/
theorem compareGaussianCoefficients {V T : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.PosSemidef)
    (α : Ioc (0:ℝ) 1) (ε : Ioo (0:ℝ) 1) (c : ℝ≥0) (he : T = V + transverseCovariance α.1 c) :
    gaussianCoefficient T ε α ≤ gaussianCoefficient V ε α ∧
    (gaussianCoefficient T ε α = gaussianCoefficient V ε α ↔ α.1 = 1 ∨ T = V) := by
  have hPSD : (transverseCovariance α.1 c).PosSemidef := by
    let u : Fin 2 → ℝ := transverse α.1
    have hv : (Matrix.vecMulVec u u).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star u
    have hid : transverseCovariance α.1 c = (c:ℝ) • Matrix.vecMulVec u u := by
      ext i j
      change (c:ℝ)*u i*u j = (c:ℝ)*(u i*u j)
      ring
    exact hid ▸ hv.smul c.2
  have hT : T.PosSemidef := he ▸ hV.add hPSD
  by_cases hz : T = V
  · simp [hz]
  by_cases ha : α.1 = 1
  · have hdiag : T 1 1 = V 1 1 := by simp [he,transverseCovariance,transverse,ha]
    have hc : gaussianCoefficient T ε α = gaussianCoefficient V ε α := by
      rw [gaussianCoefficient_eq_sum T hT ε α ha, gaussianCoefficient_eq_sum V hV ε α ha,hdiag]
    exact ⟨hc.le,iff_of_true hc (Or.inl ha)⟩
  have hc : 0 < c := by
    apply lt_of_le_of_ne (show (0 : ℝ≥0) ≤ c from bot_le)
    intro eq
    apply hz
    ext i j
    simp [he, ← eq, transverseCovariance, Matrix.add_apply]
  have hs := transverse_strict V T hV hT α (lt_of_le_of_ne α.2.2 ha) ε c hc he
  exact ⟨hs.le,⟨fun h => (hs.ne h).elim,fun h => (h.elim ha hz).elim⟩⟩

end
end DMMAC.Submission

