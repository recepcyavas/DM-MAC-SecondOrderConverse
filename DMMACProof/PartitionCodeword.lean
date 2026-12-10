import DMMACProof.RetainedLetters
import DMMACProof.Dispersion
import DMMACProof.PartitionCells
import DMMACProof.RowInverse
import DMMACProof.CenteredLabel

/-! The actual one-user scores and centered indicator vectors in (83)–(84). -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section
open Classical

variable {Ω X : Type*} [Fintype X] {n : ℕ}

private theorem avg_le_abs {T : Type*} [Fintype T] {p : T → ℝ} (hp : IsPMF p)
    (f : T → ℝ) {D : ℝ} (h : ∀ t, |f t| ≤ D) : |expect p f| ≤ D := by
  apply abs_le.2
  constructor
  · rw [← expect_const hp (-D)]
    exact expect_mono hp.nonneg fun t => (abs_le.mp (h t)).1
  · rw [← expect_const hp D]
    exact expect_mono hp.nonneg fun t => (abs_le.mp (h t)).2

/-- The t-th cell distribution of the codeword symbol. -/
def cellSymbolPMF (D : Finset Ω) (word : Ω → Fin n → X) (t : Fin n) (x : X) : ℝ :=
  cellAvg D (fun m => if word m t = x then 1 else 0)

theorem cellSymbolPMF_isPMF {D : Finset Ω} (hD : D.Nonempty) (word : Ω → Fin n → X) (t : Fin n) :
    IsPMF (cellSymbolPMF D word t) := by
  classical
  refine ⟨fun x => div_nonneg (sum_nonneg fun m _ => by split_ifs <;> norm_num) (by positivity), ?_⟩
  unfold cellSymbolPMF cellAvg
  rw [← sum_div, sum_comm]
  simp [hD.card_pos.ne']

private theorem norm_indicator_sub {word : Ω → Fin n → X} {p : Fin n → X → ℝ}
    (hp : ∀ t, IsPMF (p t)) (m : Ω) :
    ‖centeredIndicatorStack word p m‖^2 ≤ 2*(n:ℝ) := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  calc _ ≤ ∑ _t : Fin n, (2:ℝ) := by
          apply sum_le_sum
          intro t _
          have hd : IsPMF (fun a : X => if word m t = a then 1 else 0) := by
            exact ⟨fun a => by split_ifs <;> norm_num,by simp⟩
          exact pmfShiftSq_le_two hd (hp t)
       _ = _ := by simp [mul_comm]

theorem codeVector_norm_sq_le (word : Ω → Fin n → X) {p : Fin n → X → ℝ}
    (hp : ∀ t, IsPMF (p t)) (m : Ω) : ‖centeredIndicatorStack word p m‖^2 ≤ 2*(n:ℝ) :=
  norm_indicator_sub hp m

theorem centered_residual_eq (D : Finset Ω) (hD : D.Nonempty) (word : Ω → Fin n → X)
    (p : Fin n → X → ℝ) (m : Ω) :
    centeredIndicatorStack word p m - cellMean D (centeredIndicatorStack word p) =
      centeredIndicatorStack word (cellSymbolPMF D word) m := by
  classical
  ext i
  change ((if word m i.1 = i.2 then 1 else 0) - p i.1 i.2) - cellMean D (centeredIndicatorStack word p) i =
    (if word m i.1 = i.2 then 1 else 0) - cellSymbolPMF D word i.1 i.2
  rw [cellMean_apply]
  have hn : (D.card:ℝ) ≠ 0 := by exact_mod_cast hD.card_pos.ne'
  simp only [centeredIndicatorStack,WithLp.ofLp_toLp,cellSymbolPMF,cellAvg,sum_sub_distrib,
    sum_const,nsmul_eq_mul]
  field_simp
  ring

theorem codeVector_residual_sq_le (D : Finset Ω) (hD : D.Nonempty) (word : Ω → Fin n → X)
    (p : Fin n → X → ℝ) (m : Ω) :
    ‖centeredIndicatorStack word p m - cellMean D (centeredIndicatorStack word p)‖^2 ≤ 2*(n:ℝ) := by
  rw [centered_residual_eq D hD]
  exact norm_indicator_sub (cellSymbolPMF_isPMF hD word) m

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {M₁ M₂ : ℕ}

/-- Equation (83), conditioned on the first user's input at each position. -/
def codeScore₁ (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (m : A) (i : Fin 2) : ℝ :=
  ∑ t, meanGivenFirst W (rectInput₂ c B t)
    (fun z => infoDensity W (rectInput₁ c A t) (rectInput₂ c B t) z i) (c.enc₁ m.val t)

def codeScore₂ (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (m : B) (i : Fin 2) : ℝ :=
  ∑ t, meanGivenSecond W (rectInput₁ c A t)
    (fun z => infoDensity W (rectInput₁ c A t) (rectInput₂ c B t) z i) (c.enc₂ m.val t)

theorem codeScore₁_abs_le (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y)
    (c : Code X₁ X₂ Y n M₁ M₂) (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (hA : A.Nonempty) (hB : B.Nonempty) (m : A) (i : Fin 2) :
    |codeScore₁ W c A B m i| ≤ n*densityLogBound W := by
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ _t : Fin n, densityLogBound W := by
          apply sum_le_sum
          intro t _
          apply avg_le_abs (rectInput₂_isPMF c B hB t)
          intro b
          exact avg_le_abs (W.stochastic _) _ (fun y =>
            infoDensity_abs_le W hW (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t) _ i)
       _ = _ := by simp

theorem codeScore₂_abs_le (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y)
    (c : Code X₁ X₂ Y n M₁ M₂) (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (hA : A.Nonempty) (hB : B.Nonempty) (m : B) (i : Fin 2) :
    |codeScore₂ W c A B m i| ≤ n*densityLogBound W := by
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ _t : Fin n, densityLogBound W := by
          apply sum_le_sum
          intro t _
          apply avg_le_abs (rectInput₁_isPMF c A hA t)
          intro a
          exact avg_le_abs (W.stochastic _) _ (fun y =>
            infoDensity_abs_le W hW (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t) _ i)
       _ = _ := by simp

end
end DMMAC
