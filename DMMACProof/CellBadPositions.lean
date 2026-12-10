import DMMACProof.ShiftedBadPositions
import DMMACProof.OutputMeanEnergy

/-! Equation (114) from the two mean-energy bounds of Lemma 4. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

private theorem cell_shift_energy {M X : Type*} [Fintype X] {n : ℕ}
    (J : Finset M) (hJ : J.Nonempty) (x : M → Fin n → X) (p : Fin n → X → ℝ) :
    (∑ t, (pmfL2Distance (cellSymbolPMF J x t) (p t))^2) =
      ‖cellMean J (centeredIndicatorStack x p)‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  unfold pmfL2Distance
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  apply sum_congr rfl
  intro a _
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin n × X) => v (t,a))
    (centered_residual_eq J hJ x p hJ.choose)
  change ((if x hJ.choose t = a then (1:ℝ) else 0)-p t a) -
      (cellMean J (centeredIndicatorStack x p)).ofLp (t,a) =
      (if x hJ.choose t = a then 1 else 0)-cellSymbolPMF J x t a at h
  congr 1
  linarith only [h]

private theorem pmfL2Distance_triangle {X : Type*} [Fintype X] (p q r : X → ℝ) :
    pmfL2Distance p r ≤ pmfL2Distance p q + pmfL2Distance q r := by
  simp only [pmfL2Distance_eq_dist]
  exact dist_triangle _ _ _

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

def cellBadPositions {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
    (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) (r : ℝ) : Finset (Fin n) :=
  univ.filter fun t =>
    r < pmfL2Distance (cellSymbolPMF J (fun i => c.enc₁ i.val) t) s₁ ∨
    r < pmfL2Distance (cellSymbolPMF K (fun i => c.enc₂ i.val) t) s₂

/-- Original bad positions and the deviations of the cell distributions from the original marginals. -/
theorem cellBadPositions_bound (c : Code X₁ X₂ Y n M₁ M₂)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
    (J : Finset A) (K : Finset B) (hJ : J.Nonempty) (hK : K.Nonempty)
    (p : X₁ → ℝ) (q : X₂ → ℝ) {r : ℝ} (hr : 0 < r) :
    let U := cellMean J (centeredIndicatorStack (fun i => c.enc₁ i.val) (rectInput₁ c A))
    let V := cellMean K (centeredIndicatorStack (fun i => c.enc₂ i.val) (rectInput₂ c B))
    ((cellBadPositions c J K p q r).card:ℝ) ≤
      ((badPositions p q (rectInput₁ c A) (rectInput₂ c B) (r/2)).card:ℝ) +
        (4/r^2)*(‖U‖^2+‖V‖^2) := by
  intro U V
  let e₁ := fun t => pmfL2Distance (cellSymbolPMF J (fun i => c.enc₁ i.val) t) (rectInput₁ c A t)
  let e₂ := fun t => pmfL2Distance (cellSymbolPMF K (fun i => c.enc₂ i.val) t) (rectInput₂ c B t)
  let bad := badPositions p q (rectInput₁ c A) (rectInput₂ c B) (r/2)
  have h := shifted_bad_count bad r hr e₁ e₂ (cellBadPositions c J K p q r) (by
    intro t ht hp
    simp only [cellBadPositions,mem_filter,mem_univ,true_and] at ht
    have hp' : pmfL2Distance (rectInput₁ c A t) p + pmfL2Distance (rectInput₂ c B t) q ≤ r/2 := by
      simpa only [bad,badPositions,mem_filter,mem_univ,true_and,not_lt] using hp
    have h₁ : 0 ≤ pmfL2Distance (rectInput₁ c A t) p := Real.sqrt_nonneg _
    have h₂ : 0 ≤ pmfL2Distance (rectInput₂ c B t) q := Real.sqrt_nonneg _
    rcases ht with ht | ht
    · exact Or.inl (by
        have hd := pmfL2Distance_triangle (cellSymbolPMF J (fun i => c.enc₁ i.val) t) (rectInput₁ c A t) p
        change _ ≤ e₁ t + _ at hd
        linarith only [ht,hd,hp',h₂])
    · exact Or.inr (by
        have hd := pmfL2Distance_triangle (cellSymbolPMF K (fun i => c.enc₂ i.val) t) (rectInput₂ c B t) q
        change _ ≤ e₂ t + _ at hd
        linarith only [ht,hd,hp',h₁]))
  rw [sum_add_distrib,show (∑ t, (e₁ t)^2) = ‖U‖^2 from cell_shift_energy _ hJ _ _,
    show (∑ t, (e₂ t)^2) = ‖V‖^2 from cell_shift_energy _ hK _ _] at h
  exact h

end
end DMMAC
