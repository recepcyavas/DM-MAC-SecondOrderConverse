import DMMACProof.InputCovarianceBlocks
import DMMACProof.BadCovarianceEnergy

/-! Equation (113) in the actual cell law. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

private def offEnergy {X : Type*} [Fintype X] {n : ℕ}
    (Q : Matrix (Fin n × X) (Fin n × X) ℝ) (s t : Fin n) : ℝ :=
  if s = t then 0 else quadFrobSq (timeBlock Q s t)

private theorem sum_offEnergy {X : Type*} [Fintype X] {n : ℕ}
    (Q : Matrix (Fin n × X) (Fin n × X) ℝ) :
    (∑ s, ∑ t, offEnergy Q s t) = quadFrobSq (offBlock Q) := by
  rw [quadFrobSq_blocks]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  by_cases h : s=t <;> simp [offEnergy,quadFrobSq,timeBlock,offBlock,h]

private theorem offEnergy_le {X : Type*} [Fintype X] {n : ℕ}
    (Q : Matrix (Fin n × X) (Fin n × X) ℝ) (s t : Fin n) :
    offEnergy Q s t ≤ quadFrobSq (timeBlock Q s t) := by
  by_cases h : s=t <;> simp [offEnergy,h,quadFrobSq_nonneg]

/-- One radius and one finite comparison constant for all retained cell pairs. -/
theorem cell_input_output_energy (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂)
    (hRank : outputRankCondition W p₁ p₂) (hTwo : twoUseCondition W p₁ p₂) :
    ∃ r > 0, ∃ b > 0, ∀ {n M₁ M₂ : ℕ} (c : Code X₁ X₂ Y n M₁ M₂)
      (A : Finset (Fin M₁)) (B : Finset (Fin M₂)), A.Nonempty → B.Nonempty →
    ∀ (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
      (l : P.parts × S.parts) (β : ℝ), 0 ≤ β →
      CellCovBound β l.1.val (centeredIndicatorStack (fun i : A => c.enc₁ i.val) (rectInput₁ c A)) →
      CellCovBound β l.2.val (centeredIndicatorStack (fun j : B => c.enc₂ j.val) (rectInput₂ c B)) →
      let K₁ := cellCov l.1.val (centeredIndicatorStack (fun i : A => c.enc₁ i.val) (rectInput₁ c A))
      let K₂ := cellCov l.2.val (centeredIndicatorStack (fun j : B => c.enc₂ j.val) (rectInput₂ c B))
      let bad := univ.filter fun t =>
        r < pmfL2Distance (cellSymbolPMF l.1.val (fun i => c.enc₁ i.val) t) p₁ ∨
        r < pmfL2Distance (cellSymbolPMF l.2.val (fun j => c.enc₂ j.val) t) p₂
      quadFrobSq (offBlock K₁)+quadFrobSq (offBlock K₂) ≤
        b*quadFrobSq (outputOffCov W c A B P S l) + 8*β*bad.card := by
  obtain ⟨r,hr,b,hb,H⟩ := input_residuals_le_twoUse_output_residual W h₁ h₂ hRank hTwo
  refine ⟨r,hr,b,hb,?_⟩
  intro n M₁ M₂ c A B hA hB P S l β hβ hc₁ hc₂ K₁ K₂ bad
  let F := outputOffCov W c A B P S l
  let K (s t : Fin n) := offEnergy K₁ s t+offEnergy K₂ s t
  let f (s t : Fin n) := quadFrobSq (timeBlock F s t)
  have hJ := P.nonempty_of_mem_parts l.1.property
  have hK := S.nonempty_of_mem_parts l.2.property
  have hrow (s : Fin n) : (∑ t, K s t) ≤ 4*β := by
    have h1 := cellCov_row_blocks _ hJ _ _ hβ hc₁ s
    have h2 := cellCov_row_blocks _ hK _ _ hβ hc₂ s
    calc
      _ ≤ ∑ t, (quadFrobSq (timeBlock K₁ s t)+quadFrobSq (timeBlock K₂ s t)) :=
        sum_le_sum fun t _ => add_le_add (offEnergy_le K₁ _ _) (offEnergy_le K₂ _ _)
      _ ≤ _ := by rw [sum_add_distrib]; linarith only [h1,h2]
  have hcol (t : Fin n) : (∑ s, K s t) ≤ 4*β := by
    have h1 := cellCov_column_blocks _ hJ _ _ hβ hc₁ t
    have h2 := cellCov_column_blocks _ hK _ _ hβ hc₂ t
    calc
      _ ≤ ∑ s, (quadFrobSq (timeBlock K₁ s t)+quadFrobSq (timeBlock K₂ s t)) :=
        sum_le_sum fun s _ => add_le_add (offEnergy_le K₁ _ _) (offEnergy_le K₂ _ _)
      _ ≤ _ := by rw [sum_add_distrib]; linarith only [h1,h2]
  have hK0 (s t : Fin n) : 0 ≤ K s t := by
    by_cases h : s=t <;> simp [K,offEnergy,h,add_nonneg,quadFrobSq_nonneg]
  have hgood (s t : Fin n) (hs : s ∉ bad) (ht : t ∉ bad) : K s t ≤ b*f s t := by
    by_cases hst : s=t
    · simp only [K,offEnergy,hst,↓reduceIte,add_zero]
      exact mul_nonneg hb.le (quadFrobSq_nonneg _)
    · simp only [bad,mem_filter,mem_univ,true_and,not_or,not_lt] at hs ht
      simpa only [K,f,offEnergy,hst,↓reduceIte] using
        pairCell_good_covariance W c A B hA hB P S l s t hst p₁ p₂ r b H hs.1 ht.1 hs.2 ht.2
  have h := sum_covariance_energy bad K f b (4*β) hK0 (fun _ _ => quadFrobSq_nonneg _) hb.le hrow hcol hgood
  simp only [K,sum_add_distrib,sum_offEnergy,f,← quadFrobSq_blocks] at h
  convert h using 1 <;> ring

end
end DMMAC
