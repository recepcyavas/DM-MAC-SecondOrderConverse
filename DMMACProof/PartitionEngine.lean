import DMMACProof.PartitionRefinement

/-! Finite refinement by first restoring the linear tail bound, then splitting
a quadratic violation and restoring the linear bound within both children. -/
namespace DMMAC
open Finset
open scoped BigOperators
noncomputable section
variable {Ω : Type*} [DecidableEq Ω]

private theorem avg_scale {C : Finset Ω} (P : Finpartition C) (c : ℝ) (g : Finset Ω → ℝ) :
    partAvg P (fun D => c * g D) = c * partAvg P g := by
  unfold partAvg
  rw [mul_sum]
  exact sum_congr rfl fun D _ => by ring

/-- The local entropy of a partition is paid for by an increase in the mean of g. -/
private def Charged (g : Finset Ω → ℝ) {C : Finset Ω} (P : Finpartition C) : Prop :=
  partEntropy P ≤ partAvg P g - g C

private theorem select_family {C : Finset Ω} (P : Finpartition C)
    (B : (D : Finset Ω) → Finpartition D → Prop) (h : ∀ D ∈ P.parts, ∃ F, B D F) :
    ∃ F : (D : Finset Ω) → Finpartition D, ∀ D ∈ P.parts, B D (F D) := by
  classical
  let F := fun D => if hD : D ∈ P.parts then (h D hD).choose else (⊤ : Finpartition D)
  refine ⟨F, fun D hD => ?_⟩
  simpa only [F,dite_eq_left hD] using (h D hD).choose_spec

/-- Paste local refinements; subtract the parent-cell potential only once. -/
private theorem refine_parts {C : Finset Ω} (P : Finpartition C) (g : Finset Ω → ℝ)
    (good : Finset Ω → Prop)
    (work : ∀ D ∈ P.parts, ∃ F : Finpartition D, (∀ U ∈ F.parts, good U) ∧ Charged g F) :
    ∃ Q : Finpartition C, Q ≤ P ∧ (∀ U ∈ Q.parts, good U) ∧
      partEntropy Q ≤ partEntropy P + partAvg Q g - partAvg P g := by
  obtain ⟨F,hF⟩ := select_family P
    (fun _ E => (∀ U ∈ E.parts, good U) ∧ Charged g E) work
  refine ⟨joinParts P F, joinParts_le P F, ?_, ?_⟩
  · intro U hU
    obtain ⟨D,hD,h⟩ := (mem_joinParts P F).mp hU
    exact (hF D hD).1 U h
  · have h := partAvg_mono P (fun D hD => (hF D hD).2)
    change partAvg P (fun D => partEntropy (F D)) ≤
      partAvg P (fun D => partAvg (F D) g - g D) at h
    have hsub : partAvg P (fun D => partAvg (F D) g - g D) =
        partAvg P (fun D => partAvg (F D) g) - partAvg P g := by
      simp [partAvg,mul_sub,sum_sub_distrib]
    rw [hsub] at h
    rw [partEntropy_join,partAvg_join]
    linarith

private theorem split_proper {C T : Finset Ω} (hT : T ⊆ C)
    (h₁ : T.Nonempty) (h₂ : (C \ T).Nonempty) {D : Finset Ω}
    (hD : D ∈ (splitPart hT h₁ h₂).parts) : D ⊂ C := by
  have hcards := split_children_card hT h₁ h₂
  have hne : D ≠ C := by
    have h' : D = C \ T ∨ D = T := by simpa [splitPart_parts] using hD
    rcases h' with rfl | rfl <;> intro eqc <;> simp_all
  exact Finset.ssubset_iff_subset_ne.2 ⟨(splitPart hT h₁ h₂).subset hD,hne⟩

/-- Strong induction on the finite parent cell. Each successor is a strict subset. -/
private theorem finish_cells (scope good : Finset Ω → Prop) (g : Finset Ω → ℝ)
    (step : ∀ C : Finset Ω, C.Nonempty → scope C → ¬good C →
      ∃ P : Finpartition C, (∀ D ∈ P.parts, D ⊂ C ∧ scope D) ∧ Charged g P)
    (C : Finset Ω) (hc : C.Nonempty) (hs : scope C) :
    ∃ P : Finpartition C, (∀ D ∈ P.parts, scope D ∧ good D) ∧ Charged g P := by
  classical
  induction C using Finset.strongInduction with
  | H C ih =>
    by_cases hg : good C
    · refine ⟨Finpartition.indiscrete hc.ne_empty, ?_, ?_⟩
      · intro D hD
        have eq : D = C := by simpa using hD
        exact eq ▸ ⟨hs,hg⟩
      · simp [Charged,partAvg_single hc,partEntropy_single hc]
    · obtain ⟨P,hP,hcost⟩ := step C hc hs hg
      obtain ⟨Q,_,hQ,hjoin⟩ := refine_parts P g (fun D => scope D ∧ good D)
        (fun D hD => ih D (hP D hD).1 (P.nonempty_of_mem_parts hD) (hP D hD).2)
      exact ⟨Q,hQ,by unfold Charged at hcost ⊢; linarith⟩

/-- The finite partition/entropy estimate for the two kinds of splits. -/
theorem partition_refinement_budget {C : Finset Ω} (hC : C.Nonempty) (P₀ : Finpartition C)
    (linear quadratic : Finset Ω → Prop) (φ ψ : Finset Ω → ℝ) (a u v M : ℝ)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hφ : ∀ D : Finset Ω, D.Nonempty → 0 ≤ φ D)
    (hψ : ∀ D : Finset Ω, D.Nonempty → linear D → 0 ≤ ψ D ∧ ψ D ≤ M)
    (phi_split : ∀ {J T : Finset Ω} (ht : T ⊆ J) (h₁ : T.Nonempty) (h₂ : (J \ T).Nonempty),
      φ J ≤ partAvg (splitPart ht h₁ h₂) φ)
    (lin : ∀ J : Finset Ω, J.Nonempty → ¬linear J →
      ∃ T : Finset Ω, ∃ ht : T ⊆ J, ∃ h₁ : T.Nonempty, ∃ h₂ : (J \ T).Nonempty,
        Real.binEntropy (cellWeight J T) ≤ a * (partAvg (splitPart ht h₁ h₂) φ - φ J))
    (quad : ∀ J : Finset Ω, J.Nonempty → linear J → ¬quadratic J →
      ∃ T : Finset Ω, T ⊆ J ∧ T.Nonempty ∧ (J \ T).Nonempty ∧
      ∀ P : Finpartition J, (∀ D ∈ P.parts, D ⊆ T ∨ D ⊆ J \ T) →
        (∀ D ∈ P.parts, linear D) →
        Real.binEntropy (cellWeight J T) ≤ u * (partAvg P φ - φ J) + v * (partAvg P ψ - ψ J)) :
    ∃ P : Finpartition C, P ≤ P₀ ∧ (∀ D ∈ P.parts, linear D ∧ quadratic D) ∧
      partEntropy P ≤ partEntropy P₀ + (a+u) * partAvg P φ + v*M := by
  classical
  let g := fun D => a*φ D
  let G := fun D => (a+u)*φ D + v*ψ D
  have linRestore (J : Finset Ω) (hJ : J.Nonempty) :
      ∃ R : Finpartition J, (∀ D ∈ R.parts, linear D) ∧ Charged g R := by
    have build := finish_cells (fun _ => True) linear g (fun H hH _ hbad => by
      obtain ⟨T,hT,h₁,h₂,hcost⟩ := lin H hH hbad
      refine ⟨splitPart hT h₁ h₂, fun D hD => ⟨split_proper hT h₁ h₂ hD,trivial⟩, ?_⟩
      rw [Charged, partEntropy_split]
      dsimp only [g]
      rw [avg_scale]
      linarith) J hJ trivial
    obtain ⟨R,hR,hcost⟩ := build
    exact ⟨R,fun D hD => (hR D hD).2,hcost⟩
  have eqG {J : Finset Ω} (P : Finpartition J) :
      partAvg P G = (a+u)*partAvg P φ+v*partAvg P ψ := by
    dsimp only [G]
    rw [partAvg_add,avg_scale,avg_scale]
  have quadRestore (J : Finset Ω) (hJ : J.Nonempty) (hs : linear J) :
      ∃ P : Finpartition J, (∀ D ∈ P.parts, linear D ∧ quadratic D) ∧ Charged G P := by
    apply finish_cells linear quadratic G _ J hJ hs
    intro H hH hlin hbad
    obtain ⟨T,hT,h₁,h₂,hcost⟩ := quad H hH hlin hbad
    let B := splitPart hT h₁ h₂
    obtain ⟨R,hRB,hR,hRcost⟩ := refine_parts B g linear
      (fun D hD => linRestore D (B.nonempty_of_mem_parts hD))
    have covers {D} (hD : D ∈ R.parts) : D ⊆ T ∨ D ⊆ H \ T := by
      obtain ⟨U,hU,hDU⟩ := hRB hD
      have he : U = H \ T ∨ U = T := by simpa [B,splitPart_parts] using hU
      rcases he with rfl | rfl
      · exact Or.inr hDU
      · exact Or.inl hDU
    have hsplit := hcost R (fun _ => covers) hR
    refine ⟨R,?_,?_⟩
    · intro D hD
      obtain ⟨U,hU,hDU⟩ := hRB hD
      exact ⟨lt_of_le_of_lt hDU (split_proper hT h₁ h₂ hU),hR D hD⟩
    · have inc := mul_le_mul_of_nonneg_left (phi_split hT h₁ h₂) ha
      change partEntropy R ≤ partEntropy (splitPart hT h₁ h₂) +
        partAvg R (fun D => a*φ D) - partAvg (splitPart hT h₁ h₂) (fun D => a*φ D) at hRcost
      rw [partEntropy_split,avg_scale,avg_scale] at hRcost
      rw [Charged,eqG]
      dsimp only [G]
      linarith only [inc,hRcost,hsplit]
  obtain ⟨R,hR0,hR,costR⟩ := refine_parts P₀ g linear
    (fun D hD => linRestore D (P₀.nonempty_of_mem_parts hD))
  obtain ⟨P,hPR,hP,costP⟩ := refine_parts R G (fun D => linear D ∧ quadratic D)
    (fun D hD => quadRestore D (R.nonempty_of_mem_parts hD) (hR D hD))
  refine ⟨P,hPR.trans hR0,hP,?_⟩
  have hφ0 := partAvg_nonneg P₀ (fun D hD => hφ D (P₀.nonempty_of_mem_parts hD))
  have hφR := partAvg_nonneg R (fun D hD => hφ D (R.nonempty_of_mem_parts hD))
  have hψR := partAvg_nonneg R (fun D hD => (hψ D (R.nonempty_of_mem_parts hD) (hR D hD)).1)
  have hψP : partAvg P ψ ≤ M := (partAvg_mono P
    (fun D hD => (hψ D (P.nonempty_of_mem_parts hD) (hP D hD).1).2)).trans_eq (partAvg_const P hC M)
  dsimp only [g] at costR
  rw [avg_scale,avg_scale] at costR
  rw [eqG,eqG] at costP
  linarith only [costR,costP,mul_nonneg ha hφ0,mul_nonneg hu hφR,mul_nonneg hv hψR,
    mul_le_mul_of_nonneg_left hψP hv]

end
end DMMAC
