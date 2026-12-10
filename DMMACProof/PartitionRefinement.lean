import DMMACProof.PartitionCells

/-! Entropy and mean-energy identities for genuine finite refinements. -/
namespace DMMAC
open Finset
open scoped BigOperators
noncomputable section
variable {Ω : Type*} [DecidableEq Ω] {C T : Finset Ω}

def splitPart (hT : T ⊆ C) (h₁ : T.Nonempty) (h₂ : (C \ T).Nonempty) : Finpartition C :=
  (Finpartition.indiscrete h₁.ne_empty).extend h₂.ne_empty disjoint_sdiff (union_sdiff_of_subset hT)

theorem splitPart_parts (hT : T ⊆ C) (h₁ : T.Nonempty) (h₂ : (C \ T).Nonempty) :
    (splitPart hT h₁ h₂).parts = {C \ T, T} := rfl

theorem split_children_card (hT : T ⊆ C) (h₁ : T.Nonempty) (h₂ : (C \ T).Nonempty) :
    T.card < C.card ∧ (C \ T).card < C.card := by
  have h := card_sdiff_add_card_eq_card hT
  have := h₁.card_pos
  have := h₂.card_pos
  omega

theorem cellWeight_compl (hT : T ⊆ C) (hC : C.Nonempty) :
    cellWeight C (C \ T) = 1 - cellWeight C T := by
  have h : ((C \ T).card : ℝ) + T.card = C.card := by exact_mod_cast card_sdiff_add_card_eq_card hT
  have hc : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  unfold cellWeight
  field_simp
  linarith

theorem partAvg_split (hT : T ⊆ C) (h₁ : T.Nonempty) (h₂ : (C \ T).Nonempty)
    (f : Finset Ω → ℝ) : partAvg (splitPart hT h₁ h₂) f =
    cellWeight C T * f T + (1-cellWeight C T) * f (C \ T) := by
  have hne : C \ T ≠ T := by
    intro h
    obtain ⟨x,hx⟩ := h₁
    have hy : x ∈ C \ T := h.symm ▸ hx
    exact (mem_sdiff.mp hy).2 hx
  simp [partAvg,splitPart_parts,hne,cellWeight_compl hT (h₁.mono hT), add_comm]

theorem partEntropy_split (hT : T ⊆ C) (h₁ : T.Nonempty) (h₂ : (C \ T).Nonempty) :
    partEntropy (splitPart hT h₁ h₂) = Real.binEntropy (cellWeight C T) := by
  rw [partEntropy, partAvg_split, Real.binEntropy, ← cellWeight_compl hT (h₁.mono hT)]
  simp [cellWeight]

theorem partAvg_single (hC : C.Nonempty) (f : Finset Ω → ℝ) :
    partAvg (Finpartition.indiscrete hC.ne_empty) f = f C := by
  have h : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  simp [partAvg,cellWeight,h]

theorem partEntropy_single (hC : C.Nonempty) :
    partEntropy (Finpartition.indiscrete hC.ne_empty) = 0 := by
  have h : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  rw [partEntropy,partAvg_single hC]
  simp [h]

variable (P : Finpartition C) (F : (D : Finset Ω) → Finpartition D)

def joinParts : Finpartition C := P.bind (fun D _ => F D)

theorem mem_joinParts {D : Finset Ω} : D ∈ (joinParts P F).parts ↔ ∃ T ∈ P.parts, D ∈ (F T).parts := by
  rw [joinParts, Finpartition.mem_bind]
  constructor <;> rintro ⟨T,hT,hD⟩ <;> exact ⟨T,hT,hD⟩

theorem joinParts_le : joinParts P F ≤ P := by
  intro D hD
  obtain ⟨T,hT,h⟩ := (mem_joinParts P F).1 hD
  exact ⟨T,hT,(F T).subset h⟩

private theorem sum_joinParts (f : Finset Ω → ℝ) :
    ∑ D ∈ (joinParts P F).parts, f D = ∑ T ∈ P.parts, ∑ D ∈ (F T).parts, f D := by
  change ∑ D ∈ (P.bind _).parts, f D = _
  rw [Finpartition.bind_parts, sum_biUnion]
  · exact sum_attach P.parts (fun T => ∑ D ∈ (F T).parts, f D)
  · intro a _ b _ hab
    apply Finset.disjoint_left.2
    intro D hDa hDb
    have dab : Disjoint a.val b.val := P.disjoint a.property b.property (Subtype.val_injective.ne hab)
    exact (F a.val).ne_empty hDa (disjoint_self.mp (dab.mono ((F a.val).le hDa) ((F b.val).le hDb)))

theorem partAvg_join (f : Finset Ω → ℝ) :
    partAvg (joinParts P F) f = partAvg P (fun T => partAvg (F T) f) := by
  unfold partAvg
  rw [sum_joinParts]
  apply sum_congr rfl
  intro T hT
  rw [mul_sum]
  apply sum_congr rfl
  intro D _
  have ht : (T.card : ℝ) ≠ 0 := by exact_mod_cast (P.nonempty_of_mem_parts hT).card_pos.ne'
  dsimp [cellWeight]
  field_simp

theorem partEntropy_join : partEntropy (joinParts P F) =
    partEntropy P + partAvg P (fun T => partEntropy (F T)) := by
  have e : ∀ T ∈ P.parts, partAvg (F T) (fun D => Real.log ((C.card:ℝ)/D.card)) =
      Real.log ((C.card:ℝ)/T.card) + partEntropy (F T) := by
    intro T hT
    have hn := P.nonempty_of_mem_parts hT
    have ht : (T.card : ℝ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
    have hc : (C.card : ℝ) ≠ 0 := by exact_mod_cast (hn.mono (P.subset hT)).card_pos.ne'
    rw [partEntropy, ← partAvg_const (F T) hn (Real.log ((C.card:ℝ)/T.card)), ← partAvg_add]
    unfold partAvg
    apply sum_congr rfl
    intro D hD
    have hd : (D.card : ℝ) ≠ 0 := by exact_mod_cast ((F T).nonempty_of_mem_parts hD).card_pos.ne'
    dsimp only
    rw [Real.log_div hc hd, Real.log_div hc ht, Real.log_div ht hd]
    ring
  change partAvg (joinParts P F) _ = partAvg P _ + partAvg P _
  rw [partAvg_join, ← partAvg_add]
  unfold partAvg
  exact sum_congr rfl fun T hT => congrArg _ (e T hT)

theorem mean_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C T : Finset Ω} (hT : T ⊆ C) (h₁ : T.Nonempty) (h₂ : (C \ T).Nonempty) (A : Ω → E) :
    cellMean C A = cellWeight C T • cellMean T A +
      (1-cellWeight C T) • cellMean (C \ T) A := by
  have ht : (T.card : ℝ) ≠ 0 := by exact_mod_cast h₁.card_pos.ne'
  have hv : ((C \ T).card : ℝ) ≠ 0 := by exact_mod_cast h₂.card_pos.ne'
  rw [← cellWeight_compl hT (h₁.mono hT)]
  simp only [cellMean,cellWeight,smul_smul,div_eq_mul_inv]
  rw [show (T.card:ℝ)*(C.card:ℝ)⁻¹*(T.card:ℝ)⁻¹=(C.card:ℝ)⁻¹ by field_simp,
      show ((C \ T).card:ℝ)*(C.card:ℝ)⁻¹*((C \ T).card:ℝ)⁻¹=(C.card:ℝ)⁻¹ by field_simp,
      ← smul_add, add_comm (∑ x ∈ T, A x), sum_sdiff hT]

theorem split_energy_gain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C T : Finset Ω} (hT : T ⊆ C) (h₁ : T.Nonempty) (h₂ : (C \ T).Nonempty) (A : Ω → E) :
    partPhi (splitPart hT h₁ h₂) A - ‖cellMean C A‖^2 =
      cellWeight C T * (1-cellWeight C T) * ‖cellMean T A - cellMean (C \ T) A‖^2 := by
  rw [partPhi, partAvg_split, mean_split hT h₁ h₂ A]
  have hpos := cellWeight_nonneg C T
  have hneg : 0 ≤ 1-cellWeight C T := (cellWeight_compl hT (h₁.mono hT)) ▸ cellWeight_nonneg C (C \ T)
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hpos, abs_of_nonneg hneg, real_inner_smul_left, real_inner_smul_right]
  ring

end
end DMMAC
