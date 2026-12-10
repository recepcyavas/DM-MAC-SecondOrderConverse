import DMMACProof.GeneralizedAdder

/-! The two generalized adder channels in equation `adder_examples`. -/
namespace DMMAC

open InfoTheory Matrix

noncomputable def adderNoiseRows : Fin 3 → Fin 4 → ℝ :=
  ![![1/2,1/2,0,0], ![0,1/2,1/2,0], ![0,0,1/2,1/2]]

theorem adderNoiseRows_isChannel : IsChannel adderNoiseRows := by
  intro i
  constructor
  · intro y
    fin_cases i <;> fin_cases y <;> norm_num [adderNoiseRows]
  · fin_cases i <;> norm_num [Fin.sum_univ_four,adderNoiseRows]

theorem adderNoiseRows_rank : AdderRowRank adderNoiseRows := by
  apply (Matrix.mulVec_surjective_iff_rank_eq_card (M := adderNoiseRows)).mp
  intro f
  refine ⟨![2*f 0,0,2*f 1,2*f 2-2*f 1], ?_⟩
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,adderNoiseRows] <;> ring

noncomputable def adderNoiseChannel : Channel Bool Bool (Fin 4) := adderMAC _ adderNoiseRows_isChannel

def adderEraseRows (δ : Set.Ico (0:ℝ) 1) : Fin 3 → Fin 4 → ℝ :=
  ![![1-δ.1,0,0,δ.1], ![0,1-δ.1,0,δ.1], ![0,0,1-δ.1,δ.1]]

theorem adderEraseRows_isChannel (δ : Set.Ico (0:ℝ) 1) : IsChannel (adderEraseRows δ) := by
  intro i
  have h₀ := δ.2.1
  have h₁ := sub_nonneg.mpr δ.2.2.le
  constructor
  · intro y
    fin_cases i <;> fin_cases y <;> simp [adderEraseRows,h₀,h₁]
  · fin_cases i <;> simp [Fin.sum_univ_four,adderEraseRows]

theorem adderEraseRows_rank (δ : Set.Ico (0:ℝ) 1) : AdderRowRank (adderEraseRows δ) := by
  apply (Matrix.mulVec_surjective_iff_rank_eq_card (M := adderEraseRows δ)).mp
  intro f
  refine ⟨![f 0/(1-δ.1),f 1/(1-δ.1),f 2/(1-δ.1),0], ?_⟩
  have h : 1-δ.1 ≠ 0 := (sub_pos.mpr δ.2.2).ne'
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,adderEraseRows] <;> field_simp

def adderEraseChannel (δ : Set.Ico (0:ℝ) 1) : Channel Bool Bool (Fin 4) :=
  adderMAC _ (adderEraseRows_isChannel δ)

end DMMAC
