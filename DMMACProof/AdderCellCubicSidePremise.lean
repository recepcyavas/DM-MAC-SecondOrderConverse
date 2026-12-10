import DMMACProof.AdderCellSideBounds
import DMMACProof.AdderCubicCellVariance

/-! Supplying the required side moments to the actual cubic variance proof. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {W : Channel Bool Bool Y} {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

set_option maxHeartbeats 1200000 in
theorem adderCubicSideBounds_of_codebook (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (tag : Fin n → Fin 3) {β T C : ℝ}
    (hβ : 1 ≤ β) (hC : 0 ≤ C) (hgs : ∀ y, |r.sumReadout y| ≤ C)
    (h₁ : BilinearVectorBounds (uniformPMF l.1.val)
      (binaryCellVector l.1.val (fun m => c.enc₁ m.val)) n β T)
    (h₂ : BilinearVectorBounds (uniformPMF l.2.val)
      (binaryCellVector l.2.val (fun m => c.enc₂ m.val)) n β T) :
    AdderCubicSideBounds r c l.1.val l.2.val tag β (4*(C^2+4)) := by
  let J := l.1.val
  let K := l.2.val
  let μ := adderCellSubcodeLaw W c J K
  let L := 4*(C^2+4)
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let : Nonempty J := (P.nonempty_of_mem_parts l.1.property).coe_sort
  let : Nonempty K := (S.nonempty_of_mem_parts l.2.property).coe_sort
  have hμ : IsPMF μ := jointOf_isPMF (uniformPMF_isPMF.prodDist uniformPMF_isPMF)
    (fun _ => W.blockLaw_isPMF _ _)
  have hx (side : Fin 3) (R : Fin n → Fin n → ℝ) (i : Fin n) :
      expect μ (fun z => (adderCubicSide r c J K tag side R i z.2)^2) ≤ L*β*adderRowSquare R i ∧
      expect μ (fun z => (adderCubicSide r c J K tag side R i z.2)^4) ≤
        (L*β*adderRowSquare R i)^2 := by
    let w := cubicRestrictedRows tag side R i
    let f := adderCubicSide r c J K tag side R i
    let V := (C^2+4)*β*(∑ t, (w t)^2)
    have h := adderCellSide_linearMoments r c hA hB P S l hβ hC hgs h₁ h₂ w
    change expect (pairCellLaw W c A B P S l) (fun z => (f z.2)^2) ≤ V ∧
      expect (pairCellLaw W c A B P S l) (fun z => (f z.2)^4) ≤ 12*V^2 at h
    rw [pairCell_expect_subcode_output W c hA hB P S l (fun y => (f y)^2),
      pairCell_expect_subcode_output W c hA hB P S l (fun y => (f y)^4)] at h
    have hV : 0 ≤ V := by dsimp [V]; positivity
    have hraw : 0 ≤ adderRowSquare R i := sum_nonneg fun _ _ => sq_nonneg _
    have ht : V ≤ (C^2+4)*β*adderRowSquare R i :=
      mul_le_mul_of_nonneg_left (cubicRestrictedRows_sq tag side R i) (by positivity)
    refine ⟨h.1.trans (ht.trans ?_), h.2.trans ?_⟩
    · dsimp [L]
      nlinarith only [mul_nonneg (mul_nonneg (by positivity : 0 ≤ C^2+4) hβ₀) hraw]
    · calc
        _ ≤ 12*((C^2+4)*β*adderRowSquare R i)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV ht 2) (by norm_num)
        _ ≤ _ := by
          dsimp [L]
          nlinarith only [sq_nonneg ((C^2+4)*β*adderRowSquare R i)]
  constructor
  · intro i
    exact (hx 1 (adderCellRows₁ c J) i).1
  · intro i
    exact (hx 2 (adderCellRows₂ c K) i).1
  · intro i
    let R₁ := adderRowSquare (adderCellRows₁ c J) i
    let R₂ := adderRowSquare (adderCellRows₂ c K) i
    have h1 := (hx 1 (adderCellRows₁ c J) i).2
    have h2 := (hx 2 (adderCellRows₂ c K) i).2
    have h := expect_product_squares_le_of_fourth hμ
      (fun z => adderCubicSide₁ r c J K tag i z.2) (fun z => adderCubicSide₂ r c J K tag i z.2)
      (show 0 ≤ L*β*R₁ from mul_nonneg (mul_nonneg hL hβ₀) (sum_nonneg fun _ _ => sq_nonneg _))
      (show 0 ≤ L*β*R₂ from mul_nonneg (mul_nonneg hL hβ₀) (sum_nonneg fun _ _ => sq_nonneg _))
      h1 h2
    refine h.trans_eq ?_
    change (L*β*R₁)*(L*β*R₂) = L^2*β^2*R₁*R₂
    ring

end
end DMMAC
