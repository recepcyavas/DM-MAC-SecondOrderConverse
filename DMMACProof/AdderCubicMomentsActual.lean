import DMMACProof.AdderCellCubicSidePremise
import DMMACProof.AdderCubicAbsorptionActual
import DMMACProof.AdderCubicMean

/-! Bounds on the actual compensation term and conditional variance. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {W : Channel Bool Bool Y} {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

theorem exists_adder_readout_bound (r : BinaryAdderReadouts W) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y, |r.productReadout y| ≤ C ∧ |r.sumReadout y| ≤ C := by
  refine ⟨1+∑ y, (|r.productReadout y|+|r.sumReadout y|), ?_, ?_⟩
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
  · intro y
    have h := single_le_sum (fun z (_ : z ∈ univ) => add_nonneg
      (abs_nonneg (r.productReadout z)) (abs_nonneg (r.sumReadout z))) (mem_univ y)
    exact ⟨by linarith only [h,abs_nonneg (r.sumReadout y)],
      by linarith only [h,abs_nonneg (r.productReadout y)]⟩

theorem adderCellAnchorRaw_bound (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (hJ : J.Nonempty)
    {C : ℝ} (hC : 0 ≤ C) (hRead : ∀ y, |r.productReadout y| ≤ C ∧ |r.sumReadout y| ≤ C)
    (i : Fin n) (y : Y) :
    |adderCellAnchorRaw r c J i y| ≤ 2*C := by
  let a := adderCellProb₁ c J i
  have ha : 0 ≤ a := (cellInput₁_isPMF c hJ i).nonneg true
  have ha' : a ≤ 1 := (cellInput₁_isPMF c hJ i).le_one true
  change |r.productReadout y-a*r.sumReadout y| ≤ _
  calc
    _ ≤ |r.productReadout y|+|a*r.sumReadout y| := abs_sub _ _
    _ ≤ C+1*C := by rw [abs_mul,abs_of_nonneg ha]; gcongr; exacts [(hRead y).1,(hRead y).2]
    _ = _ := by ring

set_option maxHeartbeats 1400000 in
theorem adderCell_compensation_mean_bound
    (r : BinaryAdderReadouts W) (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (tag : Fin n → Fin 3) {β L : ℝ}
    (hm : AdderCubicSideBounds r c l.1.val l.2.val tag β L) :
    expect (pairCellLaw W c A B P S l) (fun z =>
      adderCellCubicPenalty r c l.1.val l.2.val (tag) z.2) ≤
      L^2*β^2*adderCellRowEnergy c l.1.val l.2.val := by
  let J := l.1.val
  let K := l.2.val
  let C₁ := adderCellRows₁ c J
  let C₂ := adderCellRows₂ c K
  let F₁ := adderCubicSide₁ r c J K tag
  let F₂ := adderCubicSide₂ r c J K tag
  have he (y : Fin n → Y) : adderCellCubicPenalty r c J K tag y =
      ∑ i : ColorBlock tag 0, (F₁ i.val y)^2*(F₂ i.val y)^2 := by
    unfold adderCellCubicPenalty cubicColoredPenalty
    apply sum_congr rfl
    intro i _
    unfold F₁ F₂ adderCubicSide₁ adderCubicSide₂ adderCubicSide
    rw [masked_row_sum_on_anchor tag 1 C₁ i (fun t => adderCellSideReadout r c J K t (y t)),
      masked_row_sum_on_anchor tag 2 C₂ i (fun t => adderCellSideReadout r c J K t (y t))]
  rw [pairCell_expect_subcode_output W c hA hB P S l (adderCellCubicPenalty r c J K tag)]
  simp_rw [he,expect_sum]
  calc
    _ ≤ ∑ i : ColorBlock tag 0,
        L^2*β^2*adderRowSquare C₁ i.val*adderRowSquare C₂ i.val :=
      sum_le_sum (fun i _ => hm.product_sq i.val)
    _ ≤ ∑ i : Fin n, L^2*β^2*adderRowSquare C₁ i*adderRowSquare C₂ i := by
      rw [sum_colorBlock tag 0 (fun i : Fin n => L^2*β^2*adderRowSquare C₁ i*adderRowSquare C₂ i)]
      apply sum_le_sum
      intro i _
      split_ifs
      · exact le_rfl
      · unfold adderRowSquare
        exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (sum_nonneg fun _ _ => sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by
      unfold adderCellRowEnergy adderRowProductEnergy
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by dsimp [C₁,C₂]; ring

end
end DMMAC
