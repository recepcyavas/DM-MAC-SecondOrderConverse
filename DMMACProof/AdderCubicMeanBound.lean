import DMMACProof.AdderCubicOffsets

/-! A pair of cells has a three-way partition with a large conditional mean. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {W : Channel Bool Bool Y} {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

set_option maxHeartbeats 1800000 in
theorem adderCellCubic_mean_lower (r : BinaryAdderReadouts W) (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) {β q : ℝ} (hβ : 0 ≤ β)
    (h₁ : BinaryCellMomentBounds l.1.val (fun m => c.enc₁ m.val) β q)
    (h₂ : BinaryCellMomentBounds l.2.val (fun m => c.enc₂ m.val) β q) :
    let J := l.1.val
    let K := l.2.val
    ∃ tag : Fin n → Fin 3,
      (adderCellRowEnergy c J K - 2*adderCellPairSquares c J K)/27 -
        β*Real.sqrt (adderCellOffsetEnergy c J K * ∑ i, adderRowSquare (adderCellRows₂ c K) i) -
        2*β*Real.sqrt ((∑ i, (adderCellOffset c (B := B) J i)^2)*adderCellRowEnergy c J K) ≤
        expect (pairCellLaw W c A B P S l) (fun z => adderCellCubic r c J K tag z.2) := by
  intro J K
  let R₁ := adderCellRows₁ c J
  let R₂ := adderCellRows₂ c K
  let d := adderCellDeviation c J K
  let θ := adderCellOffset c (B := B) J
  let X := binaryCenteredCellWord J (fun m => c.enc₁ m.val)
  let Z := binaryCenteredCellWord K (fun m => c.enc₂ m.val)
  let p := cellUniform J
  let p' := cellUniform K
  have hJ := P.nonempty_of_mem_parts l.1.property
  have hK := S.nonempty_of_mem_parts l.2.property
  have hp : IsPMF p := cellUniform_isPMF J hJ
  have hq : IsPMF p' := cellUniform_isPMF K hK
  have hR₁ (i : Fin n) : R₁ i i = 0 := by
    simp [R₁,adderCellRows₁,binaryCellOffDiag_apply]
  have hR₂ (i : Fin n) : R₂ i i = 0 := by
    simp [R₂,adderCellRows₂,binaryCellOffDiag_apply]
  obtain ⟨tag,htag⟩ := exists_adderTriple_main R₁ R₂ hR₁ hR₂
  refine ⟨tag,?_⟩
  let k := cubicRestrictedRows tag 1 R₁
  let k' := cubicRestrictedRows tag 2 R₂
  let u (i : Fin n) := Real.sqrt (adderRowSquare R₁ i)
  let v (i : Fin n) := Real.sqrt (adderRowSquare R₂ i)
  let C₁ := centeredScalarCov p X
  let C₂ := centeredScalarCov p' Z
  let M := ∑ i, ∑ s, ∑ t, adderTripleTerm R₁ R₂ i s t*separatedTriple tag i s t
  let D := ∑ i, d i*(∑ s, ∑ t, (k i s*k' i t)*expect p (fun m => X m i*X m s*X m t))
  let H := ∑ i, θ i*(∑ s, ∑ t, (k i s*k' i t)*(C₁ s t + C₂ s t))
  have hS (i s t : Fin n) :
      separatedTriple tag i s t*(R₁ i s*R₂ i t)*adderCellTripleMoment c J K i s t =
        adderTripleTerm R₁ R₂ i s t*separatedTriple tag i s t +
        d i*((k i s*k' i t)*expect p (fun m => X m i*X m s*X m t)) +
        θ i*((k i s*k' i t)*(C₁ s t+C₂ s t)) := by
    by_cases hi : tag i=0
    · by_cases hs : tag s=1
      · by_cases ht : tag t=2
        · have his : i≠s := by
            intro h
            have he := hi
            rw [h,hs] at he
            contradiction
          have hit : i≠t := by
            intro h
            have he := hi
            rw [h,ht] at he
            contradiction
          have hR₁' (j : Fin n) (hj : i≠j) : R₁ i j = C₁ i j := by
            simp [R₁,adderCellRows₁,binaryCellOffDiag_apply,hj,C₁,p,X,binaryCellCov]
          have hR₂' (j : Fin n) (hj : i≠j) : R₂ i j = C₂ i j := by
            simp [R₂,adderCellRows₂,binaryCellOffDiag_apply,hj,C₂,p',Z,binaryCellCov]
          have hM : adderCellTripleMoment c J K i s t =
              C₁ i s*C₂ i t+C₁ i t*C₂ i s+
                d i*expect p (fun m => X m i*X m s*X m t)+θ i*(C₁ s t+C₂ s t) := rfl
          rw [hM,← hR₁' s his,← hR₂' t hit,← hR₁' t hit,← hR₂' s his]
          simp [separatedTriple,cubicRestrictedRows,k,k',hi,hs,ht,adderTripleTerm] <;> ring
        · simp [separatedTriple,cubicRestrictedRows,k,k',hi,hs,ht]
      · simp [separatedTriple,cubicRestrictedRows,k,k',hi,hs]
    · simp [separatedTriple,cubicRestrictedRows,k,k',hi]
  have hmean : expect (pairCellLaw W c A B P S l) (fun z => adderCellCubic r c J K tag z.2) =
      M + D + H := by
    rw [adderCellCubic_mean_eq r c hA hB P S l tag]
    change (∑ i, ∑ s, ∑ t, separatedTriple tag i s t*(R₁ i s*R₂ i t)*
      adderCellTripleMoment c J K i s t) = _
    simp_rw [hS,sum_add_distrib]
    dsimp [M,D,H]
    simp only [mul_sum]
  have hu (i : Fin n) : u i^2 = adderRowSquare R₁ i := Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))
  have hv (i : Fin n) : v i^2 = adderRowSquare R₂ i := Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))
  have hX : ∀ m i, |X m i| ≤ 1 := fun m i => binaryCenteredCellWord_abs_le_one J hJ _ m i
  have hp2 (w : Fin n → ℝ) : expect p (fun m => (∑ i, w i*X m i)^2) ≤ β*∑ i, (w i)^2 := by
    change expect (cellUniform J) _ ≤ _
    rw [expect_cellUniform,← expect_uniform_cell_subtype]
    exact h₁.linear_second w
  have hq2 (w : Fin n → ℝ) : expect p' (fun m => (∑ i, w i*Z m i)^2) ≤ β*∑ i, (w i)^2 := by
    change expect (cellUniform K) _ ≤ _
    rw [expect_cellUniform,← expect_uniform_cell_subtype]
    exact h₂.linear_second w
  have he := adder_triple_offsets_abs_le hp hq X Z k k' d θ u v hβ
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun i => (cubicRestrictedRows_sq tag 1 R₁ i).trans_eq (hu i).symm)
    (fun i => (cubicRestrictedRows_sq tag 2 R₂ i).trans_eq (hv i).symm)
    hX hp2 hq2
  have he' : |D|+|H| ≤ β*Real.sqrt ((adderCellOffsetEnergy c J K)*∑ i, adderRowSquare R₂ i) +
      2*β*Real.sqrt ((∑ i, (θ i)^2)*adderCellRowEnergy c J K) := by
    simpa only [D,H,mul_pow,hu,hv,adderCellOffsetEnergy,adderCellRowEnergy,adderRowProductEnergy,
      d,R₁,R₂] using he
  change (adderCellRowEnergy c J K - 2*adderCellPairSquares c J K)/27 -
    β*Real.sqrt (adderCellOffsetEnergy c J K*∑ i, adderRowSquare R₂ i) -
    2*β*Real.sqrt ((∑ i, (θ i)^2)*adderCellRowEnergy c J K) ≤ _
  change (adderCellRowEnergy c J K-2*adderCellPairSquares c J K)/27 ≤ M at htag
  rw [hmean]
  linarith only [htag,he',neg_le_abs D,neg_le_abs H]

end
end DMMAC
