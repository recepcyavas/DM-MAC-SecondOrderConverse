import DMMACProof.AdderCubicMean

/-! The conditional mean of the actual cubic test on a pair of cells. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {W : Channel Bool Bool Y} {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def adderCellTripleMoment (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (i s t : Fin n) : ℝ :=
  let X := binaryCenteredCellWord J (fun m => c.enc₁ m.val)
  let cov₁ := binaryCellCov J (fun m => c.enc₁ m.val)
  let cov₂ := binaryCellCov K (fun m => c.enc₂ m.val)
  cov₁ i s*cov₂ i t + cov₁ i t*cov₂ i s +
    adderCellDeviation c J K i * expect (cellUniform J) (fun m => X m i*X m s*X m t) +
    adderCellOffset c (B := B) J i * (cov₁ s t+cov₂ s t)

set_option maxHeartbeats 1300000 in
/-- The selected triple assignments evaluate every term through the exact
conditional cubic identity. Only distinct positions contribute. -/
theorem adderCellCubic_mean_eq (r : BinaryAdderReadouts W) (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (tag : Fin n → Fin 3) :
    let J := l.1.val
    let K := l.2.val
    expect (pairCellLaw W c A B P S l) (fun z => adderCellCubic r c J K tag z.2) =
      ∑ i, ∑ s, ∑ t, separatedTriple tag i s t *
        (adderCellRows₁ c J i s * adderCellRows₂ c K i t) * adderCellTripleMoment c J K i s t := by
  intro J K
  have hJ := P.nonempty_of_mem_parts l.1.property
  have hK := S.nonempty_of_mem_parts l.2.property
  let a := adderCellProb₁ c J
  let b := adderCellProb₂ c K
  let θ := adderCellOffset c (B := B) J
  let μ := pairCellLaw W c A B P S l
  let R := adderCellRows₁ c J
  let S' := adderCellRows₂ c K
  let U := adderCellSideReadout r c J K
  let F i := r.anchor (a i) (θ i)
  have he (y : Fin n → Y) : adderCellCubic r c J K tag y =
      ∑ i, ∑ s, ∑ t, F i (y i) * (R i s*U s (y s)) * (S' i t*U t (y t)) *
        separatedTriple tag i s t := by
    unfold adderCellCubic
    simp_rw [adderCellAnchor_centered r c J _ _ hA hB]
    exact cubicColoredReadout_eq_triple tag F U U R S' y
  change expect μ (fun z => adderCellCubic r c J K tag z.2) = _
  simp_rw [he,expect_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  by_cases hs : tag i=0 ∧ tag s=1 ∧ tag t=2
  · have his : i ≠ s := by
      intro h
      have := hs.1
      rw [h,hs.2.1] at this
      contradiction
    have hit : i ≠ t := by
      intro h
      have := hs.1
      rw [h,hs.2.2] at this
      contradiction
    have hst : s ≠ t := by
      intro h
      have := hs.2.1
      rw [h,hs.2.2] at this
      contradiction
    simp only [separatedTriple,if_pos hs,mul_one,one_mul]
    let g := fun (z : RectangleObservation A B Y n) => F i (z.2 i)*U s (z.2 s)*U t (z.2 t)
    have hc : (fun z : RectangleObservation A B Y n =>
        F i (z.2 i)*(R i s*U s (z.2 s))*(S' i t*U t (z.2 t))) =
        fun z => (R i s*S' i t)*g z := by
      funext z
      unfold g
      ring
    rw [hc,expect_const_mul]
    congr 1
    change expect (pairCellLaw W c A B P S l) _ = _
    rw [pairCellLaw_eq_joint W c A B hA hB]
    have hX (t : Fin n) := binaryCenteredCellWord_mean J hJ (fun m => c.enc₁ m.val) t
    have hZ (t : Fin n) := binaryCenteredCellWord_mean K hK (fun m => c.enc₂ m.val) t
    exact r.triple_mean (cellUniform_isPMF J hJ) (cellUniform_isPMF K hK)
      (fun m => c.enc₁ m.val) (fun m => c.enc₂ m.val) a b hX hZ (θ i) his hit hst
  · have hμ := pairCellLaw_isPMF W c A B hA hB P S l
    simp [separatedTriple,hs,expect]

end
end DMMAC
