import DMMACProof.AdderCubicCell
import DMMACProof.RetainedProductSums

/-! Transfer the two cell energies between the retained and successful laws. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {M : Type*} [Fintype M] [DecidableEq M] {n : ℕ}

private theorem adder_partition_rowSquare_bound
    (P : Finpartition (univ : Finset M)) {word : M → Fin n → Bool}
    {p : Fin n → Bool → ℝ} {L : M → Fin 2 → ℝ} {KH KΦ : ℝ}
    (hP : CodebookPartitionBounds n word p L KH KΦ P) (J : P.parts) (i : Fin n) :
    0 ≤ adderRowSquare (binaryCellOffDiag J.val word) i ∧
    adderRowSquare (binaryCellOffDiag J.val word) i ≤ rectBeta n/2 := by
  constructor
  · exact sum_nonneg fun _ _ => sq_nonneg _
  · have h := (binaryCellMomentBounds_of_partition P hP J.property).row_sq i
    have he : adderRowSquare (binaryCellOffDiag J.val word) i ≤
        ∑ j, (binaryCellCov J.val word i j)^2 := by
      apply sum_le_sum
      intro j _
      by_cases hij : i=j
      · simpa [binaryCellOffDiag_apply,hij] using sq_nonneg (binaryCellCov J.val word i j)
      · simp [binaryCellOffDiag_apply,hij]
    linarith only [he.trans h]

variable {Y : Type*} [Fintype Y] [Nonempty Y] {M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

/-- Transfer of the row-product energy: every summand is a product of one
row norm from each user's cell. -/
theorem adderCellRowEnergy_transfer (W : Channel Bool Bool Y)
    (c : Code Bool Bool Y n M₁ M₂) {η : ℝ} (ht : rectProductTestBound W c A B η)
    (hβ : 0 < rectBeta n)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ : ℝ}
    (hP : CodebookPartitionBounds n (fun m : A => c.enc₁ m.val) (rectInput₁ c A) L₁ KH KΦ P)
    (hS : CodebookPartitionBounds n (fun m : B => c.enc₂ m.val) (rectInput₂ c B) L₂ KH KΦ S) :
    let μ := retainedJoint W c A B
    let E := fun z => adderCellRowEnergy c (retainedPairTags P S z).1.val (retainedPairTags P S z).2.val
    |eventMean μ (retainedSuccess c A B) E - expect μ E| ≤
      (n:ℝ)*(rectBeta n*rectBeta n*(4*η/rectSuccess W c A B)) := by
  intro μ E
  let f (i : Fin n) (m : A) := adderRowSquare (adderCellRows₁ c (cellLabel P m).val) i
  let g (i : Fin n) (m : B) := adderRowSquare (adderCellRows₂ c (cellLabel S m).val) i
  have hf (i : Fin n) (m : A) : |f i m| ≤ rectBeta n := by
    obtain ⟨h₀,h₁⟩ := adder_partition_rowSquare_bound P hP (cellLabel P m) i
    exact (abs_of_nonneg h₀).le.trans (by linarith only [h₁,hβ])
  have hg (i : Fin n) (m : B) : |g i m| ≤ rectBeta n := by
    obtain ⟨h₀,h₁⟩ := adder_partition_rowSquare_bound S hS (cellLabel S m) i
    exact (abs_of_nonneg h₀).le.trans (by linarith only [h₁,hβ])
  have he : (fun (z : RectangleObservation A B Y n) => ∑ i, f i z.1.1*g i z.1.2) = E := by
    funext z
    rfl
  have h := retained_test_sum W c ht f g hβ hβ hf hg
  dsimp only at h
  rw [he] at h
  simpa only [Fintype.card_fin] using h

/-- Transfer of the offset energy: expanding the square uses three
products of separate functions of the messages at each position. -/
theorem adderCellOffsetEnergy_transfer (W : Channel Bool Bool Y)
    (c : Code Bool Bool Y n M₁ M₂) {η : ℝ} (ht : rectProductTestBound W c A B η)
    (hβ : 0 < rectBeta n)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    {L₁ : A → Fin 2 → ℝ} {KH KΦ : ℝ}
    (hP : CodebookPartitionBounds n (fun m : A => c.enc₁ m.val) (rectInput₁ c A) L₁ KH KΦ P) :
    let μ := retainedJoint W c A B
    let E := fun z => adderCellOffsetEnergy c (retainedPairTags P S z).1.val (retainedPairTags P S z).2.val
    |eventMean μ (retainedSuccess c A B) E - expect μ E| ≤
      (3*(n:ℝ))*(rectBeta n*(4*η/rectSuccess W c A B)) := by
  intro μ E
  let R (i : Fin n) (m : A) := adderRowSquare (adderCellRows₁ c (cellLabel P m).val) i
  let a (i : Fin n) (m : A) := adderCellProb₁ c (cellLabel P m).val i
  let b (i : Fin n) (m : B) := adderCellProb₂ c (cellLabel S m).val i
  let f (ik : Fin n × Fin 3) (m : A) :=
    ![R ik.1 m,-(2*R ik.1 m*a ik.1 m),R ik.1 m*(a ik.1 m)^2] ik.2
  let g (ik : Fin n × Fin 3) (m : B) :=
    ![(b ik.1 m)^2,b ik.1 m,1] ik.2
  have ha (i : Fin n) (m : A) := cellInput₁_isPMF c (P.nonempty_of_mem_parts (cellLabel P m).property) i
  have hb (i : Fin n) (m : B) := cellInput₂_isPMF c (S.nonempty_of_mem_parts (cellLabel S m).property) i
  have hf (ik : Fin n × Fin 3) (m : A) : |f ik m| ≤ rectBeta n := by
    obtain ⟨i,k⟩ := ik
    have h₀ : 0 ≤ a i m := (ha i m).nonneg true
    have h₁ : a i m ≤ 1 := (ha i m).le_one true
    have h₂ : (a i m)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ h₀ h₁ 2
    obtain ⟨hR₀,hR₁⟩ := adder_partition_rowSquare_bound P hP (cellLabel P m) i
    change 0 ≤ R i m at hR₀
    change R i m ≤ rectBeta n/2 at hR₁
    fin_cases k
    · change |R i m| ≤ rectBeta n
      rw [abs_of_nonneg hR₀]
      linarith only [hR₁,hβ]
    · change |-(2*R i m*a i m)| ≤ rectBeta n
      rw [abs_neg,abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR₀) h₀)]
      have hle := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hR₀)
      linarith only [hle,hR₁]
    · change |R i m*(a i m)^2| ≤ rectBeta n
      rw [abs_of_nonneg (mul_nonneg hR₀ (sq_nonneg _))]
      have hle := mul_le_mul_of_nonneg_left h₂ hR₀
      linarith only [hle,hR₁,hβ]
  have hg (ik : Fin n × Fin 3) (m : B) : |g ik m| ≤ (1:ℝ) := by
    obtain ⟨i,k⟩ := ik
    have h₀ : 0 ≤ b i m := (hb i m).nonneg true
    have h₁ : b i m ≤ 1 := (hb i m).le_one true
    fin_cases k
    · change |(b i m)^2| ≤ 1
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [one_pow] using pow_le_pow_left₀ h₀ h₁ 2
    · change |b i m| ≤ 1
      rwa [abs_of_nonneg h₀]
    · change |(1:ℝ)| ≤ 1
      norm_num
  have he : (fun (z : RectangleObservation A B Y n) => ∑ ik, f ik z.1.1*g ik z.1.2) = E := by
    funext z
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ k : Fin 3, f (i,k) z.1.1*g (i,k) z.1.2) =
      ∑ i, (b i z.1.2-a i z.1.1)^2*R i z.1.1
    apply sum_congr rfl
    intro i _
    rw [Fin.sum_univ_three]
    change R i z.1.1*(b i z.1.2)^2+(-(2*R i z.1.1*a i z.1.1))*b i z.1.2+
      (R i z.1.1*(a i z.1.1)^2)*1 = _
    ring
  have h := retained_test_sum W c ht f g hβ (by norm_num : (0:ℝ) < 1) hf hg
  dsimp only at h
  rw [he] at h
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,mul_one,
    mul_comm (n:ℝ) 3] using h

end
end DMMAC

