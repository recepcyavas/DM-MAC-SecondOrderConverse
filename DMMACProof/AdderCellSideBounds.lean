import DMMACProof.AdderCubicCell
import DMMACProof.AdderSideMoments

/-! Actual side-row moments under a pair of retained cells. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped InnerProductSpace
open Classical
noncomputable section

variable {M : Type*} [Fintype M] {n : ℕ}

theorem binaryCell_linear_mgf (J : Finset M) (x : M → Fin n → Bool)
    {β T : ℝ} (h : BilinearVectorBounds (uniformPMF J) (binaryCellVector J x) n β T)
    (w : Fin n → ℝ) (τ : ℝ) :
    expect (cellUniform J) (fun m => Real.exp (τ*adderInputLinear x
      (fun t => cellSymbolPMF J x t true) w m)) ≤
      Real.exp ((β*∑ t, (w t)^2)*τ^2) := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
  have hinner (m : J) : ⟪τ • v,binaryCellVector J x m⟫_ℝ =
      τ*adderInputLinear x (fun t => cellSymbolPMF J x t true) w m.val := by
    rw [real_inner_smul_left]
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,adderInputLinear,binaryCellVector,
      binaryCenteredCellWord, v,WithLp.ofLp_toLp]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  have hnorm : ‖τ • v‖^2 = τ^2*(∑ t, (w t)^2) := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,EuclideanSpace.real_norm_sq_eq] <;> rfl
  have hd := h.mgf (τ • v)
  simp_rw [hinner,hnorm] at hd
  rw [expect_cellUniform, ← expect_uniform_cell_subtype]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using hd

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {W : Channel Bool Bool Y} {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

/-- Every linear combination of the side readouts has bounded second and
fourth moments under the actual cell law. The same constant works for
both side groups and every set of coefficients. -/
theorem adderCellSide_linearMoments (r : BinaryAdderReadouts W) (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) {β T C : ℝ} (hb : 1 ≤ β) (hC : 0 ≤ C)
    (hgs : ∀ y, |r.sumReadout y| ≤ C)
    (h₁ : BilinearVectorBounds (uniformPMF l.1.val)
      (binaryCellVector l.1.val (fun m => c.enc₁ m.val)) n β T)
    (h₂ : BilinearVectorBounds (uniformPMF l.2.val)
      (binaryCellVector l.2.val (fun m => c.enc₂ m.val)) n β T)
    (w : Fin n → ℝ) :
    let μ := pairCellLaw W c A B P S l
    let G := adderOutputLinear r (adderCellProb₁ c l.1.val) (adderCellProb₂ c l.2.val) w
    let V := (C^2+4)*β*(∑ t, (w t)^2)
    expect μ (fun z => (G z.2)^2) ≤ V ∧
      expect μ (fun z => (G z.2)^4) ≤ 12*V^2 := by
  intro μ G V
  let J := l.1.val
  let K := l.2.val
  let x := fun m : A => c.enc₁ m.val
  let z := fun m : B => c.enc₂ m.val
  let a := adderCellProb₁ c J
  let b := adderCellProb₂ c K
  let p := cellUniform J
  let q := cellUniform K
  let Q := ∑ t, (w t)^2
  have hβ : 0 ≤ β := zero_le_one.trans hb
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hJ := P.nonempty_of_mem_parts l.1.property
  have hK := S.nonempty_of_mem_parts l.2.property
  have hp : IsPMF p := cellUniform_isPMF J hJ
  have hq : IsPMF q := cellUniform_isPMF K hK
  have hμ : IsPMF μ := pairCellLaw_isPMF W c A B hA hB P S l
  have hL (τ : ℝ) : expect μ (fun y => Real.exp (τ*G y.2)) ≤ Real.exp ((V/2)*τ^2) := by
    change expect (pairCellLaw W c A B P S l)
      (fun y => Real.exp (τ*adderOutputLinear r a b w y.2)) ≤ _
    rw [pairCellLaw_eq_joint W c A B hA hB]
    refine (adderOutputLinear_cell_mgf r hp hq x z a b w hC hgs
      (binaryCell_linear_mgf J x h₁ w) (binaryCell_linear_mgf K z h₂ w) τ).trans ?_
    apply Real.exp_le_exp.2
    have hcap : C^2*Q/2 ≤ (C^2*Q/2)*β := le_mul_of_one_le_right (by positivity) hb
    change (C^2*Q/2+β*Q+β*Q)*τ^2 ≤ _
    refine mul_le_mul_of_nonneg_right (?_ : C^2*Q/2+β*Q+β*Q ≤ V/2) (sq_nonneg _)
    dsimp only [V]
    change C^2*Q/2+β*Q+β*Q ≤ (C^2+4)*β*Q/2
    nlinarith only [hcap]
  have hmean₁ : expect p (adderInputLinear x a w) = 0 := by
    unfold adderInputLinear
    rw [expect_sum]
    simp_rw [expect_const_mul]
    exact sum_eq_zero (fun i _ => by
      rw [show expect p (fun m => binaryValue (x m i)-a i) = 0 from binaryCenteredCellWord_mean J hJ x i]
      ring)
  have hmean₂ : expect q (adderInputLinear z b w) = 0 := by
    unfold adderInputLinear
    rw [expect_sum]
    simp_rw [expect_const_mul]
    exact sum_eq_zero (fun i _ => by
      rw [show expect q (fun m => binaryValue (z m i)-b i) = 0 from binaryCenteredCellWord_mean K hK z i]
      ring)
  have hmean : expect μ (fun y => G y.2) = 0 := by
    change expect (pairCellLaw W c A B P S l) (fun y => adderOutputLinear r a b w y.2) = _
    rw [pairCellLaw_eq_joint W c A B hA hB,finite_joint_expect]
    simp_rw [adderOutputLinear_word_mean]
    rw [expect_add]
    change expect (prodDist p q) (fun m : A × B => adderInputLinear x a w m.1) +
      expect (prodDist p q) (fun m : A × B => adderInputLinear z b w m.2) = 0
    rw [expect_prod_fst p q (fun m => adderInputLinear x a w m.1),
      expect_prod_snd p q (fun m => adderInputLinear z b w m.2)]
    simp only [expect_const hp,expect_const hq,hmean₁,hmean₂,zero_add]
  have h2 := finite_variance_le_of_mgf hμ (fun y => G y.2) (div_nonneg hV (by norm_num)) hmean hL
  have h4 := finite_fourthMoment_le_of_mgf hμ (fun y => G y.2) (div_nonneg hV (by norm_num)) hL
  constructor
  · simp only [variance,hmean,sub_zero] at h2
    exact h2.trans_eq (by ring)
  · exact h4.trans_eq (by ring)

end
end DMMAC
