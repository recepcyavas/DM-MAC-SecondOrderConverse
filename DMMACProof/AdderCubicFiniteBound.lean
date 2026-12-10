import DMMACProof.AdderCubicMomentsActual
import DMMACProof.AdderCubicMeanBound
import DMMACProof.AdderCellEnergyTransfer

/-! Finite closure of the adder correlation-products argument. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {W : Channel Bool Bool Y} {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

private theorem off_row_energy_le {M : Type*} [Fintype M]
    (J : Finset M) (word : M → Fin n → Bool) {b T : ℝ}
    (h : BinaryCellMomentBounds J word b T) (i : Fin n) :
    adderRowSquare (binaryCellOffDiag J word) i ≤ b/4 := by
  unfold adderRowSquare
  refine (sum_le_sum fun j (_ : j ∈ univ) => ?_).trans (h.row_sq i)
  rw [binaryCellOffDiag_apply]
  split_ifs <;> simp [sq_nonneg]

set_option maxHeartbeats 2400000 in
/-- Apply the complete finite cubic estimate to the actual retained labels.
All terms on the right are bounds on explicit observables or rectangle
parameters. -/
theorem adder_row_energy_finite_bound (r : BinaryAdderReadouts W) (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (hp : 0 < rectSuccess W c A B)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ C η Q O Θ D : ℝ}
    (hC : 1 ≤ C) (hRead : ∀ y, |r.productReadout y| ≤ C ∧ |r.sumReadout y| ≤ C)
    (hβ : 1 ≤ rectBeta n)
    (h₁ : CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P)
    (h₂ : CodebookPartitionBounds n (fun i : B => c.enc₂ i.val) (rectInput₂ c B) L₂ KH KΦ S)
    (ht : rectProductTestBound W c A B η) :
    let μ := retainedJoint W c A B
    let lab := retainedPairTags P S (n := n) (Y := Y)
    let passed := retainedSuccess c A B
    let p := rectSuccess W c A B
    let β := rectBeta n
    let M := 4*(C^2+4)
    let cV := M^4/4+64*M^5+325+8*M^2
    let Penergy (l : P.parts × S.parts) := adderCellRowEnergy c l.1.val l.2.val
    let Off (l : P.parts × S.parts) := adderCellOffsetEnergy c l.1.val l.2.val
    let Tenergy (l : P.parts × S.parts) := ∑ i, (adderCellOffset c (B := B) l.1.val i)^2
    let E₁ := (n:ℝ)*(β*β*(4*η/p))
    let E₂ := (3*(n:ℝ))*(β*(4*η/p))
    let V := cV*((n:ℝ)*β^5 + (n:ℝ)*(n:ℝ)^(3/4:ℝ)*β^3 +
      (n:ℝ)*β^3*(O+E₂) + (n:ℝ)*β^4*Θ)
    eventMean μ passed (fun z => adderCellPairSquares c (lab z).1.val (lab z).2.val) ≤ Q →
    eventMean μ passed (fun z => Off (lab z)) ≤ O →
    expect μ (fun z => Tenergy (lab z)) ≤ Θ →
    rectOutputDivergence W c A B+entropyRV μ lab/p ≤ D →
    expect μ (fun z => Penergy (lab z)) ≤
      54*(27*(2*C)^2*M^2*β^2*D/p + (2/27:ℝ)*Q +
        (2*β)*Real.sqrt ((2*β*(n:ℝ))*O) +
        (4*β)*Real.sqrt (((2*β)^2*(n:ℝ))*(Θ/p)) +
        Real.sqrt (V/p)) + 2*E₁ := by
  intro μ lab passed p β M cV Penergy Off Tenergy E₁ E₂ V hQ hO hΘ hD
  have hμ : IsPMF μ := retainedJoint_isPMF W c hA hB
  have hp' : eventMass μ passed = p := retainedJoint_eventMass W c A B
  have hpEvent : 0 < eventMass μ passed := hp'.symm ▸ hp
  have hS := eventLaw_isPMF hμ passed hpEvent
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ
  have hM : 0 < M := by dsimp [M]; positivity
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hMC : 2*C ≤ M := by
    dsimp [M]
    nlinarith only [sq_nonneg (C-1/4)]
  let J (l : P.parts × S.parts) := l.1.val
  let K (l : P.parts × S.parts) := l.2.val
  let loss (l : P.parts × S.parts) := (2/27:ℝ)*adderCellPairSquares c (J l) (K l) +
      (2*β)*Real.sqrt ((2*β*(n:ℝ))*Off l) +
      (4*β)*Real.sqrt (((2*β)^2*(n:ℝ))*Tenergy l)
  have hMom₁ (l : P.parts × S.parts) : BinaryCellMomentBounds l.1.val
      (fun m => c.enc₁ m.val) (2*β) ((n:ℝ)^(3/4:ℝ)) :=
    binaryCellMomentBounds_of_partition P h₁ l.1.property
  have hMom₂ (l : P.parts × S.parts) : BinaryCellMomentBounds l.2.val
      (fun m => c.enc₂ m.val) (2*β) ((n:ℝ)^(3/4:ℝ)) :=
    binaryCellMomentBounds_of_partition S h₂ l.2.property
  have hR₁ (l : P.parts × S.parts) (i : Fin n) :
      adderRowSquare (adderCellRows₁ c (J l)) i ≤ (2*β)/4 := off_row_energy_le _ _ (hMom₁ l) i
  have hR₂ (l : P.parts × S.parts) (i : Fin n) :
      adderRowSquare (adderCellRows₂ c (K l)) i ≤ (2*β)/4 := off_row_energy_le _ _ (hMom₂ l) i
  have hrow (l : P.parts × S.parts) : (∑ i, adderRowSquare (adderCellRows₂ c (K l)) i) ≤ 2*β*n := by
    calc
      _ ≤ ∑ _i : Fin n, (2*β)/4 := sum_le_sum (fun i _ => hR₂ l i)
      _ ≤ _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; nlinarith only [mul_nonneg (Nat.cast_nonneg n) hβ₀]
  have hPmax (l : P.parts × S.parts) : Penergy l ≤ (2*β)^2*n := by
    unfold Penergy adderCellRowEnergy adderRowProductEnergy
    calc
      _ ≤ ∑ _i : Fin n, ((2*β)/4)^2 := by
        apply sum_le_sum
        intro i _
        exact (mul_le_mul (hR₁ l i) (hR₂ l i) (sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity)).trans_eq (by ring)
      _ ≤ _ := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        nlinarith only [mul_nonneg (sq_nonneg (2*β)) (Nat.cast_nonneg n)]
  have hoff (l : P.parts × S.parts) : 0 ≤ Off l := by
    unfold Off adderCellOffsetEnergy adderRowSquare
    exact sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  have hθ (l : P.parts × S.parts) : 0 ≤ Tenergy l := sum_nonneg fun _ _ => sq_nonneg _
  have hChoose (l : P.parts × S.parts) :
      ∃ tag : Fin n → Fin 3, Penergy l/27-loss l ≤
        expect (pairCellLaw W c A B P S l) (fun z => adderCellCubic r c (J l) (K l) tag z.2) := by
    obtain ⟨tag,h⟩ := adderCellCubic_mean_lower r c hA hB P S l (by positivity) (hMom₁ l) (hMom₂ l)
    refine ⟨tag,?_⟩
    have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hrow l) (hoff l))
    have h2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hPmax l) (hθ l))
    dsimp only [loss,Penergy,Off,Tenergy,J,K] at *
    have haux (x y : ℝ) : x*y=y*x := mul_comm x y
    rw [haux (adderCellOffsetEnergy c l.1.val l.2.val) (2*β*(n:ℝ))] at h1
    rw [haux (∑ i, (adderCellOffset c (B := B) l.1.val i)^2) ((2*β)^2*(n:ℝ))] at h2
    have h_1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*β by positivity)
    have h_2 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*β by positivity)
    linarith only [h,h_1,h_2]
  let tag (l : P.parts × S.parts) := Classical.choose (hChoose l)
  let qL := dist μ lab
  have hqL : IsPMF qL := hμ.dist _
  have hraw (l : P.parts × S.parts) (i : Fin n) (y : Y) :
      |adderCellAnchorRaw r c (J l) i y| ≤ 2*C :=
    adderCellAnchorRaw_bound r c (J l) (P.nonempty_of_mem_parts l.1.property) hC₀ hRead i y
  have hsides (l : P.parts × S.parts) : AdderCubicSideBounds r c (J l) (K l) (tag l) β M := by
    have ha := l.1.property
    have hb := l.2.property
    have hB₁ := (binaryCellVector_bounds l.1.val (P.nonempty_of_mem_parts ha)
      (fun m => c.enc₁ m.val) (rectInput₁ c A) (h₁.mgf_bound _ ha) (h₁.variance_bound _ ha)
      (h₁.covariance_bound _ ha)).1
    have hB₂ := (binaryCellVector_bounds l.2.val (S.nonempty_of_mem_parts hb)
      (fun m => c.enc₂ m.val) (rectInput₂ c B) (h₂.mgf_bound _ hb) (h₂.variance_bound _ hb)
      (h₂.covariance_bound _ hb)).1
    exact adderCubicSideBounds_of_codebook r c hA hB P S l (tag l) hβ hC₀
      (fun y => (hRead y).2) hB₁ hB₂
  have hMom (l : P.parts × S.parts) :
      expect (pairCellLaw W c A B P S l) (fun z =>
        adderCellCubicPenalty r c (J l) (K l) (tag l) z.2) ≤ M^2*β^2*Penergy l :=
    adderCell_compensation_mean_bound r c hA hB P S l (tag l) (hsides l)
  have hVarPoint (l : P.parts × S.parts) :
    variance (pairCellLaw W c A B P S l) (fun z =>
      adderCellCubic r c (J l) (K l) (tag l) z.2) ≤
      cV*((n:ℝ)*β^5 + (n:ℝ)*(n:ℝ)^(3/4:ℝ)*β^3 +
        (n:ℝ)*β^3*Off l + (n:ℝ)*β^4*Tenergy l) :=
    adderCellCubic_variance_le r c hA hB P S l (tag l) hβ hM.le
      (fun i y => (hraw l i y).trans hMC)
      (fun y => (hRead y).2.trans (by linarith only [hMC,hC₀]))
      (fun i y => adderCellAnchor_centered r c (J l) i y hA hB)
      (hMom₁ l) (hMom₂ l) (hsides l)
  have hTrans₁ : |eventMean μ passed (fun z => Penergy (lab z)) -
      expect μ (fun z => Penergy (lab z))| ≤ E₁ :=
    adderCellRowEnergy_transfer W c ht (zero_lt_one.trans_le hβ) P S h₁ h₂
  have hTrans₂ : |eventMean μ passed (fun z => Off (lab z)) -
      expect μ (fun z => Off (lab z))| ≤ E₂ :=
    adderCellOffsetEnergy_transfer W c ht (zero_lt_one.trans_le hβ) P S h₁
  have hOff : expect μ (fun z => Off (lab z)) ≤ O+E₂ := by
    have h := (abs_le.mp hTrans₂).1
    linarith only [h,hO]
  have hpull (f : P.parts × S.parts → ℝ) :
      expect qL f = expect μ (fun z => f (lab z)) := by
    simpa only [expect,mul_comm,qL] using sum_dist_mul μ lab f
  have hV : expect qL (fun l => variance (pairCellLaw W c A B P S l) (fun z =>
      adderCellCubic r c (J l) (K l) (tag l) z.2)) ≤ V := by
    calc
      _ ≤ expect qL (fun l => cV*((n:ℝ)*β^5+(n:ℝ)*(n:ℝ)^(3/4:ℝ)*β^3+
          (n:ℝ)*β^3*Off l+(n:ℝ)*β^4*Tenergy l)) :=
        expect_mono hqL.nonneg hVarPoint
      _ = cV*((n:ℝ)*β^5+(n:ℝ)*(n:ℝ)^(3/4:ℝ)*β^3+
          (n:ℝ)*β^3*expect μ (fun z => Off (lab z))+(n:ℝ)*β^4*expect μ (fun z => Tenergy (lab z))) := by
        rw [expect_const_mul]
        simp only [expect_add,expect_const hqL,expect_const_mul,hpull,expect_const hμ]
      _ ≤ V := by dsimp [V]; gcongr
  have hΘS : eventMean μ passed (fun z => Tenergy (lab z)) ≤ Θ/p := by
    have h := eventMean_nonneg_le hμ passed hpEvent (fun z => Tenergy (lab z)) (fun z => hθ (lab z))
    rw [hp'] at h
    exact h.trans (div_le_div_of_nonneg_right hΘ hp.le)
  have hOffSqrt : eventMean μ passed (fun z => Real.sqrt ((2*β*(n:ℝ))*Off (lab z))) ≤
      Real.sqrt ((2*β*(n:ℝ))*O) := by
    rw [← expect_eventLaw]
    refine (expect_sqrt_mul_le hS _ (by positivity)
      (fun z => hoff (lab z))).trans (Real.sqrt_le_sqrt ?_)
    rw [expect_eventLaw]
    exact mul_le_mul_of_nonneg_left hO (by positivity)
  have hThetaSqrt : eventMean μ passed (fun z =>
      Real.sqrt (((2*β)^2*(n:ℝ))*Tenergy (lab z))) ≤ Real.sqrt (((2*β)^2*(n:ℝ))*(Θ/p)) := by
    rw [← expect_eventLaw]
    refine (expect_sqrt_mul_le hS _ (by positivity)
      (fun z => hθ (lab z))).trans (Real.sqrt_le_sqrt ?_)
    rw [expect_eventLaw]
    exact mul_le_mul_of_nonneg_left hΘS (by positivity)
  have hLoss : eventMean μ passed (fun z => loss (lab z)) ≤ (2/27:ℝ)*Q +
      (2*β)*Real.sqrt ((2*β*(n:ℝ))*O) +
      (4*β)*Real.sqrt (((2*β)^2*(n:ℝ))*(Θ/p)) := by
    rw [← expect_eventLaw]
    simp only [loss,expect_add,expect_const_mul,expect_eventLaw]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hQ (by norm_num))
      (mul_le_mul_of_nonneg_left hOffSqrt (by positivity)))
      (mul_le_mul_of_nonneg_left hThetaSqrt (by positivity))
  have habs := adderCellRowEnergy_absorb r c hA hB hp P S tag loss
    (zero_lt_one.trans_le hβ) (show 0 < 2*C by linarith only [hC]) (sq_pos_of_pos hM)
    hraw hMom (fun l => Classical.choose_spec (hChoose l)) hV hTrans₁
  have hScale := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD
    (show 0 ≤ 27*(2*C)^2*M^2*β^2 by positivity)) hp.le
  change expect μ (fun z => Penergy (lab z)) ≤
    54*(27*(2*C)^2*M^2*β^2*(rectOutputDivergence W c A B+entropyRV μ lab/p)/p +
      eventMean μ passed (fun z => loss (lab z)) + Real.sqrt (V/p)) + 2*E₁ at habs
  linarith only [habs,hScale,hLoss]

end
end DMMAC
