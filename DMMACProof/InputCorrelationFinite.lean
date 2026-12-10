import DMMACProof.CellBadPositions
import DMMACProof.CellInputEnergy
import DMMACProof.SuccessMessageEnergy
import DMMACProof.CodebookPartitionBounds

/-! The finite inequality behind Lemma 8, including removal of success conditioning. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

def cellInputEnergy {M X : Type*} [Fintype M] [Fintype X] {n : ℕ}
    (J : Finset M) (word : M → Fin n → X) (p : Fin n → X → ℝ) : ℝ :=
  quadFrobSq (offBlock (cellCov J (centeredIndicatorStack word p)))

theorem cellInputEnergy_bound {M X : Type*} [Fintype M] [Fintype X] {n : ℕ}
    (J : Finset M) (hJ : J.Nonempty) (word : M → Fin n → X) (p : Fin n → X → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (h : CellCovBound β J (centeredIndicatorStack word p)) :
    cellInputEnergy J word p ≤ 2*β*n := by
  unfold cellInputEnergy
  let K := cellCov J (centeredIndicatorStack word p)
  change quadFrobSq (offBlock K) ≤ _
  refine (quadFrobSq_offBlock_le K).trans ?_
  rw [quadFrobSq_blocks]
  calc
    _ ≤ ∑ _t : Fin n, 2*β := sum_le_sum fun t _ => cellCov_row_blocks J hJ word p hβ h t
    _ = _ := by simp [mul_comm]

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

set_option maxHeartbeats 1200000 in
/-- A finite bound on the sum of the two unconditional input energies. -/
theorem inputCorrelation_finite (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂) (hrank : outputRankCondition W p₁ p₂)
    (htwo : twoUseCondition W p₁ p₂) :
    ∃ r > 0, ∃ b > 0, ∀ {n M₁ M₂ : ℕ} (c : Code X₁ X₂ Y n M₁ M₂)
      (A : Finset (Fin M₁)) (B : Finset (Fin M₂)), A.Nonempty → B.Nonempty →
      0 < rectSuccess W c A B → 0 < 2*rectBeta n*(n:ℝ) →
      rectProductTestBound W c A B (rectEta n) →
    ∀ (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
      {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ : ℝ},
      CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P →
      CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S →
      let μ := retainedJoint W c A B
      let p := rectSuccess W c A B
      let E₁ := fun z : RectangleObservation A B Y n => cellInputEnergy (P.part z.1.1)
        (fun i : A => c.enc₁ i.val) (rectInput₁ c A)
      let E₂ := fun z : RectangleObservation A B Y n => cellInputEnergy (S.part z.1.2)
        (fun j : B => c.enc₂ j.val) (rectInput₂ c B)
      let E := fun z : RectangleObservation A B Y n =>
        quadFrobSq (outputOffCov W c A B P S (retainedPairTags P S z))
      let s := retainedSuccess c A B
      let T₀ := (badPositions p₁ p₂ (rectInput₁ c A) (rectInput₂ c B) (r/2)).card
      expect μ E₁ + expect μ E₂ ≤
        b*eventMean μ s E + 8*rectBeta n*((T₀:ℝ) + (4/r^2)*(2*KΦ*rectDelta n/p)) +
          16*rectBeta n*rectDelta n/p := by
  obtain ⟨r,hr,b,hb,H⟩ := cell_input_output_energy W hp₁ hp₂ hrank htwo
  refine ⟨r,hr,b,hb,?_⟩
  intro n M₁ M₂ c A B hA hB hp hU ht P S L₁ L₂ KH KΦ h₁ h₂ μ p E₁ E₂ E s T₀
  let β := rectBeta n
  let U := 2*β*(n:ℝ)
  have hβ : 0 ≤ β := by
    by_contra! h
    nlinarith only [hU,mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  let p₁' (i : A) := ‖cellMean (P.part i)
    (centeredIndicatorStack (fun j : A => c.enc₁ j.val) (rectInput₁ c A))‖^2
  let p₂' (i : B) := ‖cellMean (S.part i)
    (centeredIndicatorStack (fun j : B => c.enc₂ j.val) (rectInput₂ c B))‖^2
  let bcount (z : RectangleObservation A B Y n) :=
    ((cellBadPositions c (P.part z.1.1) (S.part z.1.2) p₁ p₂ r).card:ℝ)
  let g (z : RectangleObservation A B Y n) := p₁' z.1.1+p₂' z.1.2
  have hμ := retainedJoint_isPMF W c hA hB
  have hp' : 0 < eventMass μ s := (retainedJoint_eventMass W c A B).symm ▸ hp
  have hpost := eventLaw_isPMF hμ s hp'
  let post := eventLaw μ s
  have hpoint (z : RectangleObservation A B Y n) :
      E₁ z + E₂ z ≤ b*E z+8*β*bcount z :=
    H c A B hA hB P S (retainedPairTags P S z) β hβ
      (h₁.covariance_bound _ (cellLabel P z.1.1).property)
      (h₂.covariance_bound _ (cellLabel S z.1.2).property)
  have hbc (z : RectangleObservation A B Y n) : bcount z ≤ (T₀:ℝ)+(4/r^2)*g z :=
    cellBadPositions_bound c _ _ (P.part_nonempty.2 (mem_univ z.1.1))
      (S.part_nonempty.2 (mem_univ z.1.2)) p₁ p₂ hr
  let : Nonempty A := hA.coe_sort
  let : Nonempty B := hB.coe_sort
  have hg₁ : expect μ (fun z => p₁' z.1.1) ≤ KΦ*rectDelta n := by
    have h : expect μ (fun z => p₁' z.1.1) = expect (InfoTheory.dist μ (fun z => z.1.1)) p₁' := by
      simpa only [expect,mul_comm] using (sum_dist_mul μ (fun z => z.1.1) p₁').symm
    rw [h,firstRetainedMessage_uniform W c A B hB]
    simpa only [p₁',uniform_cell_conditional_mean] using h₁.mean_le
  have hg₂ : expect μ (fun z => p₂' z.1.2) ≤ KΦ*rectDelta n := by
    have h : expect μ (fun z => p₂' z.1.2) = expect (InfoTheory.dist μ (fun z => z.1.2)) p₂' := by
      simpa only [expect,mul_comm] using (sum_dist_mul μ (fun z => z.1.2) p₂').symm
    rw [h,secondRetainedMessage_uniform W c A B hA]
    simpa only [p₂',uniform_cell_conditional_mean] using h₂.mean_le
  have hg : expect post g ≤ 2*KΦ*rectDelta n/p := by
    have hs := eventMean_nonneg_le hμ s hp' g (fun z => add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [← expect_eventLaw,retainedJoint_eventMass] at hs
    refine hs.trans (div_le_div_of_nonneg_right ?_ hp.le)
    unfold g
    rw [expect_add]
    linarith only [hg₁,hg₂]
  have he := expect_mono hpost.nonneg hpoint
  rw [expect_add,expect_add,expect_const_mul,expect_const_mul] at he
  have hcount := expect_mono hpost.nonneg hbc
  rw [expect_add,expect_const hpost,expect_const_mul] at hcount
  have hcomb : expect post E₁+expect post E₂ ≤
      b*eventMean μ s E+8*β*((T₀:ℝ)+(4/r^2)*(2*KΦ*rectDelta n/p)) := by
    rw [← expect_eventLaw]
    refine he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hcount.trans ?_) (by positivity)))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity))
  have hU₁ (i : A) : |cellInputEnergy (P.part i) (fun j : A => c.enc₁ j.val) (rectInput₁ c A)| ≤ U := by
    apply (abs_of_nonneg (show 0 ≤ cellInputEnergy _ _ _ from quadFrobSq_nonneg _)).trans_le
    exact cellInputEnergy_bound _ (P.part_nonempty.2 (mem_univ i)) _ _ hβ
      (h₁.covariance_bound _ (cellLabel P i).property)
  have hU₂ (j : B) : |cellInputEnergy (S.part j) (fun i : B => c.enc₂ i.val) (rectInput₂ c B)| ≤ U := by
    apply (abs_of_nonneg (show 0 ≤ cellInputEnergy _ _ _ from quadFrobSq_nonneg _)).trans_le
    exact cellInputEnergy_bound _ (S.part_nonempty.2 (mem_univ j)) _ _ hβ
      (h₂.covariance_bound _ (cellLabel S j).property)
  have hp₁' := (abs_le.mp ((retained_single_user_test W c ht hU).1 _ hU₁)).1
  have hp₂' := (abs_le.mp ((retained_single_user_test W c ht hU).2 _ hU₂)).1
  rw [← expect_eventLaw] at hp₁' hp₂'
  change -(U*(4*rectEta n/p)) ≤ expect post E₁ - expect μ E₁ at hp₁'
  change -(U*(4*rectEta n/p)) ≤ expect post E₂ - expect μ E₂ at hp₂'
  have hscale : 2*(U*(4*rectEta n/p)) = 16*β*rectDelta n/p := by
    rw [← n_mul_rectEta]
    dsimp [U]
    ring
  linarith only [hp₁',hp₂',hcomb,hscale]

end
end DMMAC
