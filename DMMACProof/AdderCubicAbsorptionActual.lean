import DMMACProof.AdderCubicCell
import DMMACProof.AdderCubicTransfer
import DMMACProof.AdderSuccessMean
import DMMACProof.AdderCorrelationAbsorption

/-! The finite absorption inequality with the actual retained code and labels. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {W : Channel Bool Bool Y} {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def adderCellCubicPenalty (r : BinaryAdderReadouts W) (c : Code Bool Bool Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (tag : Fin n → Fin 3) (y : Fin n → Y) : ℝ :=
  cubicColoredPenalty tag (adderCellSideReadout r c J K) (adderCellSideReadout r c J K)
    (adderCellRows₁ c J) (adderCellRows₂ c K) y

theorem adderCellCubicPenalty_nonneg (r : BinaryAdderReadouts W) (c : Code Bool Bool Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (tag : Fin n → Fin 3) (y : Fin n → Y) :
    0 ≤ adderCellCubicPenalty r c J K tag y := by
  unfold adderCellCubicPenalty cubicColoredPenalty
  exact sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

set_option maxHeartbeats 1600000 in
/-- Equation (Xi_final) and the subsequent absorption, with the variance
and the rectangle transfer error left as their exact finite inputs. -/
theorem adderCellRowEnergy_absorb (r : BinaryAdderReadouts W) (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (hp : 0 < rectSuccess W c A B)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (tag : P.parts × S.parts → Fin n → Fin 3) (loss : P.parts × S.parts → ℝ)
    {β C Cmom V E : ℝ} (hβ : 0 < β) (hC : 0 < C) (hCmom : 0 < Cmom)
    (hraw : ∀ l : P.parts × S.parts, ∀ i y, |adderCellAnchorRaw r c l.1.val i y| ≤ C)
    (hMom : ∀ l : P.parts × S.parts,
      expect (pairCellLaw W c A B P S l) (fun z =>
        adderCellCubicPenalty r c l.1.val l.2.val (tag l) z.2) ≤
        Cmom*β^2*adderCellRowEnergy c l.1.val l.2.val)
    (hMean : ∀ l : P.parts × S.parts,
      adderCellRowEnergy c l.1.val l.2.val/27-loss l ≤
      expect (pairCellLaw W c A B P S l) (fun z => adderCellCubic r c l.1.val l.2.val (tag l) z.2)) :
    let μ := retainedJoint W c A B
    let lab := retainedPairTags P S (Y := Y) (n := n)
    let Penergy := fun l : P.parts × S.parts => adderCellRowEnergy c l.1.val l.2.val
    let passed := retainedSuccess c A B
    let p := rectSuccess W c A B
    (expect (InfoTheory.dist μ lab) (fun l =>
      variance (pairCellLaw W c A B P S l) (fun z => adderCellCubic r c l.1.val l.2.val (tag l) z.2)) ≤ V) →
    (|eventMean μ passed (fun z => Penergy (lab z)) - expect μ (fun z => Penergy (lab z))| ≤ E) →
    expect μ (fun z => Penergy (lab z)) ≤
      54*(27*C^2*Cmom*β^2*(rectOutputDivergence W c A B+entropyRV μ lab/p)/p +
        eventMean μ passed (fun z => loss (lab z)) + Real.sqrt (V/p)) + 2*E := by
  intro μ lab Penergy passed p hVar hTransfer
  let G (l : P.parts × S.parts) (z : RectangleObservation A B Y n) :=
    adderCellCubic r c l.1.val l.2.val (tag l) z.2
  let U (l : P.parts × S.parts) (z : RectangleObservation A B Y n) :=
    adderCellCubicPenalty r c l.1.val l.2.val (tag l) z.2
  let M (l : P.parts × S.parts) := expect (pairCellLaw W c A B P S l) (G l)
  have hμ : IsPMF μ := retainedJoint_isPMF W c hA hB
  have hp' : eventMass μ passed = p := retainedJoint_eventMass W c A B
  have hpEvent : 0 < eventMass μ passed := hp'.symm ▸ hp
  have hpost := eventLaw_isPMF hμ passed hpEvent
  have hUpper (τ : ℝ) (_ : 0 < τ) :
      τ*eventMean μ passed (fun z => G (lab z) z) -
        τ^2*C^2*eventMean μ passed (fun z => U (lab z) z)/2 ≤
          rectOutputDivergence W c A B + entropyRV μ lab/p := by
    have hh := retained_cubic_DV W c hA hB hp lab tag
      (fun l => adderCellAnchorRaw r c l.1.val)
      (fun l => adderCellSideReadout r c l.1.val l.2.val)
      (fun l => adderCellSideReadout r c l.1.val l.2.val)
      (fun l => adderCellRows₁ c l.1.val) (fun l => adderCellRows₂ c l.2.val) hC.le hraw τ
    change eventMean μ passed (fun z => τ*G (lab z) z - (τ^2*C^2/2)*U (lab z) z) ≤ _ at hh
    rw [← expect_eventLaw,expect_sub,expect_const_mul,expect_const_mul,expect_eventLaw,expect_eventLaw] at hh
    linarith only [hh]
  have hULift : expect μ (fun z => U (lab z) z) ≤ Cmom*β^2*expect μ (fun z => Penergy (lab z)) := by
    have hh := expect_label_rows hμ lab id U
    simp only [id_eq] at hh
    change expect μ (fun z => U (lab z) z) =
      ∑ l, dist μ lab l*expect (pairCellLaw W c A B P S l) (U l) at hh
    rw [hh]
    have hproj : expect μ (fun z => Penergy (lab z)) = expect (dist μ lab) Penergy := by
      simpa only [expect,mul_comm] using (sum_dist_mul μ lab Penergy).symm
    rw [hproj,← expect_const_mul]
    unfold expect
    apply sum_le_sum
    intro l _
    simpa only [expect,mul_comm] using
      mul_le_mul_of_nonneg_left (hMom l) ((hμ.dist lab).nonneg l)
  have hU : eventMean μ passed (fun z => U (lab z) z) ≤
      Cmom*β^2*expect μ (fun z => Penergy (lab z))/p := by
    have hh := eventMean_nonneg_le hμ passed hpEvent (fun z => U (lab z) z)
      (fun z => adderCellCubicPenalty_nonneg r c _ _ _ z.2)
    rw [hp'] at hh
    exact hh.trans (div_le_div_of_nonneg_right hULift hp.le)
  have hM : eventMean μ passed (fun z => Penergy (lab z))/27 -
      eventMean μ passed (fun z => loss (lab z)) ≤ eventMean μ passed (fun z => M (lab z)) := by
    have he := expect_mono hpost.nonneg (fun z => hMean (lab z))
    change expect (eventLaw μ passed) (fun z => Penergy (lab z)/27-loss (lab z)) ≤
      expect (eventLaw μ passed) (fun z => M (lab z)) at he
    simp only [div_eq_inv_mul,expect_sub,expect_const_mul,expect_eventLaw] at he ⊢
    exact he
  have hV := eventMean_lower_of_label_variance hμ passed hpEvent lab G
  rw [hp'] at hV
  change eventMean μ passed (fun z => M (lab z)) -
      Real.sqrt (expect (dist μ lab) (fun l => variance (pairCellLaw W c A B P S l) (G l))/p) ≤
    eventMean μ passed (fun z => G (lab z) z) at hV
  have hs := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hVar hp.le)
  have hLower : eventMean μ passed (fun z => Penergy (lab z))/27 -
      (eventMean μ passed (fun z => loss (lab z)) + Real.sqrt (V/p)) ≤
      eventMean μ passed (fun z => G (lab z) z) := by linarith only [hM,hV,hs]
  have ha := adder_row_energy_absorb hp hβ (sq_pos_of_pos hC) hCmom hUpper hLower hU hTransfer
  change _ ≤ 54*(27*C^2*Cmom*β^2*(rectOutputDivergence W c A B+entropyRV μ lab/p)/p +
      eventMean μ passed (fun z => loss (lab z)) + Real.sqrt (V/p)) + 2*E
  linarith only [ha]

end
end DMMAC
