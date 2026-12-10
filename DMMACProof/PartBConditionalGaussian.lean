import DMMACProof.MACGaussianNoise
import DMMACProof.InteractionComparison
import DMMACProof.LabelQuadratic

/-! Averaging the characteristic-function comparison under the actual retained law. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def projectedCellInteraction (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (u : Fin 2 → ℝ) (m : A × B) : ℝ :=
  (∑ k, u k * cellInteractionRawMessage W c J K m k) /
    Real.sqrt (n:ℝ)

def projectedRectNoise (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (u : Fin 2 → ℝ) (z : RectangleObservation A B Y n) : ℝ :=
  (∑ k, u k * rectNoiseRaw W c z k)/Real.sqrt (n:ℝ)

private theorem gaussianCF_add (a b : ℝ) :
    gaussianCF (a+b) = gaussianCF a * gaussianCF b := by
  unfold gaussianCF
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The finite averaging step in Lemma 10. This identifies the errors that
must tend to zero to obtain the projected Gaussian limit within cells. -/
theorem partB_average_characteristic (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) (u : Fin 2 → ℝ)
    (vJ vN δ : ℝ) (hJ : 0 ≤ vJ) (hN : 0 ≤ vN) (hδ : 0 ≤ δ)
    (v : P.parts × S.parts → ℝ) (hv : ∀ l, 0 ≤ v l)
    (H : ∀ l : P.parts × S.parts, v l ≤ vJ+1 →
      ‖expectComplex (prodDist (cellUniform l.1.val) (cellUniform l.2.val))
            (fun m => cf (projectedCellInteraction W c l.1.val l.2.val u m)) - gaussianCF (v l)‖ ≤ δ) :
    let μ := retainedJoint W c A B
    let L := retainedPairTags P S (Y := Y) (n := n)
    let N := projectedRectNoise W c u
    let noiseError := fun z : RectangleObservation A B Y n =>
      ‖expectComplex (W.blockLaw (c.enc₁ z.1.1.val) (c.enc₂ z.1.2.val))
        (fun y => cf (N (z.1,y))) - gaussianCF vN‖
    expect (InfoTheory.dist μ L) (fun l =>
      ‖expectComplex (pairCellLaw W c A B P S l) (fun z =>
        cf (projectedCellInteraction W c l.1.val l.2.val u z.1 + N z)) -
        gaussianCF (vJ+vN)‖) ≤
      expect μ noiseError + δ + (5/2:ℝ)*expect (InfoTheory.dist μ L) (fun l => |v l-vJ|) := by
  intro μ L N noiseError
  let row := fun m : A × B => W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val)
  let inputLaw := fun l : P.parts × S.parts => prodDist (cellUniform l.1.val) (cellUniform l.2.val)
  let J := fun (l : P.parts × S.parts) => projectedCellInteraction W c l.1.val l.2.val u
  let φ := fun l => expectComplex (inputLaw l) (fun m => cf (J l m))
  let ψ := fun l => expect (inputLaw l) (fun m => ‖expectComplex (row m) (fun y => cf (N (m,y))) - gaussianCF vN‖)
  have hInput (l) : IsPMF (inputLaw l) :=
    (cellUniform_isPMF _ (P.nonempty_of_mem_parts l.1.property)).prodDist
      (cellUniform_isPMF _ (S.nonempty_of_mem_parts l.2.property))
  have hφ (l) : ‖φ l‖ ≤ 1 :=
    (norm_expectComplex_le (hInput l) _).trans_eq (by simp [norm_cf,expect_const (hInput l)])
  let pL := InfoTheory.dist μ L
  have hμ : IsPMF μ := retainedJoint_isPMF W c hA hB
  have hpL := hμ.dist L
  have hRow (l : P.parts × S.parts) :
      ‖expectComplex (pairCellLaw W c A B P S l) (fun z => cf (J l z.1 + N z)) -
        gaussianCF (vJ+vN)‖ ≤ ψ l + ‖φ l-gaussianCF vJ‖ := by
    rw [pairCellLaw_eq_joint W c A B hA hB,gaussianCF_add]
    exact joint_charFun_split (inputLaw l) (hInput l) row (J l) (fun m y => N (m,y))
      (gaussianCF vJ) (gaussianCF vN) (gaussianCF_norm_le hN)
  have hψ (l : P.parts × S.parts) : ψ l =
      expect (pairCellLaw W c A B P S l) noiseError := by
    rw [pairCellLaw_eq_joint W c A B hA hB,finite_joint_expect]
    apply congrArg (expect (inputLaw l))
    funext m
    rw [show (fun y => noiseError (m,y)) =
      fun _ => ‖expectComplex (row m) (fun y => cf (N (m,y))) - gaussianCF vN‖ from rfl,
      expect_const (W.blockLaw_isPMF _ _)]
  have havg : expect pL ψ = expect μ noiseError := by
    have h := expect_label_rows hμ L id (fun _ => noiseError)
    simp only [id_eq] at h
    calc
      _ = ∑ l, InfoTheory.dist μ L l*expect (condDist μ id L l) noiseError := by
        unfold expect
        apply sum_congr rfl
        intro l _
        rw [hψ l,mul_comm]
        rfl
      _ = _ := h.symm
  have hi := interaction_comparison hpL φ hφ v hv vJ δ hJ hδ H
  refine (expect_mono hpL.nonneg hRow).trans ?_
  rw [expect_add,havg]
  linarith only [hi]

end
end DMMAC
