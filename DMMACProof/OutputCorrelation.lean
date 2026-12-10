import DMMACProof.PairCellObservation
import DMMACProof.PartitionCodeword
import DMMACProof.BlockMatrices
import DMMACProof.MemorylessMoments

/-! The output statistic in (97) and its exact mean within a cell pair. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

/-- The second moment of a vector is its covariance plus the outer product of its mean. -/
theorem expect_quadEval {Ω d : Type*} [Fintype Ω] [Fintype d]
    (p : Ω → ℝ) (V : Ω → EuclideanSpace ℝ d) (Q : Matrix d d ℝ) :
    expect p (fun z => quadEval Q (V z)) =
      quadPair Q (finiteCovariance p (fun z i => V z i)) +
      quadEval Q (WithLp.toLp 2 fun i => expect p (fun z => V z i)) := by
  calc
    _ = ∑ ij : d × d, expect p (fun z => Q ij.1 ij.2 * (V z ij.1 * V z ij.2)) :=
      expect_sum p univ _
    _ = ∑ ij : d × d, Q ij.1 ij.2 * expect p (fun z => V z ij.1 * V z ij.2) := by
      simp only [expect_const_mul]
    _ = _ := by
      unfold quadEval quadPair quadOuter finiteCovariance
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro ij _
      simp only [Matrix.of_apply]
      ring

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

variable (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
  (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
  (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
  (l : P.parts × S.parts)

/-- Centering uses the full retained-rectangle output law at each time. -/
def outputIndicator (y : Fin n → Y) : EuclideanSpace ℝ (Fin n × Y) :=
  centeredIndicatorStack id (fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)) y

def outputMeanShift : EuclideanSpace ℝ (Fin n × Y) :=
  WithLp.toLp 2 fun i => expect (pairCellLaw W c A B P S l) (fun z => outputIndicator W c A B z.2 i)

def outputOffCov : Matrix (Fin n × Y) (Fin n × Y) ℝ :=
  offBlock (finiteCovariance (pairCellLaw W c A B P S l) (fun z i => outputIndicator W c A B z.2 i))

def outputGamma (y : Fin n → Y) : ℝ :=
  quadEval (outputOffCov W c A B P S l) (outputIndicator W c A B y)

theorem outputOffCov_symm : (outputOffCov W c A B P S l).IsSymm := by
  apply offBlock_symm
  ext i j
  simp only [Matrix.transpose_apply, finiteCovariance, Matrix.of_apply]
  simp_rw [mul_comm]

theorem cellGamma_mean :
    expect (pairCellLaw W c A B P S l) (fun z => outputGamma W c A B P S l z.2) =
      quadFrobSq (outputOffCov W c A B P S l) +
        quadEval (outputOffCov W c A B P S l) (outputMeanShift W c A B P S l) := by
  unfold outputGamma
  rw [expect_quadEval]
  exact congrArg (fun a => a + quadEval _ (outputMeanShift W c A B P S l)) (quadPair_offBlock_self _)

/-- Coordinatewise, the shift is the difference of the two output laws. -/
theorem outputMeanShift_apply (hA : A.Nonempty) (hB : B.Nonempty) (t : Fin n) (a : Y) :
    outputMeanShift W c A B P S l (t,a) =
      outputLaw W (cellSymbolPMF l.1.val (fun i => c.enc₁ i.val) t)
        (cellSymbolPMF l.2.val (fun j => c.enc₂ j.val) t) a -
      outputLaw W (rectInput₁ c A t) (rectInput₂ c B t) a := by
  change expect _ (fun z : RectangleObservation A B Y n =>
    (if z.2 t = a then (1:ℝ) else 0) - _) = _
  rw [expect_sub, expect_const (pairCellLaw_isPMF W c A B hA hB P S l)]
  congr 1
  rw [← pairCell_output_dist W c A B hA hB P S l t]
  unfold InfoTheory.dist expect
  apply sum_congr rfl
  intro z _
  by_cases h : z.2 t = a <;> simp [h]

end
end DMMAC
