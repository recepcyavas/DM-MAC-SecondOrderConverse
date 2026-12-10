import DMMACProof.MACSmoothedMean
import DMMACProof.PartCTestingCell
import DMMACProof.PartCCellSelectionMAC

/-! The smoothed cell reference statistics, their first moments, and their laws. -/
namespace DMMAC
open InfoTheory MeasureTheory
open Finset hiding expect
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def smoothCellInfoDensity (W : Channel X₁ X₂ Y) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ)
    (c : Code X₁ X₂ Y n M₁ M₂) (J : Finset A) (K : Finset B) (t : Fin n)
    (z : RectangleObservation A B Y n) (k : Fin 2) : ℝ :=
  smoothInfoDensity W n (cellInput₁ c J t) s₁ (cellInput₂ c K t) s₂
    ((c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t),z.2 t) k

def smoothCellInfoDensitySum (W : Channel X₁ X₂ Y) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ)
    (c : Code X₁ X₂ Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (z : RectangleObservation A B Y n) (k : Fin 2) : ℝ :=
  ∑ t, smoothCellInfoDensity W s₁ s₂ c J K t z k

def smoothCellZeta (W : Channel X₁ X₂ Y) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ)
    (c : Code X₁ X₂ Y n M₁ M₂)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (z : RectangleObservation A B Y n) (k : Fin 2) : ℝ :=
  (smoothCellInfoDensitySum W s₁ s₂ c l.1.val l.2.val z k -
    expect (pairCellLaw W c A B P S l)
      (fun u => smoothCellInfoDensitySum W s₁ s₂ c l.1.val l.2.val u k)) / Real.sqrt (n : ℝ)

def smoothCellTestThreshold (W : Channel X₁ X₂ Y) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ)
    (c : Code X₁ X₂ Y n M₁ M₂)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (k : Fin 2) : ℝ :=
  (cellTestLogSize l.1.val l.2.val k - Real.log (n : ℝ) -
    expect (pairCellLaw W c A B P S l)
      (fun z => smoothCellInfoDensitySum W s₁ s₂ c l.1.val l.2.val z k)) / Real.sqrt (n : ℝ)

def smoothCellZetaLaw (W : Channel X₁ X₂ Y) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ)
    (c : Code X₁ X₂ Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  finiteVectorLaw (pairCellLaw W c A B P S l) (pairCellLaw_isPMF W c A B hA hB P S l)
    (fun z => WithLp.toLp 2 (smoothCellZeta W s₁ s₂ c P S l z))

def smoothCellMeanBias (n : ℕ) : ℝ := -Real.log (1-smoothingWeight n)

theorem smoothCellMeanBias_eq_log_inv (n : ℕ) :
    smoothCellMeanBias n = Real.log (1/(1-smoothingWeight n)) := by
  rw [smoothCellMeanBias,one_div,Real.log_inv]

theorem smoothCellMeanBias_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ smoothCellMeanBias n := by
  unfold smoothCellMeanBias
  exact neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr (smoothingWeight_le_one hn))
    (sub_le_self _ (smoothingWeight_nonneg n)))

theorem smoothCell_letter_mean (W : Channel X₁ X₂ Y) (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ)
    (c : Code X₁ X₂ Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (t : Fin n) (k : Fin 2) :
    expect (pairCellLaw W c A B P S l)
      (fun z => smoothCellInfoDensity W s₁ s₂ c l.1.val l.2.val t z k) =
      ∑ xy, macJoint (cellInput₁ c l.1.val t) (cellInput₂ c l.2.val t) W.transition xy *
        smoothInfoDensity W n (cellInput₁ c l.1.val t) s₁ (cellInput₂ c l.2.val t) s₂ xy k := by
  let obs := fun z : RectangleObservation A B Y n =>
    ((c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t),z.2 t)
  let g := fun xy => smoothInfoDensity W n (cellInput₁ c l.1.val t) s₁ (cellInput₂ c l.2.val t) s₂ xy k
  let μ := pairCellLaw W c A B P S l
  calc
    _ = ∑ z, μ z * g (obs z) := sum_congr rfl (fun z _ => mul_comm _ _)
    _ = ∑ xy, InfoTheory.dist μ obs xy * g xy := (sum_dist_mul μ obs g).symm
    _ = _ := by
      change ∑ xy, InfoTheory.dist (pairCellLaw W c A B P S l) _ xy * g xy = _
      rw [pairCell_letter_dist W c hA hB P S l t]

/-- The weighted cell mean exceeds the unsmoothed capacity bound by at most
the sum of the one-letter smoothing biases. -/
theorem smoothCellInfoDensitySum_weighted_mean_le (W : Channel X₁ X₂ Y)
    (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (c : Code X₁ X₂ Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (α : Set.Ioc (0 : ℝ) 1) (hn : 2 ≤ n) :
    let μ := pairCellLaw W c A B P S l
    (1 - α.1) * expect μ (fun z => smoothCellInfoDensitySum W s₁ s₂ c l.1.val l.2.val z 0) +
      α.1 * expect μ (fun z => smoothCellInfoDensitySum W s₁ s₂ c l.1.val l.2.val z 1) ≤
      (n : ℝ) * weightedCapacity W α + (n : ℝ) * smoothCellMeanBias n := by
  dsimp only [smoothCellInfoDensitySum]
  rw [expect_sum,expect_sum,mul_sum,mul_sum,← sum_add_distrib]
  let θ := weightedCapacity W α + smoothCellMeanBias n
  have hsum : (∑ _ : Fin n, θ) =
      (n : ℝ) * weightedCapacity W α + (n : ℝ) * smoothCellMeanBias n := by
    rw [show (∑ _ : Fin n, θ) = (n : ℝ) * θ by simp]
    unfold θ
    ring
  rw [← hsum]
  apply sum_le_sum (s := (univ : Finset (Fin n)))
  intro t _
  have hp := cellInput₁_isPMF c (P.nonempty_of_mem_parts l.1.property) t
  have hq := cellInput₂_isPMF c (S.nonempty_of_mem_parts l.2.property) t
  rw [smoothCell_letter_mean W s₁ s₂ c hA hB P S l,smoothCell_letter_mean W s₁ s₂ c hA hB P S l]
  let p := cellInput₁ c l.1.val t
  let q := cellInput₂ c l.2.val t
  let d := smoothCellMeanBias n
  let m (k : Fin 2) := ∑ z, macJoint p q W.transition z * smoothInfoDensity W n p s₁ q s₂ z k
  have hm₁ : m 0 ≤ macInfo₁ p q W.transition+d := by
    have h := (smoothInfoDensity_mean_bias W hn hp hq hs₁ hs₂ 0).2
    change m 0 - macInfo₁ p q W.transition ≤ d at h
    linarith only [h]
  have hm₂ : m 1 ≤ macInfo₁₂ p q W.transition+d := by
    have h := (smoothInfoDensity_mean_bias W hn hp hq hs₁ hs₂ 1).2
    change m 1 - macInfo₁₂ p q W.transition ≤ d at h
    linarith only [h]
  change (1-α.1)*m 0+α.1*m 1 ≤ weightedCapacity W α+d
  calc
    _ ≤ (1-α.1)*(macInfo₁ p q W.transition+d)+α.1*(macInfo₁₂ p q W.transition+d) :=
      add_le_add (mul_le_mul_of_nonneg_left hm₁ (sub_nonneg.mpr α.2.2))
        (mul_le_mul_of_nonneg_left hm₂ α.2.1.le)
    _ = productObjective W α.1 p q+d := by unfold productObjective; ring
    _ ≤ _ := add_le_add (productObjective_le_weightedCapacity W α hp hq) le_rfl

end
end DMMAC
