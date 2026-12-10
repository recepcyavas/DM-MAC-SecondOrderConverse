import DMMACProof.PartCReferenceShift
import DMMACProof.ProductVariance

/-! Centered cell information is the interaction, output noise, and two controlled errors. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

private def unitVector {I : Type*} (i : I) : I → ℝ := fun j => if i = j then 1 else 0

private def bilinear {I J : Type*} [Fintype I] [Fintype J]
    (H : I → J → ℝ) (p : I → ℝ) (q : J → ℝ) : ℝ :=
  ∑ a, ∑ b, p a * H a b * q b

private theorem bilinear_sub_left {I J : Type*} [Fintype I] [Fintype J]
    (H : I → J → ℝ) (p p' : I → ℝ) (q : J → ℝ) :
    bilinear H (p-p') q = bilinear H p q - bilinear H p' q := by
  simp [bilinear,sub_mul,sum_sub_distrib]

private theorem bilinear_sub_right {I J : Type*} [Fintype I] [Fintype J]
    (H : I → J → ℝ) (p : I → ℝ) (q q' : J → ℝ) :
    bilinear H p (q-q') = bilinear H p q - bilinear H p q' := by
  simp [bilinear,mul_sub,sum_sub_distrib]

private theorem bilinear_at_left {I J : Type*} [Fintype I] [Fintype J]
    (H : I → J → ℝ) (a : I) (q : J → ℝ) :
    bilinear H (unitVector a) q = ∑ b, H a b*q b := by
  simp [bilinear,unitVector,ite_mul,sum_ite_irrel]

private theorem bilinear_at_right {I J : Type*} [Fintype I] [Fintype J]
    (H : I → J → ℝ) (p : I → ℝ) (b : J) :
    bilinear H p (unitVector b) = ∑ a, p a*H a b := by
  simp [bilinear,unitVector,mul_ite]

private theorem mean_minus_interaction {I J : Type*} [Fintype I] [Fintype J]
    (H : I → J → ℝ) (a : I) (b : J) (p : I → ℝ) (q : J → ℝ) :
    H a b - bilinear H (unitVector a-p) (unitVector b-q) =
      (∑ d, H a d*q d)+(∑ d, p d*H d b)-bilinear H p q := by
  rw [bilinear_sub_left,bilinear_sub_right,bilinear_sub_right,
    bilinear_at_right,bilinear_at_right,bilinear_at_left]
  simp [unitVector,ite_mul]
  ring

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def cellReferenceResidualSum (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (z : RectangleObservation A B Y n) (k : Fin 2) : ℝ :=
  ∑ t, cellReferenceResidual W c J K t (c.enc₁ z.1.1.val t) (c.enc₂ z.1.2.val t) (z.2 t) k

private theorem codeScore₁_eq (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (i : A) (k : Fin 2) :
    codeScore₁ W c A B i k =
      ∑ t, ∑ b, rectDensityMean W c A B t (c.enc₁ i.val t) b k * rectInput₂ c B t b := rfl

private theorem codeScore₂_eq (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (j : B) (k : Fin 2) :
    codeScore₂ W c A B j k =
      ∑ t, ∑ a, rectInput₁ c A t a * rectDensityMean W c A B t a (c.enc₂ j.val t) k := by
  simp_rw [codeScore₂,meanGivenSecond,rectDensityMean,expect]
  simp only [mul_comm (rectInput₁ c A _ _)]

/-- The pointwise decomposition before centering. The omitted term is a
constant of the pair of cells, independent of the messages and output. -/
theorem cellReference_decompose (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (z : RectangleObservation A B Y n) (k : Fin 2) :
    cellInfoDensitySum W c J K z k =
      (cellInteractionRaw W c J K z k + rectNoiseRaw W c z k) +
      (codeScore₁ W c A B z.1.1 k + codeScore₂ W c A B z.1.2 k) +
      cellReferenceResidualSum W c J K z k -
      ∑ t, ∑ a, ∑ b, cellInput₁ c J t a * rectDensityMean W c A B t a b k * cellInput₂ c K t b := by
  rw [codeScore₁_eq,codeScore₂_eq]
  simp only [cellInfoDensitySum,cellInteractionRaw,cellInteractionRawMessage,rectNoiseRaw,cellReferenceResidualSum,
    ← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  let H := fun a b => rectDensityMean W c A B t a b k
  let a := c.enc₁ z.1.1.val t
  let b := c.enc₂ z.1.2.val t
  let p := cellInput₁ c J t
  let q := cellInput₂ c K t
  let p₀ := rectInput₁ c A t
  let q₀ := rectInput₂ c B t
  let d := rectDensity W c A B t z k
  let e := cellInfoDensity W c J K t z k
  change e = (bilinear H (unitVector a-p) (unitVector b-q) + (d-H a b)) +
    ((∑ b', H a b'*q₀ b') + (∑ a', p₀ a'*H a' b)) +
    ((e-d) + (∑ b', (q b'-q₀ b')*H a b') + ∑ a', (p a'-p₀ a')*H a' b) -
    bilinear H p q
  rw [show (∑ b', (q b'-q₀ b') * H a b') = (∑ b', H a b'*q b') - ∑ b', H a b'*q₀ b' by
    simp [sub_mul,sum_sub_distrib,mul_comm]]
  rw [show (∑ a', (p a'-p₀ a') * H a' b) = (∑ a', p a'*H a' b) - ∑ a', p₀ a'*H a' b by
    simp [sub_mul,sum_sub_distrib]]
  linarith only [mean_minus_interaction H a b p q]

theorem pairCell_message_expect (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (f : A × B → ℝ) :
    expect (pairCellLaw W c A B P S l) (fun z => f z.1) =
      expect (prodDist (cellUniform l.1.val) (cellUniform l.2.val)) f := by
  rw [pairCellLaw_eq_joint W c A B hA hB,finite_joint_expect]
  simp_rw [expect_const (W.blockLaw_isPMF _ _)]

theorem cellInteractionRaw_mean_zero (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (k : Fin 2) :
    expect (pairCellLaw W c A B P S l)
      (fun z => cellInteractionRaw W c l.1.val l.2.val z k) = 0 := by
  let f (m : A × B) : ℝ := cellInteractionRawMessage W c l.1.val l.2.val m k
  change expect (pairCellLaw W c A B P S l) (fun z => f z.1) = 0
  rw [pairCell_message_expect W c hA hB P S l,expect_prod_fst]
  have hK := cellUniform_isPMF _ (S.nonempty_of_mem_parts l.2.property)
  let v (t : Fin n) (b : X₂) (m : B) :=
    (if c.enc₂ m.val t = b then (1:ℝ) else 0)-cellInput₂ c l.2.val t b
  have hz (t : Fin n) (b : X₂) : expect (cellUniform l.2.val) (v t b) = 0 := by
    dsimp [v]
    rw [expect_sub,expect_const hK,expect_cellUniform]
    exact sub_self _
  have he (i : A) : expect (cellUniform l.2.val) (fun j => f (i,j)) = 0 := by
    change expect (cellUniform l.2.val) (fun j => ∑ t, ∑ a : X₁, ∑ b : X₂,
      (((if c.enc₁ i.val t = a then (1:ℝ) else 0)-cellInput₁ c l.1.val t a) *
        rectDensityMean W c A B t a b k) * v t b j) = 0
    simp_rw [expect_sum,expect_const_mul,hz,mul_zero,sum_const_zero]
  simp_rw [he]
  simp [expect]

theorem cellInteractionRawMessage_mean_zero (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (k : Fin 2) :
    expect (prodDist (cellUniform l.1.val) (cellUniform l.2.val))
      (fun m => cellInteractionRawMessage W c l.1.val l.2.val m k) = 0 :=
  (pairCell_message_expect W c hA hB P S l
    (fun m => cellInteractionRawMessage W c l.1.val l.2.val m k)).symm.trans
    (cellInteractionRaw_mean_zero W c hA hB P S l k)

theorem rectNoiseRaw_mean_zero_given_messages (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (m : A × B) (k : Fin 2) :
    expect (W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val))
      (fun y => rectNoiseRaw W c (m,y) k) = 0 :=
  wordResidual_mean (P := fun t => W.transition (c.enc₁ m.1.val t,c.enc₂ m.2.val t))
    (fun _ => W.stochastic _)
    (fun t y => infoDensity W (rectInput₁ c A t) (rectInput₂ c B t)
      ((c.enc₁ m.1.val t,c.enc₂ m.2.val t),y) k)

theorem rectNoiseRaw_mean_zero (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (k : Fin 2) :
    expect (pairCellLaw W c A B P S l) (fun z => rectNoiseRaw W c z k) = 0 := by
  rw [pairCellLaw_eq_joint W c A B hA hB,finite_joint_expect]
  have he (m : A × B) := rectNoiseRaw_mean_zero_given_messages W c m k
  simp_rw [he]
  simp [expect]

end
end DMMAC
