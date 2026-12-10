import DMMACProof.AdderCubicCell
import DMMACProof.PartCReference

/-! The exact centered-density decomposition for binary inputs. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
noncomputable section

def binaryTableCross (H : Bool → Bool → ℝ) : ℝ :=
  H true true-H true false-H false true+H false false

def binaryTableFirst (H : Bool → Bool → ℝ) (b : ℝ) : ℝ :=
  H true false-H false false+binaryTableCross H*b

def binaryTableSecond (H : Bool → Bool → ℝ) (a : ℝ) : ℝ :=
  H false true-H false false+binaryTableCross H*a

private theorem binary_pmf_zero {p : Bool → ℝ} (hp : IsPMF p) : p false = 1-p true := by
  have h := hp.sum_eq_one
  rw [Fintype.sum_bool] at h
  linarith

theorem binary_centered_table (H : Bool → Bool → ℝ) {p q : Bool → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (a b : Bool) :
    H a b - expect (prodDist p q) (fun z => H z.1 z.2) =
      binaryTableCross H*(binaryValue a-p true)*(binaryValue b-q true) +
      binaryTableFirst H (q true)*(binaryValue a-p true) +
      binaryTableSecond H (p true)*(binaryValue b-q true) := by
  cases a <;> cases b <;>
    simp [expect,prodDist,Fintype.sum_prod_type,Fintype.sum_bool,binaryValue,binaryTableCross,
      binaryTableFirst,binaryTableSecond,binary_pmf_zero hp,binary_pmf_zero hq] <;> ring

theorem binaryFirst_centered (H : Bool → Bool → ℝ) {p q : Bool → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (a : Bool) :
    expect q (H a) - expect p (fun z => expect q (H z)) =
      binaryTableFirst H (q true)*(binaryValue a-p true) := by
  cases a <;>
    simp [expect,Fintype.sum_bool,binaryValue,binaryTableCross,binaryTableFirst,
      binary_pmf_zero hp,binary_pmf_zero hq] <;> ring

theorem binarySecond_centered (H : Bool → Bool → ℝ) {p q : Bool → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (b : Bool) :
    expect p (fun a => H a b) - expect q (fun z => expect p (fun a => H a z)) =
      binaryTableSecond H (p true)*(binaryValue b-q true) := by
  cases b <;>
    simp [expect,Fintype.sum_bool,binaryValue,binaryTableCross,binaryTableSecond,
      binary_pmf_zero hp,binary_pmf_zero hq] <;> ring

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def densityTableMean (W : Channel Bool Bool Y) (f : Fin n → Bool → Bool → Y → ℝ)
    (t : Fin n) (a b : Bool) : ℝ := expect (W.transition (a,b)) (f t a b)

def densityWord (f : Fin n → Bool → Bool → Y → ℝ) (c : Code Bool Bool Y n M₁ M₂)
    (z : RectangleObservation A B Y n) : ℝ :=
  ∑ t, f t (c.enc₁ z.1.1.val t) (c.enc₂ z.1.2.val t) (z.2 t)

theorem pairCell_densityWord_mean (W : Channel Bool Bool Y) (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (f : Fin n → Bool → Bool → Y → ℝ) :
    expect (pairCellLaw W c A B P S l) (densityWord f c) =
      ∑ t, expect (prodDist (cellInput₁ c l.1.val t) (cellInput₂ c l.2.val t))
        (fun m => densityTableMean W f t m.1 m.2) := by
  unfold densityWord
  rw [expect_sum]
  apply sum_congr rfl
  intro t _
  let read (z : RectangleObservation A B Y n) :=
    ((c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t),z.2 t)
  let g (xy : (Bool × Bool) × Y) := f t xy.1.1 xy.1.2 xy.2
  change expect (pairCellLaw W c A B P S l) (fun z => g (read z)) = _
  have he : expect (InfoTheory.dist (pairCellLaw W c A B P S l) read) g =
      expect (pairCellLaw W c A B P S l) (fun z => g (read z)) := by
    simpa only [InfoTheory.expect,mul_comm] using sum_dist_mul (pairCellLaw W c A B P S l) read g
  rw [← he]
  rw [show dist (pairCellLaw W c A B P S l) read = _ from pairCell_letter_dist W c hA hB P S l t]
  change expect (jointOf (prodDist _ _) W.transition) g = _
  rw [finite_joint_expect]
  rfl

/-- Center a cell's density sum and split it into channel noise, the
interaction, and the two scalar one-user linear forms. -/
theorem binaryDensity_decompose (W : Channel Bool Bool Y) (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (f : Fin n → Bool → Bool → Y → ℝ)
    (z : RectangleObservation A B Y n) :
    let H := densityTableMean W f
    let x := fun t => c.enc₁ z.1.1.val t
    let y := fun t => c.enc₂ z.1.2.val t
    let X := binaryCenteredCellWord l.1.val (fun m => c.enc₁ m.val) z.1.1
    let Z := binaryCenteredCellWord l.2.val (fun m => c.enc₂ m.val) z.1.2
    densityWord f c z-expect (pairCellLaw W c A B P S l) (densityWord f c) =
      (∑ t, (f t (x t) (y t) (z.2 t) - H t (x t) (y t))) +
      (∑ t, binaryTableCross (H t)*X t*Z t) +
      (∑ t, binaryTableFirst (H t) (cellInput₂ c l.2.val t true)*X t) +
      (∑ t, binaryTableSecond (H t) (cellInput₁ c l.1.val t true)*Z t) := by
  intro H x y X Z
  rw [pairCell_densityWord_mean W c hA hB P S l]
  unfold densityWord
  rw [← sum_sub_distrib]
  have he (t : Fin n) :
      f t (x t) (y t) (z.2 t)-expect (prodDist (cellInput₁ c l.1.val t) (cellInput₂ c l.2.val t))
        (fun m => H t m.1 m.2) =
      (f t (x t) (y t) (z.2 t)-H t (x t) (y t)) +
      binaryTableCross (H t)*X t*Z t +
      binaryTableFirst (H t) (cellInput₂ c l.2.val t true)*X t +
      binaryTableSecond (H t) (cellInput₁ c l.1.val t true)*Z t := by
    have h := binary_centered_table (H t)
      (cellInput₁_isPMF c (P.nonempty_of_mem_parts l.1.property) t)
      (cellInput₂_isPMF c (S.nonempty_of_mem_parts l.2.property) t) (x t) (y t)
    change H t (x t) (y t)-_ =
      binaryTableCross (H t)*X t*Z t +
      binaryTableFirst (H t) (cellInput₂ c l.2.val t true)*X t +
      binaryTableSecond (H t) (cellInput₁ c l.1.val t true)*Z t at h
    linarith only [h]
  calc
    _ = ∑ t, ((f t (x t) (y t) (z.2 t)-H t (x t) (y t)) +
      binaryTableCross (H t)*X t*Z t +
      binaryTableFirst (H t) (cellInput₂ c l.2.val t true)*X t +
      binaryTableSecond (H t) (cellInput₁ c l.1.val t true)*Z t) :=
        sum_congr rfl (fun t _ => he t)
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib]

end
end DMMAC
