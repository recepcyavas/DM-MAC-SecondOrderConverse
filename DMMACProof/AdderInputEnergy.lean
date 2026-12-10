import DMMACProof.GeneralizedAdder
import DMMACProof.InputShiftEnergy

/-! The sum readout controls a single user's conditional input shift without
requiring injectivity of the combined stacked output map. -/
namespace DMMAC

open InfoTheory Finset
noncomputable section

variable {Y : Type*} [Fintype Y]

/-- The output row mixture identifies a zero-sum binary perturbation through
the sum readout, uniformly over the other user's input law. -/
theorem binary_sum_rowShift_energy (K : Bool → Bool → Y → ℝ) (g : Y → ℝ)
    (hg : ∀ a b, (∑ y, K a b y*g y) = binaryValue a + binaryValue b)
    {q : Bool → ℝ} (hq : IsPMF q) (u : Bool → ℝ) (hu : ∑ a, u a = 0) :
    shiftSq u ≤ (2*(∑ y, (g y)^2))*shiftSq (rowShift K q u) := by
  have huf : u false = -u true := by rw [Fintype.sum_bool] at hu; linarith
  have he : (∑ y, g y*rowShift K q u y) = u true := by
    calc
      _ = ∑ a, ∑ b, (u a*q b)*(∑ y, K a b y*g y) := by
        simp only [rowShift,mul_sum,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        exact sum_congr rfl fun y _ => by ring
      _ = _ := by
        have hqf := hq.sum_eq_one
        rw [Fintype.sum_bool] at hqf
        have hq' : q false = 1-q true := by linarith
        simp [Fintype.sum_bool,hg,binaryValue,huf,hq'] <;> ring
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset Y) g (rowShift K q u)
  rw [he] at hcs
  unfold shiftSq
  rw [Fintype.sum_bool,huf,neg_sq]
  linarith only [hcs]

private theorem label_energy_mono {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] {n : ℕ}
    (μ : Ω → ℝ) (hμ : IsPMF μ) (L : Ω → Γ) (input : Ω → Fin n → Bool)
    (out : Ω → Fin n → Y) (P : Fin n → Bool → ℝ) (Q : Fin n → Y → ℝ)
    (C : ℝ)
    (hle : ∀ t l, 0 < InfoTheory.dist μ L l →
      shiftSq (fun a => condDist μ (fun z => input z t) L l a - P t a) ≤
        C * shiftSq (fun y => condDist μ (fun z => out z t) L l y - Q t y)) :
    labelEnergy μ L input P ≤ C * labelEnergy μ L out Q := by
  classical
  unfold labelEnergy
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  let p := InfoTheory.dist μ L l
  have hp : 0 ≤ p := (hμ.dist L).nonneg l
  by_cases hpos : 0 < p
  · have h := mul_le_mul_of_nonneg_left (hle t l hpos) hp
    simpa only [p,shiftSq,mul_left_comm] using h
  · have hzero : p = 0 := le_antisymm (le_of_not_gt hpos) hp
    simp [show InfoTheory.dist μ L l = 0 from hzero]

variable [Nonempty Y] {Γ : Type*} [Fintype Γ] {n M₁ M₂ : ℕ}

/-- Rank-free mean control for a label of user 1's retained message. -/
theorem adder_first_label_input_energy (W : Channel Bool Bool Y)
    (g : Y → ℝ) (hg : ∀ a b, (∑ y, W.transition (a,b) y*g y) = binaryValue a+binaryValue b)
    (c : Code Bool Bool Y n M₁ M₂) {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
    (hA : A.Nonempty) (hB : B.Nonempty) (lab : A → Γ) :
    let μ := retainedJoint W c A B
    let L := fun z : RectangleObservation A B Y n => lab z.1.1
    let Q := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
    labelEnergy μ L (fun z => c.enc₁ z.1.1.val) (rectInput₁ c A) ≤
      (2*(∑ y, (g y)^2))*labelEnergy μ L Prod.snd Q := by
  intro μ L Q
  have hμ := retainedJoint_isPMF W c hA hB
  apply label_energy_mono μ hμ L _ Prod.snd _ Q _
  intro t l hl
  let u : Bool → ℝ := fun a => condDist μ (fun z => c.enc₁ z.1.1.val t) L l a - rectInput₁ c A t a
  have hu : ∑ a, u a = 0 := by
    have hc := condDist_isPMF (μ := μ) hμ
      (fun z : RectangleObservation A B Y n => c.enc₁ z.1.1.val t) L hl.ne'
    simp only [u,sum_sub_distrib,hc.sum_eq_one,
      (rectInput₁_isPMF c A hA t).sum_eq_one,sub_self]
  have he :
      (fun y => condDist μ (fun z : RectangleObservation A B Y n => z.2 t) L l y-Q t y) =
        rowShift (fun a b => W.transition (a,b)) (rectInput₂ c B t) u :=
    funext (first_output_shift W c A B hB lab l t)
  rw [he]
  exact binary_sum_rowShift_energy _ g hg (rectInput₂_isPMF c B hB t) u hu

/-- The same single-label estimate for user 2. -/
theorem adder_second_label_input_energy (W : Channel Bool Bool Y)
    (g : Y → ℝ) (hg : ∀ a b, (∑ y, W.transition (a,b) y*g y) = binaryValue a+binaryValue b)
    (c : Code Bool Bool Y n M₁ M₂) {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
    (hA : A.Nonempty) (hB : B.Nonempty) (lab : B → Γ) :
    let μ := retainedJoint W c A B
    let L := fun z : RectangleObservation A B Y n => lab z.1.2
    let Q := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
    labelEnergy μ L (fun z => c.enc₂ z.1.2.val) (rectInput₂ c B) ≤
      (2*(∑ y, (g y)^2))*labelEnergy μ L Prod.snd Q := by
  intro μ L Q
  have hμ := retainedJoint_isPMF W c hA hB
  apply label_energy_mono μ hμ L _ Prod.snd _ Q _
  intro t l hl
  let u : Bool → ℝ := fun a => condDist μ (fun z => c.enc₂ z.1.2.val t) L l a - rectInput₂ c B t a
  have hu : ∑ a, u a = 0 := by
    have hc := condDist_isPMF (μ := μ) hμ
      (fun z : RectangleObservation A B Y n => c.enc₂ z.1.2.val t) L hl.ne'
    simp only [u,sum_sub_distrib,hc.sum_eq_one,
      (rectInput₂_isPMF c B hB t).sum_eq_one,sub_self]
  have he :
      (fun y => condDist μ (fun z : RectangleObservation A B Y n => z.2 t) L l y-Q t y) =
        rowShift (fun b a => W.transition (a,b)) (rectInput₁ c A t) u :=
    funext (second_output_shift W c A B hA lab l t)
  rw [he]
  exact binary_sum_rowShift_energy _ g (fun a b => (hg b a).trans (add_comm ..))
    (rectInput₁_isPMF c A hA t) u hu

end
end DMMAC
