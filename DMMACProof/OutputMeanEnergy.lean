import DMMACProof.OutputLawShift
import DMMACProof.OutputCorrelation
import DMMACProof.CodebookPartitionBounds

/-! From the two input mean-energy bounds in (86) to the output mean-energy bound (101). -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

private theorem cellMean_symbol {M X : Type*} [Fintype X] {n : ℕ} (D : Finset M)
    (hD : D.Nonempty) (word : M → Fin n → X) (p : Fin n → X → ℝ) (t : Fin n) (a : X) :
    cellMean D (centeredIndicatorStack word p) (t,a) = cellSymbolPMF D word t a - p t a := by
  let m := hD.choose
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin n × X) => v (t,a))
    (centered_residual_eq D hD word p m)
  change ((if word m t = a then (1:ℝ) else 0) - p t a) - (cellMean D (centeredIndicatorStack word p)).ofLp (t,a) =
    (if word m t = a then 1 else 0) - cellSymbolPMF D word t a at h
  linarith only [h]

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
variable (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
  (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))

include hA hB in
theorem outputMeanShift_cell_bound (l : P.parts × S.parts) :
    ‖outputMeanShift W c A B P S l‖^2 ≤ 2*(Fintype.card Y : ℝ)*
      ((Fintype.card X₁ : ℝ)*‖cellMean l.1.val (centeredIndicatorStack (fun i : A => c.enc₁ i.val)
          (rectInput₁ c A))‖^2 +
       (Fintype.card X₂ : ℝ)*‖cellMean l.2.val (centeredIndicatorStack (fun j : B => c.enc₂ j.val)
          (rectInput₂ c B))‖^2) := by
  simp only [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,
    cellMean_symbol _ (P.nonempty_of_mem_parts l.1.property),
    cellMean_symbol _ (S.nonempty_of_mem_parts l.2.property),outputMeanShift_apply _ _ _ _ _ _ _ hA hB]
  rw [mul_add]
  simp only [← mul_assoc, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro t _
  have h := outputLaw_pair_shift W
    (p' := cellSymbolPMF l.1.val (fun i => c.enc₁ i.val) t) (q := rectInput₂ c B t)
    (rectInput₁_isPMF c A hA t)
    (cellSymbolPMF_isPMF (S.nonempty_of_mem_parts l.2.property) (fun j => c.enc₂ j.val) t)
  simpa only [mul_add,mul_sum,mul_assoc] using h

include hA hB in
/-- The expectation here is with respect to the original retained code, before decoding. -/
theorem outputMeanShift_energy
    {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ : ℝ}
    (h₁ : CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P)
    (h₂ : CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S) :
    expect (retainedJoint W c A B) (fun z => ‖outputMeanShift W c A B P S
      (cellLabel P z.1.1,cellLabel S z.1.2)‖^2) ≤
      (2*(Fintype.card Y : ℝ)*((Fintype.card X₁ : ℝ)+(Fintype.card X₂ : ℝ))) * (KΦ*rectDelta n) := by
  let : Nonempty A := hA.coe_sort
  let : Nonempty B := hB.coe_sort
  let g₁ := fun i : A => ‖cellMean (P.part i) (centeredIndicatorStack (fun j : A => c.enc₁ j.val)
    (rectInput₁ c A))‖^2
  let g₂ := fun i : B => ‖cellMean (S.part i) (centeredIndicatorStack (fun j : B => c.enc₂ j.val)
    (rectInput₂ c B))‖^2
  let μ := retainedJoint W c A B
  have push {T : Type} [Fintype T] (m : RectangleObservation A B Y n → T) (g : T → ℝ) :
      expect μ (fun z => g (m z)) = expect (InfoTheory.dist μ m) g := by
    simpa only [InfoTheory.expect,mul_comm] using (sum_dist_mul μ m g).symm
  have ha : expect μ (fun z => g₁ z.1.1) ≤ KΦ*rectDelta n := by
    rw [push (fun z => z.1.1) g₁, firstRetainedMessage_uniform W c A B hB]
    simpa only [g₁,uniform_cell_conditional_mean] using h₁.mean_le
  have hb : expect μ (fun z => g₂ z.1.2) ≤ KΦ*rectDelta n := by
    rw [push (fun z => z.1.2) g₂, secondRetainedMessage_uniform W c A B hA]
    simpa only [g₂,uniform_cell_conditional_mean] using h₂.mean_le
  have h := expect_mono (retainedJoint_isPMF W c hA hB).nonneg
    (fun z => outputMeanShift_cell_bound W c hA hB P S (cellLabel P z.1.1,cellLabel S z.1.2))
  change _ ≤ expect μ (fun z => 2*(Fintype.card Y : ℝ)*
    ((Fintype.card X₁ : ℝ)*g₁ z.1.1 + (Fintype.card X₂ : ℝ)*g₂ z.1.2)) at h
  rw [expect_const_mul,expect_add,expect_const_mul,expect_const_mul] at h
  refine h.trans ?_
  calc _ ≤ 2*(Fintype.card Y : ℝ)*((Fintype.card X₁ : ℝ)*(KΦ*rectDelta n) +
            (Fintype.card X₂ : ℝ)*(KΦ*rectDelta n)) := by gcongr
       _ = _ := by ring

end
end DMMAC
