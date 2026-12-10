import DMMACProof.PartCReference
import DMMACProof.InputPairCovariance
import DMMACProof.BilinearSecondMoment

/-! The projected interaction second moment in (sigma), grouped by time pairs. -/

namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

private theorem indexed_bilinear_secondMoment {M N I : Type*}
    [Fintype M] [Fintype N] [Fintype I]
    (p : M → ℝ) (q : N → ℝ) (H : I → ℝ) (a : M → I → ℝ) (b : N → I → ℝ) :
    expect (prodDist p q) (fun z => (∑ i, H i*(a z.1 i*b z.2 i))^2) =
      ∑ i, ∑ j, H i*H j*(expect p (fun x => a x i*a x j)*
        expect q (fun y => b y i*b y j)) := by
  simp_rw [pow_two,sum_mul_sum,expect_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  let f (x : M) := a x i*a x j
  let g (x : N) := b x i*b x j
  have he : (fun z : M × N => H i*(a z.1 i*b z.2 i)*(H j*(a z.1 j*b z.2 j))) =
      fun z => (H i*H j)*(f z.1*g z.2) := by
    funext z
    dsimp [f,g]
    ring
  rw [he,expect_const_mul,expect_prod_fst]
  simp_rw [expect_const_mul]
  have h : (fun m => f m*expect q g) = fun m => expect q g*f m := by
    funext m
    exact mul_comm _ _
  rw [h,expect_const_mul]
  ring

private def groupInteractionIndices (T X Z : Type*) :
    ((T × X × Z) × (T × X × Z)) ≃ ((T × T) × (X × X) × (Z × Z)) where
  toFun z := ((z.1.1,z.2.1),(z.1.2.1,z.2.2.1),(z.1.2.2,z.2.2.2))
  invFun z := ((z.1.1,z.2.1.1,z.2.2.1),(z.1.2,z.2.1.2,z.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The summand of the projected interaction second moment for a pair of positions. -/
def interactionPairTerm {T X Z : Type*} [Fintype X] [Fintype Z]
    (H : T → X → Z → ℝ) (K₁ : T × T → X × X → ℝ) (K₂ : T × T → Z × Z → ℝ)
    (st : T × T) : ℝ :=
  ∑ a : X × X, ∑ b : Z × Z, (H st.1 a.1 b.1 * H st.2 a.2 b.2)*(K₁ st a*K₂ st b)

private theorem interaction_secondMoment_blocks {M N T X Z : Type*}
    [Fintype M] [Fintype N] [Fintype T] [Fintype X] [Fintype Z]
    (p : M → ℝ) (q : N → ℝ) (H : T → X → Z → ℝ)
    (x : M → T → X → ℝ) (y : N → T → Z → ℝ) :
    expect (prodDist p q) (fun m => (∑ t, ∑ a, ∑ b, H t a b * (x m.1 t a*y m.2 t b))^2) =
      ∑ st : T × T, interactionPairTerm H
        (fun st aa => expect p (fun m => x m st.1 aa.1*x m st.2 aa.2))
        (fun st bb => expect q (fun m => y m st.1 bb.1*y m st.2 bb.2)) st := by
  let D := T × X × Z
  let U (a b : D) := H a.1 a.2.1 a.2.2 * H b.1 b.2.1 b.2.2 *
    (expect p (fun m => x m a.1 a.2.1*x m b.1 b.2.1) *
      expect q (fun m => y m a.1 a.2.2*y m b.1 b.2.2))
  let V (u : (T × T) × (X × X) × (Z × Z)) :=
    U ((groupInteractionIndices T X Z).symm u).1 ((groupInteractionIndices T X Z).symm u).2
  calc
    _ = ∑ a : D, ∑ b : D, U a b := by
      simpa only [Fintype.sum_prod_type,U,D] using indexed_bilinear_secondMoment p q
        (fun a : D => H a.1 a.2.1 a.2.2) (fun m a => x m a.1 a.2.1) (fun m a => y m a.1 a.2.2)
    _ = ∑ z : D × D, U z.1 z.2 := (Fintype.sum_prod_type (fun z : D × D => U z.1 z.2)).symm
    _ = ∑ z, V z :=
      Fintype.sum_equiv (groupInteractionIndices T X Z) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro st _
      rw [Fintype.sum_prod_type]
      rfl

variable {M X : Type*} [Fintype M] [Fintype X] {n : ℕ}

/-- The within-cell covariance block is the joint law minus its product marginals. -/
def interactionCellBlock (J : Finset M) (x : M → Fin n → X)
    (st : Fin n × Fin n) : X × X → ℝ :=
  pairResidual (cellInputPair J x st.1 st.2)

private theorem interactionCellBlock_eq_expect (J : Finset M) (hJ : J.Nonempty)
    (x : M → Fin n → X) (st : Fin n × Fin n) (aa : X × X) :
    interactionCellBlock J x st aa =
      expect (cellUniform J) (fun m =>
        ((if x m st.1 = aa.1 then 1 else 0)-cellSymbolPMF J x st.1 aa.1)*
        ((if x m st.2 = aa.2 then 1 else 0)-cellSymbolPMF J x st.2 aa.2)) := by
  let p : Fin n → X → ℝ := fun _ _ => 0
  rw [interactionCellBlock,← cellCov_block J hJ x p]
  simp only [cellCov,Matrix.of_apply,expect_cellUniform]
  change cellAvg J (fun m =>
    (centeredIndicatorStack x p m-cellMean J (centeredIndicatorStack x p)) (st.1,aa.1)*
    (centeredIndicatorStack x p m-cellMean J (centeredIndicatorStack x p)) (st.2,aa.2)) = _
  simp_rw [centered_residual_eq J hJ]
  rfl

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

/-- The projected one-letter channel-conditional mean table. -/
def partBInteractionTable (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (u : Fin 2 → ℝ)
    (t : Fin n) (a : X₁) (b : X₂) : ℝ :=
  ∑ k, u k*rectDensityMean W c A B t a b k

/-- The raw interaction in the normal approximation, projected onto a direction. -/
theorem cellInteraction_projected_eq_blocks (W : Channel X₁ X₂ Y)
    (c : Code X₁ X₂ Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (u : Fin 2 → ℝ) (m : A × B) :
    (∑ k, u k*cellInteractionRawMessage W c J K m k) =
      ∑ t, ∑ a, ∑ b, partBInteractionTable W c A B u t a b *
        (((if c.enc₁ m.1.val t = a then 1 else 0)-cellInput₁ c J t a)*
         ((if c.enc₂ m.2.val t = b then 1 else 0)-cellInput₂ c K t b)) := by
  simp only [cellInteractionRawMessage,partBInteractionTable,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro k _
  ring

/-- The exact projected interaction variance of the actual message cells,
expressed in the coordinates of the two input covariance blocks. -/
theorem cellInteraction_secondMoment (W : Channel X₁ X₂ Y)
    (c : Code X₁ X₂ Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (hJ : J.Nonempty) (hK : K.Nonempty) (u : Fin 2 → ℝ) :
    expect (prodDist (cellUniform J) (cellUniform K))
      (fun m => ((∑ k, u k*cellInteractionRawMessage W c J K m k)/Real.sqrt (n:ℝ))^2) =
      (∑ st : Fin n × Fin n, interactionPairTerm (partBInteractionTable W c A B u)
        (interactionCellBlock J (fun i => c.enc₁ i.val))
        (interactionCellBlock K (fun j => c.enc₂ j.val)) st)/(n:ℝ) := by
  let f (i : A) (t : Fin n) (a : X₁) : ℝ := (if c.enc₁ i.val t=a then 1 else 0)-cellInput₁ c J t a
  let g (i : B) (t : Fin n) (b : X₂) : ℝ := (if c.enc₂ i.val t=b then 1 else 0)-cellInput₂ c K t b
  simp_rw [cellInteraction_projected_eq_blocks,div_pow,Real.sq_sqrt (Nat.cast_nonneg n),div_eq_inv_mul]
  rw [expect_const_mul]
  change (n:ℝ)⁻¹ * expect (prodDist (cellUniform J) (cellUniform K))
    (fun m => (∑ t, ∑ a, ∑ b, partBInteractionTable W c A B u t a b * (f m.1 t a*g m.2 t b))^2) = _
  rw [interaction_secondMoment_blocks (cellUniform J) (cellUniform K) (partBInteractionTable W c A B u) f g]
  congr 1
  apply sum_congr rfl
  intro st _
  unfold interactionPairTerm
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  dsimp [f,g,cellInput₁,cellInput₂]
  rw [← interactionCellBlock_eq_expect J hJ (fun i => c.enc₁ i.val) st a,
    ← interactionCellBlock_eq_expect K hK (fun i => c.enc₂ i.val) st b]

end
end DMMAC
