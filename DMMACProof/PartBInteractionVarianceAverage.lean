import DMMACProof.PartBInteractionVarianceDiagonal
import DMMACProof.InteractionOffDiagonal
import DMMACProof.InputCorrelationFinite
import DMMACProof.PartitionMeanBudget

/-! The averaged interaction-variance errors for an actual pair of partitions. -/

namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def interactionCellVariance (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (u : Fin 2 → ℝ) : ℝ :=
  expect (prodDist (cellUniform J) (cellUniform K))
    (fun m => ((∑ k, u k*cellInteractionRawMessage W c J K m k)/Real.sqrt (n:ℝ))^2)

theorem interactionCellVariance_nonneg (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (hJ : J.Nonempty) (hK : K.Nonempty) (u : Fin 2 → ℝ) :
    0 ≤ interactionCellVariance W c J K u :=
  expect_nonneg ((cellUniform_isPMF J hJ).prodDist (cellUniform_isPMF K hK)).nonneg
    (fun _ => sq_nonneg _)

def interactionCellDiagonal (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (u : Fin 2 → ℝ) : ℝ :=
  (∑ t, interactionOneUseTerm (partBInteractionTable W c A B u t)
    (cellInput₁ c J t) (cellInput₂ c K t))/(n:ℝ)

def interactionRetainedDiagonal (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (u : Fin 2 → ℝ) : ℝ :=
  (∑ t, interactionDirectionalDispersion W (rectInput₁ c A t) (rectInput₂ c B t) u)/(n:ℝ)

/-- The finite off-diagonal energy has the normalization of Lemma 8. -/
theorem interactionCellBlock_energy_eq {M X : Type*} [Fintype M] [Fintype X]
    (J : Finset M) (hJ : J.Nonempty) (x : M → Fin n → X) (p : Fin n → X → ℝ) :
    (∑ st : Fin n × Fin n, ∑ a : X × X,
      ((if st.1=st.2 then 0 else interactionCellBlock J x st a):ℝ)^2) =
        cellInputEnergy J x p := by
  rw [cellInputEnergy,quadFrobSq_blocks]
  simp only [Fintype.sum_prod_type,quadFrobSq,timeBlock,offBlock,Matrix.of_apply]
  simp_rw [cellCov_block J hJ x p,interactionCellBlock]

private theorem diagonal_pair_sum {T : Type*} [Fintype T] (F : T × T → ℝ) :
    (∑ st : T × T, if st.1=st.2 then F st else 0) = ∑ t : T, F (t,t) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  rw [sum_eq_single t]
  · simp
  · intro s _ hs
    simp [Ne.symm hs]
  · simp

private theorem interactionPairTerm_sub_diag {T X Z : Type*}
    [Fintype T] [Fintype X] [Fintype Z]
    (H : T → X → Z → ℝ) (K₁ : T × T → X × X → ℝ) (K₂ : T × T → Z × Z → ℝ) :
    (∑ st : T × T, interactionPairTerm H K₁ K₂ st) -
      (∑ t, interactionPairTerm H K₁ K₂ (t,t)) =
      ∑ st : T × T, interactionPairTerm H
        (fun st a => if st.1=st.2 then 0 else K₁ st a)
        (fun st a => if st.1=st.2 then 0 else K₂ st a) st := by
  rw [← diagonal_pair_sum (interactionPairTerm H K₁ K₂),← sum_sub_distrib]
  apply sum_congr rfl
  intro st _
  by_cases h : st.1=st.2 <;> simp [interactionPairTerm,h]

/-- The difference from the diagonal sum is obtained by discarding the
diagonal blocks in both users' covariance matrices. -/
theorem interactionCellVariance_sub_diagonal (W : Channel X₁ X₂ Y)
    (c : Code X₁ X₂ Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (hJ : J.Nonempty) (hK : K.Nonempty) (u : Fin 2 → ℝ) :
    interactionCellVariance W c J K u-interactionCellDiagonal W c J K u =
      (∑ st : Fin n × Fin n, interactionPairTerm (partBInteractionTable W c A B u)
        (fun st a => if st.1=st.2 then 0 else interactionCellBlock J (fun i => c.enc₁ i.val) st a)
        (fun st b => if st.1=st.2 then 0 else interactionCellBlock K (fun i => c.enc₂ i.val) st b) st)/(n:ℝ) := by
  unfold interactionCellVariance interactionCellDiagonal
  rw [cellInteraction_secondMoment W c J K hJ hK u,← sub_div]
  have hdiag (t : Fin n) :
      interactionOneUseTerm (partBInteractionTable W c A B u t) (cellInput₁ c J t) (cellInput₂ c K t) =
      interactionPairTerm (partBInteractionTable W c A B u)
        (interactionCellBlock J (fun i => c.enc₁ i.val))
        (interactionCellBlock K (fun i => c.enc₂ i.val)) (t,t) := by
    simp only [interactionPairTerm,interactionOneUseTerm,interactionCellBlock_diagonal]
    rfl
  simp_rw [hdiag]
  rw [interactionPairTerm_sub_diag]
  congr 1
  apply sum_congr rfl
  intro st _
  by_cases h : st.1=st.2 <;> simp [interactionPairTerm,h]

private theorem expect_retained_tag {L : Type*} [Fintype L]
    (μ : RectangleObservation A B Y n → ℝ) (tag : RectangleObservation A B Y n → L)
    (f : L → ℝ) : expect (InfoTheory.dist μ tag) f = expect μ (fun z => f (tag z)) := by
  simpa only [expect,mul_comm] using (sum_dist_mul μ tag f)

private theorem normalized_offdiag_error {L : Type*} [Fintype L]
    {p : L → ℝ} (V D E F₁ F₂ : L → ℝ) (t C : ℝ) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hF₁ : 0 ≤ expect p F₁) (hF₂ : 0 ≤ expect p F₂)
    (hE : ∀ l, V l-D l=E l/t)
    (h : expect p (fun l => |E l|) ≤ C*Real.sqrt (expect p F₁*expect p F₂)) :
    expect p (fun l => |V l-D l|) ≤ C*(expect p F₁+expect p F₂)/t := by
  have hs1 := sq_nonneg (expect p F₁)
  have hs2 := sq_nonneg (expect p F₂)
  have hs12 := mul_nonneg hF₁ hF₂
  have hsq : expect p F₁*expect p F₂ ≤ (expect p F₁+expect p F₂)^2 := by
    nlinarith only [hs1,hs2,hs12]
  have hs := (Real.sqrt_le_iff).2 ⟨add_nonneg hF₁ hF₂,hsq⟩
  have hf : (fun l => |V l-D l|) = fun l => t⁻¹*|E l| := by
    funext l
    rw [hE,abs_div,abs_of_nonneg ht,div_eq_inv_mul]
  rw [hf,expect_const_mul,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hs hC))
    (inv_nonneg.mpr ht)

set_option maxHeartbeats 350000 in
private theorem interactionCellVariance_offdiag_under_label (W : Channel X₁ X₂ Y)
    (c : Code X₁ X₂ Y n M₁ M₂) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) (p : P.parts × S.parts → ℝ) (hp : IsPMF p)
    (u : Fin 2 → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hTable : ∀ t a z, |partBInteractionTable W c A B u t a z| ≤ b) :
    expect p (fun l =>
      |interactionCellVariance W c l.1.val l.2.val u-interactionCellDiagonal W c l.1.val l.2.val u|) ≤
      (b^2 * Real.sqrt ((Fintype.card (X₁ × X₁):ℝ)*Fintype.card (X₂ × X₂))) *
        (expect p (fun l => cellInputEnergy l.1.val (fun i : A => c.enc₁ i.val) (rectInput₁ c A)) +
         expect p (fun l => cellInputEnergy l.2.val (fun i : B => c.enc₂ i.val) (rectInput₂ c B)))/(n:ℝ) := by
  let I := P.parts × S.parts
  let H := partBInteractionTable W c A B u
  let K₁ (l : I) := interactionCellBlock l.1.val (fun i => c.enc₁ i.val)
  let K₂ (l : I) := interactionCellBlock l.2.val (fun i => c.enc₂ i.val)
  let F₁ (l : I) := cellInputEnergy l.1.val (fun i => c.enc₁ i.val) (rectInput₁ c A)
  let F₂ (l : I) := cellInputEnergy l.2.val (fun i => c.enc₂ i.val) (rectInput₂ c B)
  let E (l : I) := ∑ st : Fin n × Fin n, interactionPairTerm H
    (fun st a => if st.1=st.2 then 0 else K₁ l st a)
    (fun st a => if st.1=st.2 then 0 else K₂ l st a) st
  let C : ℝ := b^2 * Real.sqrt ((Fintype.card (X₁ × X₁):ℝ)*Fintype.card (X₂ × X₂))
  let v (l : I) := interactionCellVariance W c l.1.val l.2.val u
  let w (l : I) := interactionCellDiagonal W c l.1.val l.2.val u
  have hE (l : I) : v l-w l=E l/(n:ℝ) :=
    interactionCellVariance_sub_diagonal W c _ _ (P.nonempty_of_mem_parts l.1.property)
      (S.nonempty_of_mem_parts l.2.property) u
  have hF₁ : (fun l : I => ∑ st, ∑ a, ((if st.1=st.2 then 0 else K₁ l st a):ℝ)^2) = F₁ := by
    funext l
    exact interactionCellBlock_energy_eq _ (P.nonempty_of_mem_parts l.1.property) _ _
  have hF₂ : (fun l : I => ∑ st, ∑ a, ((if st.1=st.2 then 0 else K₂ l st a):ℝ)^2) = F₂ := by
    funext l
    exact interactionCellBlock_energy_eq _ (S.nonempty_of_mem_parts l.2.property) _ _
  have h := interaction_offdiag_mean_error (L := I) (T := Fin n) (X := X₁) (Y := X₂)
    hp H K₁ K₂ b hb hTable
  dsimp only at h
  rw [hF₁,hF₂] at h
  have hx : 0 ≤ expect p F₁ := expect_nonneg hp.nonneg (fun _ => quadFrobSq_nonneg _)
  have hy : 0 ≤ expect p F₂ := expect_nonneg hp.nonneg (fun _ => quadFrobSq_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  exact normalized_offdiag_error (p := p) v w E F₁ F₂ (n:ℝ) C (Nat.cast_nonneg n) hC hx hy hE h

/-- Equation (sigma_diag) at finite blocklength, with the expected off-diagonal
energies under the original retained law. -/
theorem interactionCellVariance_offdiag_bound (W : Channel X₁ X₂ Y)
    (hW : ∀ x y, 0 < W.transition x y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) (u : Fin 2 → ℝ) :
    let μ := retainedJoint W c A B
    let tags := retainedPairTags P S (Y := Y) (n := n)
    let C := (interactionTableBound W u)^2 *
      Real.sqrt ((Fintype.card (X₁ × X₁):ℝ)*Fintype.card (X₂ × X₂))
    expect (InfoTheory.dist μ tags) (fun l =>
      |interactionCellVariance W c l.1.val l.2.val u-interactionCellDiagonal W c l.1.val l.2.val u|) ≤
      C * (expect μ (fun z => cellInputEnergy (P.part z.1.1) (fun i : A => c.enc₁ i.val)
          (rectInput₁ c A)) +
        expect μ (fun z => cellInputEnergy (S.part z.1.2) (fun i : B => c.enc₂ i.val)
          (rectInput₂ c B)))/(n:ℝ) := by
  intro μ tags C
  let p := InfoTheory.dist μ tags
  have hp : IsPMF p := (retainedJoint_isPMF W c hA hB).dist tags
  let F₁ (l : P.parts × S.parts) := cellInputEnergy l.1.val (fun i => c.enc₁ i.val) (rectInput₁ c A)
  let F₂ (l : P.parts × S.parts) := cellInputEnergy l.2.val (fun i => c.enc₂ i.val) (rectInput₂ c B)
  have h := interactionCellVariance_offdiag_under_label W c P S p hp u (interactionTableBound W u)
    (interactionTableBound_nonneg W hW u) (partBInteractionTable_abs_le W hW c A B hA hB u)
  change _ ≤ C*(expect p F₁+expect p F₂)/(n:ℝ) at h
  rw [expect_retained_tag μ tags F₁,expect_retained_tag μ tags F₂] at h
  exact h


private theorem pmfL2Distance_le_l1 {X : Type*} [Fintype X] (p q : X → ℝ) :
    pmfL2Distance p q ≤ marginalL1Shift p q := by
  unfold pmfL2Distance marginalL1Shift
  refine (Real.sqrt_le_iff).2 ⟨sum_nonneg (fun x _ => abs_nonneg _),?_⟩
  rw [pow_two,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sq_abs,pow_two]
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun a _ => abs_nonneg (p a-q a)) (mem_univ x))
    (abs_nonneg _)

private theorem interactionCellDiagonal_pointwise (W : Channel X₁ X₂ Y)
    (hW : ∀ x y, 0 < W.transition x y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (J : Finset A) (K : Finset B)
    (hJ : J.Nonempty) (hK : K.Nonempty) (u : Fin 2 → ℝ) :
    |interactionCellDiagonal W c J K u-interactionRetainedDiagonal W c A B u| ≤
      (3*(interactionTableBound W u)^2*(Fintype.card (X₁ × X₁):ℝ)*(Fintype.card (X₂ × X₂):ℝ)) *
        (∑ t, cellShiftSize c J K t)/(n:ℝ) := by
  let C := 3*(interactionTableBound W u)^2*(Fintype.card (X₁ × X₁):ℝ)*(Fintype.card (X₂ × X₂):ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  unfold interactionCellDiagonal interactionRetainedDiagonal
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro t _
  rw [← retained_interactionOneUseTerm_eq_dispersion W c A B hA hB u t]
  exact (interactionOneUseTerm_difference _ (cellInput₁_isPMF c hJ t) (rectInput₁_isPMF c A hA t)
    (cellInput₂_isPMF c hK t) (rectInput₂_isPMF c B hB t) (interactionTableBound_nonneg W hW u)
      (partBInteractionTable_abs_le W hW c A B hA hB u t)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (pmfL2Distance_le_l1 _ _) (pmfL2Distance_le_l1 _ _)) hC)

private theorem retained_cell_mean_energy (W : Channel X₁ X₂ Y)
    (c : Code X₁ X₂ Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ : ℝ}
    (h₁ : CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P)
    (h₂ : CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S) :
    expect (InfoTheory.dist (retainedJoint W c A B) (retainedPairTags P S)) (fun l =>
      ‖cellMean l.1.val (centeredIndicatorStack (fun i : A => c.enc₁ i.val) (rectInput₁ c A))‖^2 +
      ‖cellMean l.2.val (centeredIndicatorStack (fun j : B => c.enc₂ j.val) (rectInput₂ c B))‖^2) ≤
        2*KΦ*rectDelta n := by
  let μ := retainedJoint W c A B
  let tag := retainedPairTags P S (Y := Y) (n := n)
  rw [expect_retained_tag μ tag]
  let V₁ (J : Finset A) := cellMean J (centeredIndicatorStack (fun i : A => c.enc₁ i.val) (rectInput₁ c A))
  let V₂ (K : Finset B) := cellMean K (centeredIndicatorStack (fun j : B => c.enc₂ j.val) (rectInput₂ c B))
  let f₁ (i : A) := ‖V₁ (P.part i)‖^2
  let f₂ (j : B) := ‖V₂ (S.part j)‖^2
  let : Nonempty A := hA.coe_sort
  let : Nonempty B := hB.coe_sort
  have hf₁ : expect μ (fun z => f₁ z.1.1) ≤ KΦ*rectDelta n := by
    rw [← expect_retained_tag μ (fun z => z.1.1) f₁,firstRetainedMessage_uniform W c A B hB]
    simpa only [f₁,V₁,uniform_cell_conditional_mean] using h₁.mean_le
  have hf₂ : expect μ (fun z => f₂ z.1.2) ≤ KΦ*rectDelta n := by
    rw [← expect_retained_tag μ (fun z => z.1.2) f₂,secondRetainedMessage_uniform W c A B hA]
    simpa only [f₂,V₂,uniform_cell_conditional_mean] using h₂.mean_le
  change expect μ (fun z => f₁ z.1.1+f₂ z.1.2) ≤ _
  rw [expect_add]
  linarith only [hf₁,hf₂]

/-- The averaged diagonal replacement has size (O(\sqrt{\Delta_n/n})). -/
theorem interactionCellDiagonal_mean_error (W : Channel X₁ X₂ Y)
    (hW : ∀ x y, 0 < W.transition x y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hn : 0 < n) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (u : Fin 2 → ℝ) {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ : ℝ}
    (hKΦ : 0 ≤ KΦ)
    (h₁ : CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P)
    (h₂ : CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S) :
    let p := InfoTheory.dist (retainedJoint W c A B) (retainedPairTags P S)
    let C := 3*(interactionTableBound W u)^2*(Fintype.card (X₁ × X₁):ℝ)*(Fintype.card (X₂ × X₂):ℝ)
    let d := (Fintype.card X₁:ℝ)+Fintype.card X₂
    expect p (fun l => |interactionCellDiagonal W c l.1.val l.2.val u -
       interactionRetainedDiagonal W c A B u|) ≤
      C*Real.sqrt (d*(2*KΦ*rectDelta n)/(n:ℝ)) := by
  intro p C d
  have hp : IsPMF p := (retainedJoint_isPMF W c hA hB).dist _
  let T (l : P.parts × S.parts) := ∑ t, cellShiftSize c l.1.val l.2.val t
  let E (l : P.parts × S.parts) := ∑ t, (cellShiftSize c l.1.val l.2.val t)^2
  let F (l : P.parts × S.parts) :=
     ‖cellMean l.1.val (centeredIndicatorStack (fun i : A => c.enc₁ i.val) (rectInput₁ c A))‖^2+
     ‖cellMean l.2.val (centeredIndicatorStack (fun j : B => c.enc₂ j.val) (rectInput₂ c B))‖^2
  let K := d*(2*KΦ*rectDelta n)
  have hK : 0 ≤ K := by dsimp [K,d,rectDelta]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hF := retained_cell_mean_energy W c hA hB P S h₁ h₂
  have hE : expect p E ≤ K := by
    calc
      _ ≤ expect p (fun l => d*F l) := expect_mono hp.nonneg (fun l =>
        cellShiftSize_energy c (P.nonempty_of_mem_parts l.1.property) (S.nonempty_of_mem_parts l.2.property))
      _ ≤ _ := by rw [expect_const_mul]; exact mul_le_mul_of_nonneg_left hF (by dsimp [d]; positivity)
  have hT₀ (l : P.parts × S.parts) : (T l)^2 ≤ (n:ℝ)*E l := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ => (1:ℝ))
      (cellShiftSize c l.1.val l.2.val)
    simpa [T,E] using h
  have hT : expect p T ≤ Real.sqrt ((n:ℝ)*K) := by
    have h := expect_cauchy_sq p hp.nonneg (fun _ => (1:ℝ)) T
    simp only [one_mul,one_pow,expect_const hp] at h
    apply Real.le_sqrt_of_sq_le
    refine h.trans ?_
    calc
      _ ≤ expect p (fun l => (n:ℝ)*E l) := expect_mono hp.nonneg hT₀
      _ ≤ _ := by rw [expect_const_mul]; exact mul_le_mul_of_nonneg_left hE hn'.le
  calc
    _ ≤ expect p (fun l => C*(T l)/(n:ℝ)) :=
      expect_mono hp.nonneg (fun l => interactionCellDiagonal_pointwise W hW c hA hB _ _
        (P.nonempty_of_mem_parts l.1.property) (S.nonempty_of_mem_parts l.2.property) u)
    _ ≤ _ := by
      have he : (fun l => C*T l/(n:ℝ)) = fun l => ((n:ℝ)⁻¹*C)*T l := by
        funext l; ring
      rw [he,expect_const_mul]
      refine (mul_le_mul_of_nonneg_left hT (mul_nonneg (inv_nonneg.mpr hn'.le) hC)).trans_eq ?_
      change (↑n)⁻¹*C*Real.sqrt ((n:ℝ)*K) = C*Real.sqrt (K/(n:ℝ))
      rw [Real.sqrt_mul hn'.le,Real.sqrt_div hK]
      have hsq := Real.sq_sqrt hn'.le
      have hs : Real.sqrt (n:ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
      have heq : (n:ℝ)⁻¹*Real.sqrt (n:ℝ) = (Real.sqrt (n:ℝ))⁻¹ := by
        field_simp
        nlinarith only [hsq]
      calc
        _ = ((n:ℝ)⁻¹*Real.sqrt (n:ℝ))*(C*Real.sqrt K) := by ring
        _ = _ := by rw [heq]; ring

end
end DMMAC
