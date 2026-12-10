import DMMACProof.PartCReferenceDecomposition
import DMMACProof.PartCReferenceVariance
import DMMACProof.CodebookPartitionBounds
import DMMACProof.LabelQuadratic
import DMMACProof.OutputCorrelationRates

/-! Lemma 11: adapting the reference to the cell changes the centered sum
only by the bounded scores and a perturbation of vanishing normalized variance. -/
namespace DMMAC
open InfoTheory Filter Topology
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

private theorem variance_shift_const {M : Type*} [Fintype M] {p : M → ℝ} (hp : IsPMF p)
    (f : M → ℝ) (c : ℝ) : variance p (fun m => f m-c) = variance p f := by
  unfold variance
  rw [expect_sub,expect_const hp]
  congr 1
  funext m
  ring

private theorem variance_sum_upper {M : Type*} [Fintype M] {p : M → ℝ} (hp : IsPMF p)
    (f g : M → ℝ) :
    variance p (fun m => f m+g m) ≤ 2*variance p f+2*variance p g := by
  have h (m : M) :
      (f m+g m-(expect p f+expect p g))^2 ≤
        2*(f m-expect p f)^2+2*(g m-expect p g)^2 := by
    nlinarith only [sq_nonneg ((f m-expect p f)-(g m-expect p g))]
  have he := expect_mono hp.nonneg h
  unfold variance
  rw [expect_add]
  rw [expect_add,expect_const_mul,expect_const_mul] at he
  exact he

private theorem score_variance_bound {M : Type*} [Fintype M] [DecidableEq M]
    (P : Finpartition (univ : Finset M)) (J : P.parts) (f : M → ℝ)
    (h : ∀ m, |f m-cellAvg (P.part m) f| ≤ 1) :
    variance (cellUniform J.val) f ≤ 1 := by
  rw [variance,expect_cellUniform,expect_cellUniform]
  have ht : cellAvg J.val (fun _ => (1:ℝ)) = 1 :=
    (expect_cellUniform J.val _).symm.trans
      (expect_const (cellUniform_isPMF _ (P.nonempty_of_mem_parts J.property)) 1)
  rw [← ht]
  apply QCalc.avg_mono
  intro m hm
  have he : P.part m = J.val := (P.part_eq_iff_mem J.property).2 hm
  have hm' := h m
  rw [he] at hm'
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hm' 2

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

/-- One constant for the normalized cell approximation, uniform in the code. -/
def cellReferenceErrorConstant (W : Channel X₁ X₂ Y) : ℝ :=
  let d := (Fintype.card X₁:ℝ)+Fintype.card X₂
  let L := (channelMin W)⁻¹ + densityLogBound W
  2*(1+2*d)*L^2*d

theorem cellReferenceErrorConstant_nonneg (W : Channel X₁ X₂ Y) :
    0 ≤ cellReferenceErrorConstant W := by
  unfold cellReferenceErrorConstant
  positivity

def cellReferenceError (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (z : RectangleObservation A B Y n) (k : Fin 2) : ℝ :=
  cellZeta W c P S l z k -
    (cellInteractionRaw W c l.1.val l.2.val z k + rectNoiseRaw W c z k)/Real.sqrt (n:ℝ)

set_option maxHeartbeats 800000 in
/-- The finite estimate behind (cell), for each coordinate and each fixed pair of cells. -/
theorem pairCell_reference_error_bound (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y)
    (c : Code X₁ X₂ Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (hn : 0 < n) (hβ : 1 ≤ rectBeta n)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (k : Fin 2) {KH KΦ : ℝ}
    (h₁ : CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) (codeScore₁ W c A B) KH KΦ P)
    (h₂ : CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) (codeScore₂ W c A B) KH KΦ S) :
    let U := cellMean l.1.val (centeredIndicatorStack (fun i : A => c.enc₁ i.val) (rectInput₁ c A))
    let V := cellMean l.2.val (centeredIndicatorStack (fun j : B => c.enc₂ j.val) (rectInput₂ c B))
    expect (pairCellLaw W c A B P S l) (fun z => (cellReferenceError W c P S l z k)^2) ≤
      (8+cellReferenceErrorConstant W*rectBeta n*(‖U‖^2+‖V‖^2))/(n:ℝ) := by
  intro U V
  let μ := pairCellLaw W c A B P S l
  let J := l.1.val
  let K := l.2.val
  let f (z : RectangleObservation A B Y n) := cellInfoDensitySum W c J K z k
  let x (z : RectangleObservation A B Y n) := cellInteractionRaw W c J K z k + rectNoiseRaw W c z k
  let g (z : RectangleObservation A B Y n) := f z-x z
  let Y₁ (z : RectangleObservation A B Y n) := codeScore₁ W c A B z.1.1 k
  let Y₂ (z : RectangleObservation A B Y n) := codeScore₂ W c A B z.1.2 k
  let R (z : RectangleObservation A B Y n) := cellReferenceResidualSum W c J K z k
  let d : ℝ := (Fintype.card X₁:ℝ)+Fintype.card X₂
  let L := (channelMin W)⁻¹ + densityLogBound W
  let β := rectBeta n
  let E := ‖U‖^2+‖V‖^2
  let h0 : ℝ := ∑ t, ∑ a, ∑ b,
    cellInput₁ c J t a * rectDensityMean W c A B t a b k * cellInput₂ c K t b
  have hμ : IsPMF μ := pairCellLaw_isPMF W c A B hA hB P S l
  have hx : expect μ x = 0 := by
    unfold x
    rw [expect_add,cellInteractionRaw_mean_zero W c hA hB P S l,
      rectNoiseRaw_mean_zero W c hA hB P S l k, zero_add]
  have hgn : expect μ g = expect μ f := by
    unfold g
    rw [expect_sub,hx,sub_zero]
  have herror (z : RectangleObservation A B Y n) :
      cellReferenceError W c P S l z k = (g z-expect μ g)/Real.sqrt (n:ℝ) := by
    change (f z-expect μ f)/Real.sqrt (n:ℝ) - x z/Real.sqrt (n:ℝ) = _
    rw [hgn,← sub_div]
    unfold g
    ring
  have hnorm : expect μ (fun z => (cellReferenceError W c P S l z k)^2) = variance μ g/(n:ℝ) := by
    simp_rw [herror,div_pow,Real.sq_sqrt (Nat.cast_nonneg n),div_eq_inv_mul,expect_const_mul]
    rfl
  have hg : g = fun z => ((Y₁ z+Y₂ z)+R z)-h0 := by
    funext z
    have h := cellReference_decompose W c J K z k
    change f z = x z+(Y₁ z+Y₂ z)+R z-h0 at h
    unfold g
    linarith only [h]
  have hpJ : IsPMF (cellUniform J) :=
    cellUniform_isPMF J (P.nonempty_of_mem_parts l.1.property)
  have hpK : IsPMF (cellUniform K) :=
    cellUniform_isPMF K (S.nonempty_of_mem_parts l.2.property)
  have hfirst (w : A → ℝ) : expect μ (fun z => w z.1.1) = expect (cellUniform J) w := by
    exact (pairCell_message_expect W c hA hB P S l (fun m => w m.1)).trans (by
      rw [expect_prod_fst]
      congr 1
      funext a
      exact expect_const hpK (w a))
  have hsecond (w : B → ℝ) : expect μ (fun z => w z.1.2) = expect (cellUniform K) w := by
    exact (pairCell_message_expect W c hA hB P S l (fun m => w m.2)).trans (by
      rw [expect_prod_snd]
      congr 1
      funext b
      exact expect_const hpJ (w b))
  have hy₁ : variance μ Y₁ ≤ 1 := by
    unfold Y₁
    rw [variance_eq hμ,hfirst (fun m => (codeScore₁ W c A B m k)^2),
      hfirst (fun m => codeScore₁ W c A B m k),← variance_eq hpJ]
    exact score_variance_bound P l.1 _ (fun m => h₁.score_bound m k)
  have hy₂ : variance μ Y₂ ≤ 1 := by
    unfold Y₂
    rw [variance_eq hμ,hsecond (fun m => (codeScore₂ W c A B m k)^2),
      hsecond (fun m => codeScore₂ W c A B m k),← variance_eq hpK]
    exact score_variance_bound S l.2 _ (fun m => h₂.score_bound m k)
  have hr : variance μ R ≤ (1+2*β*d)*L^2*d*E := by
    have H := pairCell_additive_variance_le W c hA hB P S l
      ((zero_le_one : (0:ℝ) ≤ 1).trans hβ)
      (h₁.covariance_bound _ l.1.property) (h₂.covariance_bound _ l.2.property)
      (fun t a b y => cellReferenceResidual W c J K t a b y k) (fun t => L*cellShiftSize c J K t)
      (fun t a b y => cellReferenceResidual_abs_le W hW c hA hB
        (P.nonempty_of_mem_parts l.1.property) (S.nonempty_of_mem_parts l.2.property) t a b y k)
    change variance μ R ≤ (1+2*β*d)*(∑ t, (L*cellShiftSize c J K t)^2) at H
    have hB0 : 0 ≤ β := (zero_le_one : (0:ℝ) ≤ 1).trans hβ
    have hd : 0 ≤ d := by unfold d; positivity
    refine H.trans ?_
    simp_rw [mul_pow,← mul_sum]
    have hE : (∑ t, (cellShiftSize c J K t)^2) ≤ d*E :=
      cellShiftSize_energy c (P.nonempty_of_mem_parts l.1.property) (S.nonempty_of_mem_parts l.2.property)
    calc
      _ ≤ (1+2*β*d)*(L^2*(d*E)) := by gcongr
      _ = _ := by ring
  have hfactor : 2*(1+2*β*d)*L^2*d*E ≤ cellReferenceErrorConstant W*β*E := by
    have hβ' : 1 ≤ β := hβ
    have hd : 0 ≤ d := by unfold d; positivity
    have hE : 0 ≤ E := by unfold E; positivity
    have hmul := mul_le_mul_of_nonneg_left hβ' (show 0 ≤ 2*L^2*d*E by positivity)
    change _ ≤ (2*(1+2*d)*L^2*d)*β*E
    nlinarith only [hmul]
  rw [hnorm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  rw [hg,variance_shift_const hμ]
  have hσ := variance_sum_upper hμ (fun z => Y₁ z+Y₂ z) R
  have hL := variance_sum_upper hμ Y₁ Y₂
  linarith only [hσ,hL,hy₁,hy₂,hr,hfactor]

set_option maxHeartbeats 700000 in
/-- Averaging over the retained labels gives the mean squared error of both coordinates. -/
theorem retained_cellReference_error_bound (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y)
    (c : Code X₁ X₂ Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (hn : 0 < n) (hβ : 1 ≤ rectBeta n)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    {KH KΦ : ℝ}
    (h₁ : CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) (codeScore₁ W c A B) KH KΦ P)
    (h₂ : CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) (codeScore₂ W c A B) KH KΦ S) :
    expect (retainedJoint W c A B) (fun z =>
      ∑ k : Fin 2, (cellReferenceError W c P S (retainedPairTags P S z) z k)^2) ≤
      (16+4*cellReferenceErrorConstant W*rectBeta n*KΦ*rectDelta n)/(n:ℝ) := by
  let μ := retainedJoint W c A B
  let tags := retainedPairTags P S (n := n) (Y := Y)
  let V₁ (J : Finset A) := cellMean J
    (centeredIndicatorStack (fun i : A => c.enc₁ i.val) (rectInput₁ c A))
  let V₂ (K : Finset B) := cellMean K
    (centeredIndicatorStack (fun j : B => c.enc₂ j.val) (rectInput₂ c B))
  let E (l : P.parts × S.parts) := ‖V₁ l.1.val‖^2+‖V₂ l.2.val‖^2
  let D := cellReferenceErrorConstant W * rectBeta n
  have hD : 0 ≤ D := mul_nonneg (cellReferenceErrorConstant_nonneg W)
    ((zero_le_one : (0:ℝ) ≤ 1).trans hβ)
  let : Nonempty A := hA.coe_sort
  let : Nonempty B := hB.coe_sort
  let f₁ (i : A) := ‖V₁ (P.part i)‖^2
  let f₂ (j : B) := ‖V₂ (S.part j)‖^2
  have hf₁ : expect μ (fun z => f₁ z.1.1) ≤ KΦ*rectDelta n := by
    have h : expect μ (fun z => f₁ z.1.1) =
        expect (InfoTheory.dist μ (fun z => z.1.1)) f₁ := by
      simpa only [expect,mul_comm] using (sum_dist_mul μ (fun z => z.1.1) f₁).symm
    rw [h,firstRetainedMessage_uniform W c A B hB]
    simpa only [f₁,V₁,uniform_cell_conditional_mean] using h₁.mean_le
  have hf₂ : expect μ (fun z => f₂ z.1.2) ≤ KΦ*rectDelta n := by
    have h : expect μ (fun z => f₂ z.1.2) =
        expect (InfoTheory.dist μ (fun z => z.1.2)) f₂ := by
      simpa only [expect,mul_comm] using (sum_dist_mul μ (fun z => z.1.2) f₂).symm
    rw [h,secondRetainedMessage_uniform W c A B hA]
    simpa only [f₂,V₂,uniform_cell_conditional_mean] using h₂.mean_le
  have hE : expect (InfoTheory.dist μ tags) E ≤ 2*KΦ*rectDelta n := by
    have h : expect (InfoTheory.dist μ tags) E = expect μ (fun z => E (tags z)) := by
      simpa only [expect,mul_comm] using (sum_dist_mul μ tags E)
    rw [h]
    change expect μ (fun z => f₁ z.1.1 + f₂ z.1.2) ≤ _
    rw [expect_add]
    linarith only [hf₁,hf₂]
  have hμ := retainedJoint_isPMF W c hA hB
  have hk (k : Fin 2) :
      expect μ (fun z => (cellReferenceError W c P S (tags z) z k)^2) ≤
        (8+D*(2*KΦ*rectDelta n))/(n:ℝ) := by
    change expect μ (fun z => (cellReferenceError W c P S (tags z) (id z) k)^2) ≤ _
    rw [expect_label_rows hμ tags id (fun l z => (cellReferenceError W c P S l z k)^2)]
    calc
      _ ≤ ∑ l, InfoTheory.dist μ tags l * ((8 + D * E l)/(n:ℝ)) := by
        apply sum_le_sum
        intro l _
        exact mul_le_mul_of_nonneg_left
          (pairCell_reference_error_bound W hW c hA hB hn hβ P S l k h₁ h₂)
          ((hμ.dist tags).nonneg l)
      _ = expect (InfoTheory.dist μ tags) (fun l => (8+D*E l)/(n:ℝ)) :=
        sum_congr rfl fun _ _ => mul_comm _ _
      _ = (8 + D*expect (InfoTheory.dist μ tags) E)/(n:ℝ) := by
        rw [show (fun l => (8+D*E l)/(n:ℝ)) = (fun l => (n:ℝ)⁻¹*(8+D*E l)) from
          funext (fun _ => div_eq_inv_mul _ _),expect_const_mul,expect_add,
          expect_const (hμ.dist tags),expect_const_mul,← div_eq_inv_mul]
      _ ≤ _ := div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE hD))
        (Nat.cast_nonneg n)
  rw [expect_sum]
  calc
    _ ≤ ∑ _ : Fin 2, (8+D*(2*KΦ*rectDelta n))/(n:ℝ) := sum_le_sum fun k _ => hk k
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; dsimp [D]; ring

/-- The uniform bound in Lemma 11 vanishes as the blocklength tends to infinity. -/
theorem cellReference_error_rate_tendsto_zero (W : Channel X₁ X₂ Y) (KΦ : ℝ) :
    Tendsto (fun n : ℕ => (16+4*cellReferenceErrorConstant W*rectBeta n*KΦ*rectDelta n)/(n:ℝ))
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := outputCorrelation_normalized_errors (4*cellReferenceErrorConstant W*KΦ) 0
  have ht := (hn.const_mul (16:ℝ)).add he
  refine (by simpa only [mul_zero,zero_add] using ht :
    Tendsto (fun n : ℕ => (16:ℝ)*(n:ℝ)⁻¹+
      ((4*cellReferenceErrorConstant W*KΦ)*(rectBeta n*rectDelta n)+
        (0:ℝ)*Real.sqrt ((n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n))/(n:ℝ)) atTop (𝓝 0)).congr ?_
  intro n
  ring


/-- Lemma 11, as a common vanishing upper bound for both coordinates on every
eligible retained rectangle and pair of partitions. -/
theorem cell_reference_error_mean_square_vanishes (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y) (KH KΦ : ℝ) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop,
      ∀ {M₁ M₂ : ℕ} (c : Code X₁ X₂ Y n M₁ M₂)
        {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}, A.Nonempty → B.Nonempty →
      ∀ (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B)),
        CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A)
          (codeScore₁ W c A B) KH KΦ P →
        CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B)
          (codeScore₂ W c A B) KH KΦ S →
        expect (retainedJoint W c A B) (fun z =>
          ∑ k : Fin 2, (cellReferenceError W c P S (retainedPairTags P S z) z k)^2) ≤ f n := by
  refine ⟨_,cellReference_error_rate_tendsto_zero W KΦ,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),rectBeta_tendsto_top.eventually_ge_atTop (1:ℝ)] with n hn hβ
  intro M₁ M₂ c A B hA hB P S h₁ h₂
  exact retained_cellReference_error_bound W hW c hA hB hn hβ P S h₁ h₂


end
end DMMAC
