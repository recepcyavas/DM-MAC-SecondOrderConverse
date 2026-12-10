import DMMACProof.PartCReferenceShift
import DMMACProof.TableVariance
import DMMACProof.FiniteCovarianceBounds

/-! The variance of an additive table of input and output symbols within a cell pair. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section

private theorem finite_variance_joint {M T : Type*} [Fintype M] [Fintype T]
    {p : M → ℝ} {K : M → T → ℝ} (hp : IsPMF p) (hK : IsChannel K) (f : M × T → ℝ) :
    variance (jointOf p K) f =
      expect p (fun m => variance (K m) (fun y => f (m,y))) +
        variance p (fun m => expect (K m) (fun y => f (m,y))) := by
  rw [variance_eq (jointOf_isPMF hp hK), finite_joint_expect, finite_joint_expect, variance_eq hp]
  simp_rw [variance_eq (hK _), expect_sub]
  ring

private theorem expect_abs_bound {T : Type*} [Fintype T] {p : T → ℝ} (hp : IsPMF p)
    (f : T → ℝ) {B : ℝ} (hB : ∀ y, |f y| ≤ B) : |expect p f| ≤ B := by
  apply abs_le.mpr
  constructor
  · rw [← expect_const hp (-B)]
    exact expect_mono hp.nonneg fun y => (abs_le.mp (hB y)).1
  · rw [← expect_const hp B]
    exact expect_mono hp.nonneg fun y => (abs_le.mp (hB y)).2

/-- Independent coordinates contribute their separate variance bounds even when
the deterministic bound is different at each position. -/
private theorem word_variance_sum_le {Y : Type*} [Fintype Y] {n : ℕ}
    {p : Fin n → Y → ℝ} (hp : ∀ t, IsPMF (p t)) (f : Fin n → Y → ℝ)
    (B : Fin n → ℝ) (hB : ∀ t y, |f t y| ≤ B t) :
    variance (prodPMF p) (fun y => ∑ t, f t (y t)) ≤ ∑ t, (B t)^2 := by
  let u (t : Fin n) (b : Y) := f t b - expect (p t) (f t)
  have hmean (t : Fin n) : expect (prodPMF p) (fun y => f t (y t)) = expect (p t) (f t) := by
    calc
      _ = ∑ y : Fin n → Y, prodPMF p y * f t (y t) := sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ b : Y, p t b * f t b := sum_prodPMF_mul_eval hp t _
      _ = _ := sum_congr rfl fun _ _ => mul_comm _ _
  have he : variance (prodPMF p) (fun y => ∑ t, f t (y t)) =
      expect (prodPMF p) (fun y => (∑ t, u t (y t))^2) := by
    unfold variance
    rw [expect_sum]
    simp_rw [hmean,← sum_sub_distrib]
    rfl
  rw [he]
  have h0 (t : Fin n) : ∑ b, p t b*u t b = 0 := by
    calc
      _ = expect (p t) (u t) := sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := by simp [u,expect_sub,expect_const (hp t)]
  have h1 (t : Fin n) : ∑ b, p t b * (u t b*u t b) ≤ (B t)^2 := by
    calc
      _ = variance (p t) (f t) := by
        unfold variance expect
        apply sum_congr rfl
        intro b _
        change p t b*(u t b*u t b) = (u t b)^2*p t b
        ring
      _ ≤ expect (p t) (fun b => (f t b)^2) := by
        rw [variance_eq (hp t)]
        exact sub_le_self _ (sq_nonneg _)
      _ ≤ _ := by
        rw [← expect_const (hp t) ((B t)^2)]
        exact expect_mono (hp t).nonneg fun b => by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB t b) 2
  have hexp : expect (prodPMF p) (fun y => (∑ t, u t (y t))^2) =
      ∑ i, ∑ j, (∑ y : Fin n → Y, (∏ t, p t (y t))*(u i (y i)*u j (y j))) := by
    unfold expect prodPMF
    simp_rw [sq,sum_mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [hexp]
  calc
    _ = ∑ i, ∑ b, p i b*(u i b*u i b) := by
      apply sum_congr rfl
      intro i _
      simp_rw [sum_prod_mul_apply_mul_apply hp]
      rw [sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji,h0]
      · simp
    _ ≤ _ := sum_le_sum fun i _ => h1 i

private theorem cell_projection_variance {M I : Type*} [Fintype M] [Fintype I]
    (D : Finset M) (Z : M → EuclideanSpace ℝ I) {β : ℝ} (h : CellCovBound β D Z)
    (v : EuclideanSpace ℝ I) :
    variance (cellUniform D) (fun m => ⟪v,Z m⟫_ℝ) ≤ 2*β*‖v‖^2 := by
  have hv : meanVec (cellUniform D) Z = cellMean D Z := by
    ext i
    change expect (cellUniform D) (fun m => Z m i) = cellMean D Z i
    rw [expect_cellUniform,cellMean_apply]
  unfold variance
  rw [expect_innerVec,hv,expect_cellUniform]
  have ht := h v
  unfold centeredProj at ht
  simpa only [inner_sub_right] using ht

/-- Conditional output noise and the means of bounded tables are controlled separately. -/
private theorem message_channel_additive_variance_le {M N X Z Y : Type*}
    [Fintype M] [Fintype N] [Fintype X] [Fintype Z] [Fintype Y] {n : ℕ}
    {p : M → ℝ} {q : N → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (w : X × Z → Y → ℝ) (hW : IsChannel w)
    (x : M → Fin n → X) (z : N → Fin n → Z)
    (r : Fin n → X → ℝ) (s : Fin n → Z → ℝ)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (h₁ : ∀ v : EuclideanSpace ℝ (Fin n × X),
      variance p (fun m => ⟪v,centeredIndicatorStack x r m⟫_ℝ) ≤ b₁*‖v‖^2)
    (h₂ : ∀ v : EuclideanSpace ℝ (Fin n × Z),
      variance q (fun m => ⟪v,centeredIndicatorStack z s m⟫_ℝ) ≤ b₂*‖v‖^2)
    (f : Fin n → X → Z → Y → ℝ) (G : Fin n → ℝ) (hG : ∀ t a b y, |f t a b y| ≤ G t) :
    let K := fun m : M × N => prodPMF (fun t => w (x m.1 t,z m.2 t))
    variance (jointOf (prodDist p q) K) (fun v =>
      ∑ t, f t (x v.1.1 t) (z v.1.2 t) (v.2 t)) ≤
        (1 + ((Fintype.card X:ℝ)*b₁+(Fintype.card Z:ℝ)*b₂)) * ∑ t, (G t)^2 := by
  intro K
  let h (m : M × N) (ys : Fin n → Y) := ∑ t, f t (x m.1 t) (z m.2 t) (ys t)
  let ψ (t : Fin n) (a : X) (b : Z) := expect (w (a,b)) (f t a b)
  let E := ∑ t, (G t)^2
  let D := (Fintype.card X:ℝ)*b₁+(Fintype.card Z:ℝ)*b₂
  have hK : IsChannel K := fun _ => prodPMF_isPMF (fun _ => hW _)
  have hψ (t : Fin n) (a : X) (b : Z) : |ψ t a b| ≤ G t :=
    expect_abs_bound (hW (a,b)) _ (hG t a b)
  have he (m : M × N) : expect (K m) (h m) = ∑ t, ψ t (x m.1 t) (z m.2 t) := by
    unfold h
    rw [expect_sum]
    apply sum_congr rfl
    intro t _
    calc
      _ = ∑ ys : Fin n → Y, K m ys *
          f t (x m.1 t) (z m.2 t) (ys t) := sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ a, w (x m.1 t,z m.2 t) a*f t (x m.1 t) (z m.2 t) a :=
          sum_prodPMF_mul_eval (fun i => hW (x m.1 i,z m.2 i)) t _
      _ = _ := sum_congr rfl fun _ _ => mul_comm _ _
  have hnoise (m : M × N) : variance (K m) (h m) ≤ E :=
    word_variance_sum_le (fun i => hW (x m.1 i,z m.2 i))
      (fun t => f t (x m.1 t) (z m.2 t)) G (fun t a => hG t _ _ a)
  have hmean : variance (prodDist p q) (fun m => expect (K m) (h m)) ≤ D*E := by
    simp_rw [he]
    exact product_table_variance hp hq x z r s ψ G hψ hb₁ hb₂ h₁ h₂
  have htot : variance (jointOf (prodDist p q) K) (fun m => h m.1 m.2) =
      expect (prodDist p q) (fun m => variance (K m) (h m)) +
      variance (prodDist p q) (fun m => expect (K m) (h m)) :=
    finite_variance_joint (hp.prodDist hq) hK _
  change variance (jointOf (prodDist p q) K) (fun m => h m.1 m.2) ≤ (1+D)*E
  rw [htot,add_mul,one_mul]
  apply add_le_add _ hmean
  exact (expect_mono (hp.prodDist hq).nonneg hnoise).trans_eq
    (expect_const (hp.prodDist hq) E)

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

theorem pairCell_additive_variance_le (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) {β : ℝ} (hβ : 0 ≤ β)
    (h₁ : CellCovBound β l.1.val (centeredIndicatorStack (fun i : A => c.enc₁ i.val) (rectInput₁ c A)))
    (h₂ : CellCovBound β l.2.val (centeredIndicatorStack (fun j : B => c.enc₂ j.val) (rectInput₂ c B)))
    (f : Fin n → X₁ → X₂ → Y → ℝ) (G : Fin n → ℝ) (hG : ∀ t a b y, |f t a b y| ≤ G t) :
    variance (pairCellLaw W c A B P S l) (fun z =>
      ∑ t, f t (c.enc₁ z.1.1.val t) (c.enc₂ z.1.2.val t) (z.2 t)) ≤
        (1 + 2*β*((Fintype.card X₁:ℝ)+Fintype.card X₂)) * ∑ t, (G t)^2 := by
  let x := fun i : A => c.enc₁ i.val
  let z := fun j : B => c.enc₂ j.val
  have hp := cellUniform_isPMF _ (P.nonempty_of_mem_parts l.1.property)
  have hq := cellUniform_isPMF _ (S.nonempty_of_mem_parts l.2.property)
  rw [pairCellLaw_eq_joint W c A B hA hB]
  have h := message_channel_additive_variance_le hp hq W.transition W.stochastic x z (rectInput₁ c A)
    (rectInput₂ c B) (by positivity : 0 ≤ 2*β) (by positivity : 0 ≤ 2*β)
    (cell_projection_variance _ _ h₁) (cell_projection_variance _ _ h₂) f G hG
  dsimp only at h
  have heq : (1+((Fintype.card X₁:ℝ)*(2*β)+(Fintype.card X₂:ℝ)*(2*β)))*(∑ t, (G t)^2) =
      (1+2*β*((Fintype.card X₁:ℝ)+Fintype.card X₂))*(∑ t, (G t)^2) := by ring
  exact h.trans_eq heq

end
end DMMAC
