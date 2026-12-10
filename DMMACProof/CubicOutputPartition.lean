import DMMACProof.CubicNoiseVariance

/-! The independent product law on the three groups of output coordinates. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

abbrev ColorBlock {T : Type*} (tag : T → Fin 3) (k : Fin 3) := {t : T // tag t = k}

/-- Recover a time from its colored copy. -/
def threeColorEquiv {T : Type*} (tag : T → Fin 3) :
    ColorBlock tag 0 ⊕ (ColorBlock tag 1 ⊕ ColorBlock tag 2) ≃ T where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  invFun t := if h₀ : tag t = 0 then .inl ⟨t,h₀⟩
    else if h₁ : tag t = 1 then .inr (.inl ⟨t,h₁⟩)
    else .inr (.inr ⟨t,by
      have h : (tag t).val < 3 := (tag t).isLt
      have hh₀ : (tag t).val ≠ 0 := fun e => h₀ (Fin.ext e)
      have hh₁ : (tag t).val ≠ 1 := fun e => h₁ (Fin.ext e)
      apply Fin.ext
      change (tag t).val = 2
      omega⟩)
  left_inv := by
    rintro (t | t | t)
    · dsimp
      simp [t.property]
    · dsimp
      simp [t.property,show (1:Fin 3) ≠ 0 by decide]
    · dsimp
      simp [t.property,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  right_inv := by
    intro t
    dsimp
    split
    · rfl
    · split <;> rfl

variable {T I J K Y : Type*}

def splitThreeWords (e : I ⊕ (J ⊕ K) ≃ T) :
    (T → Y) ≃ (I → Y) × (J → Y) × (K → Y) where
  toFun y := (fun i => y (e (.inl i)),fun j => y (e (.inr (.inl j))),
    fun k => y (e (.inr (.inr k))))
  invFun z t := Sum.elim z.1 (Sum.elim z.2.1 z.2.2) (e.symm t)
  left_inv y := by
    funext t
    obtain ⟨i,rfl⟩ := e.surjective t
    change Sum.elim (fun j => y (e (.inl j)))
      (Sum.elim (fun j => y (e (.inr (.inl j)))) (fun j => y (e (.inr (.inr j)))))
      (e.symm (e i)) = _
    rw [Equiv.symm_apply_apply]
    rcases i with i | i | i <;> rfl
  right_inv z := by
    rcases z with ⟨x,y,z⟩
    simp [Equiv.symm_apply_apply]

variable [Fintype T] [Fintype I] [Fintype J] [Fintype K] [Fintype Y]

theorem prodPMF_splitThreeWords (e : I ⊕ (J ⊕ K) ≃ T) (p : T → Y → ℝ)
    (y : (I → Y) × (J → Y) × (K → Y)) :
    prodPMF p ((splitThreeWords e).symm y) =
      prodDist (prodPMF (fun i => p (e (.inl i))))
        (prodDist (prodPMF (fun j => p (e (.inr (.inl j)))))
          (prodPMF (fun k => p (e (.inr (.inr k)))))) y := by
  unfold prodPMF prodDist
  rw [← e.prod_comp]
  simp only [Fintype.prod_sum_type]
  congr 1
  · apply prod_congr rfl
    intro i _
    change p (e (.inl i)) (Sum.elim y.1 (Sum.elim y.2.1 y.2.2) (e.symm (e (.inl i)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  congr 1
  · apply prod_congr rfl
    intro j _
    change p (e (.inr (.inl j)))
      (Sum.elim y.1 (Sum.elim y.2.1 y.2.2) (e.symm (e (.inr (.inl j))))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · apply prod_congr rfl
    intro k _
    change p (e (.inr (.inr k)))
      (Sum.elim y.1 (Sum.elim y.2.1 y.2.2) (e.symm (e (.inr (.inr k))))) = _
    rw [Equiv.symm_apply_apply]
    rfl

theorem expect_transfer_equiv {X Z : Type*} [Fintype X] [Fintype Z] (e : X ≃ Z)
    (p : X → ℝ) (q : Z → ℝ) (h : ∀ z, p (e.symm z) = q z) (f : Z → ℝ) :
    expect p (fun x => f (e x)) = expect q f := by
  unfold expect
  rw [← e.symm.sum_comp (fun x => f (e x) * p x)]
  exact sum_congr rfl fun z _ => by rw [Equiv.apply_symm_apply,h]

theorem variance_transfer_equiv {X Z : Type*} [Fintype X] [Fintype Z] (e : X ≃ Z)
    (p : X → ℝ) (q : Z → ℝ) (h : ∀ z, p (e.symm z) = q z) (f : Z → ℝ) :
    variance p (fun x => f (e x)) = variance q f := by
  unfold variance
  rw [expect_transfer_equiv e p q h f]
  exact expect_transfer_equiv e p q h (fun z => (f z-expect q f)^2)

/-- Grouping the output word by its three colors turns the memoryless law
into the product of the three restricted word laws. -/
theorem variance_prodPMF_splitThreeWords (e : I ⊕ (J ⊕ K) ≃ T) (p : T → Y → ℝ)
    (g : (I → Y) × (J → Y) × (K → Y) → ℝ) :
    variance (prodPMF p) (fun y => g (splitThreeWords e y)) =
      variance (prodDist (prodPMF (fun i => p (e (.inl i))))
        (prodDist (prodPMF (fun j => p (e (.inr (.inl j)))))
          (prodPMF (fun k => p (e (.inr (.inr k))))))) g :=
  variance_transfer_equiv (splitThreeWords e) _ _ (prodPMF_splitThreeWords e p) g

/-- Product row variance for any finite set of positions. -/
theorem product_linear_variance_fintype (p f : T → Y → ℝ) (hp : ∀ t, IsPMF (p t)) :
    variance (prodPMF p) (fun y => ∑ t, f t (y t)) = ∑ t, variance (p t) (f t) := by
  let e := Fintype.equivFin T
  let e' := Equiv.arrowCongr e (Equiv.refl Y)
  let q := fun k => p (e.symm k)
  let g := fun y : Fin (Fintype.card T) → Y => ∑ k, f (e.symm k) (y k)
  have hd (y : Fin (Fintype.card T) → Y) : prodPMF p (e'.symm y) = prodPMF q y := by
    unfold prodPMF
    rw [← e.symm.prod_comp]
    unfold q
    apply prod_congr rfl
    intro k _
    change p (e.symm k) (y (e (e.symm k))) = _
    rw [Equiv.apply_symm_apply]
  have he (x : T → Y) : (∑ t, f t (x t)) = g (e' x) := by
    exact (e.symm.sum_comp (fun t => f t (x t))).symm
  simp_rw [he]
  rw [variance_transfer_equiv e' _ _ hd g,product_linear_variance (fun t => hp (e.symm t))]
  exact e.symm.sum_comp (fun t => variance (p t) (f t))

theorem variance_affine_readout {p : Y → ℝ} (hp : IsPMF p)
    (f : Y → ℝ) (c s : ℝ) :
    variance p (fun y => c*(f y-s)) = c^2 * variance p f := by
  unfold variance
  rw [expect_const_mul,expect_sub,expect_const hp,← expect_const_mul]
  congr 1
  funext y
  ring

theorem product_anchored_readout_variance (p f : T → Y → ℝ) (s w : T → ℝ)
    (hp : ∀ t, IsPMF (p t)) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ t y, |f t y| ≤ c) :
    variance (prodPMF p) (fun y => ∑ t, w t * (f t (y t)-s t)) ≤ c^2 * ∑ t, (w t)^2 := by
  rw [product_linear_variance_fintype p (fun t y => w t*(f t y-s t)) hp,mul_sum]
  apply sum_le_sum
  intro t _
  rw [variance_affine_readout (hp t),mul_comm (c^2)]
  exact mul_le_mul_of_nonneg_left (variance_bounded_readout (hp t) _ hc (hf t)) (sq_nonneg _)

/-- A linear combination of the side-row forms uses the transposed
coefficient matrix. Its row variance bound is therefore the squared
operator bound times the one-letter variance bound. -/
theorem product_side_readout_variance (p f : J → Y → ℝ) (s : J → ℝ)
    (k : I → J → ℝ) (w : I → ℝ) (hp : ∀ t, IsPMF (p t)) {c b : ℝ} (hc : 0 ≤ c)
    (hf : ∀ t y, |f t y| ≤ c)
    (hk : ∀ v : I → ℝ, ∑ j, (∑ i, v i*k i j)^2 ≤ b^2 * ∑ i, (v i)^2) :
    variance (prodPMF p) (fun y => ∑ i, w i * ∑ j, k i j * (f j (y j)-s j)) ≤
      c^2*b^2 * ∑ i, (w i)^2 := by
  have he (y : J → Y) : (∑ i, w i * ∑ j, k i j * (f j (y j)-s j)) =
      ∑ j, (∑ i, w i*k i j) * (f j (y j)-s j) := by
    simp only [mul_sum,sum_mul,mul_assoc]
    exact sum_comm
  simp_rw [he]
  exact (product_anchored_readout_variance p f s _ hp hc hf).trans
    ((mul_le_mul_of_nonneg_left (hk w) (sq_nonneg c)).trans_eq (by rw [mul_assoc]))

end
end DMMAC
