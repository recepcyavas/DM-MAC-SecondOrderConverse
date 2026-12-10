import DMMACProof.AdderCubicCell
import DMMACProof.CubicRestrictedRows
import DMMACProof.CubicCodewordBound

/-! The cubic variance bounds on an actual pair of adder subcodes. -/
namespace DMMAC
open InfoTheory Matrix
open Finset hiding expect
open scoped Matrix.Norms.L2Operator
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def adderCellWord (W : Channel Bool Bool Y) (c : Code Bool Bool Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (m : J × K) : (Fin n → Y) → ℝ :=
  W.blockLaw (c.enc₁ m.1.val.val) (c.enc₂ m.2.val.val)

def adderCellSubcodeLaw (W : Channel Bool Bool Y) (c : Code Bool Bool Y n M₁ M₂)
    (J : Finset A) (K : Finset B) : ((J × K) × (Fin n → Y)) → ℝ :=
  jointOf (prodDist (uniformPMF J) (uniformPMF K)) (adderCellWord W c J K)

def adderCubicSide {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (tag : Fin n → Fin 3) (side : Fin 3) (rows : Fin n → Fin n → ℝ)
    (i : Fin n) (y : Fin n → Y) : ℝ :=
  ∑ t, cubicRestrictedRows tag side rows i t * adderCellSideReadout r c J K t (y t)

def adderCubicWordFactor (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (tag : Fin n → Fin 3) (side : Fin 3) (rows : Fin n → Fin n → ℝ)
    (i : Fin n) (m : J × K) : ℝ :=
  cubicWordRow (cubicRestrictedRows tag side rows) (binaryCellVector J fun w => c.enc₁ w.val) i m.1 +
    cubicWordRow (cubicRestrictedRows tag side rows) (binaryCellVector K fun w => c.enc₂ w.val) i m.2

theorem masked_row_sum_on_anchor {T : Type*} [Fintype T]
    (tag : T → Fin 3) (l : Fin 3) (R : T → T → ℝ) (i : ColorBlock tag 0) (f : T → ℝ) :
    (∑ t, cubicRestrictedRows tag l R i.val t*f t) =
      ∑ t : ColorBlock tag l, R i.val t.val*f t.val := by
  rw [sum_colorBlock tag l (fun t => R i.val t*f t)]
  exact sum_congr rfl fun t _ => by
    by_cases ht : tag t=l <;> simp [cubicRestrictedRows,i.property,ht]

private theorem expect_product_row_sum {T : Type*} [Fintype T] [DecidableEq T]
    (p f : T → Y → ℝ) (hp : ∀ t, IsPMF (p t)) :
    expect (prodPMF p) (fun y => ∑ t, f t (y t)) = ∑ t, expect (p t) (f t) := by
  rw [expect_sum]
  apply sum_congr rfl
  intro t _
  calc
    _ = ∑ y, prodPMF p y * f t (y t) := sum_congr rfl (fun y _ => mul_comm _ _)
    _ = ∑ y, p t y * f t y := sum_prodPMF_mul_eval hp t (f t)
    _ = _ := sum_congr rfl (fun y _ => mul_comm _ _)

theorem pairCell_expect_subcode_output (W : Channel Bool Bool Y)
    (c : Code Bool Bool Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (g : (Fin n → Y) → ℝ) :
    expect (pairCellLaw W c A B P S l) (fun z => g z.2) =
      expect (adderCellSubcodeLaw W c l.1.val l.2.val) (fun z => g z.2) := by
  rw [pairCell_expect_rows W c A B hA hB P S l,adderCellSubcodeLaw,finite_joint_expect,expect_prod_fst]
  let f (a : A) (b : B) := expect (W.blockLaw (c.enc₁ a.val) (c.enc₂ b.val)) g
  change cellAvg l.1.val (fun a => cellAvg l.2.val (f a)) =
    expect (uniformPMF l.1.val) (fun a => expect (uniformPMF l.2.val) (fun b => f a.val b.val))
  simp only [expect_uniform_cell_subtype]
  exact (expect_uniform_cell_subtype l.1.val (fun a => cellAvg l.2.val (f a))).symm

private theorem pairCell_variance_subcode_output (W : Channel Bool Bool Y)
    (c : Code Bool Bool Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (g : (Fin n → Y) → ℝ) :
    variance (pairCellLaw W c A B P S l) (fun z => g z.2) =
      variance (adderCellSubcodeLaw W c l.1.val l.2.val) (fun z => g z.2) := by
  have hJ := P.nonempty_of_mem_parts l.1.property
  have hK := S.nonempty_of_mem_parts l.2.property
  let : Nonempty l.1.val := hJ.coe_sort
  let : Nonempty l.2.val := hK.coe_sort
  have h : IsPMF (adderCellSubcodeLaw W c l.1.val l.2.val) :=
    jointOf_isPMF (uniformPMF_isPMF.prodDist uniformPMF_isPMF) (fun _ => W.blockLaw_isPMF _ _)
  rw [variance_eq (pairCellLaw_isPMF W c A B hA hB P S l),variance_eq h,
    pairCell_expect_subcode_output W c hA hB P S l (fun y => (g y)^2),
    pairCell_expect_subcode_output W c hA hB P S l g]

private theorem offDiag_row_sq_le {M : Type*} [Fintype M] (J : Finset M)
    (word : M → Fin n → Bool) {b T : ℝ} (h : BinaryCellMomentBounds J word b T) (i : Fin n) :
    ∑ j, (binaryCellOffDiag J word i j)^2 ≤ b/4 := by
  apply (sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => ?_).trans (h.row_sq i)
  rw [binaryCellOffDiag_apply]
  split_ifs <;> simp [sq_nonneg]

private theorem abs_expect_bounded {p : Y → ℝ} (hp : IsPMF p) (f : Y → ℝ) (a : ℝ)
    (h : ∀ y, |f y| ≤ a) : |expect p f| ≤ a := by
  apply abs_le.mpr
  constructor
  · rw [← expect_const hp (-a)]
    exact expect_mono hp.nonneg (fun y => (abs_le.1 (h y)).1)
  · rw [← expect_const hp a]
    exact expect_mono hp.nonneg (fun y => (abs_le.1 (h y)).2)

def adderCubicSide₁ {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B) (tag : Fin n → Fin 3) :=
  adderCubicSide r c J K tag 1 (adderCellRows₁ c J)

def adderCubicSide₂ {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B) (tag : Fin n → Fin 3) :=
  adderCubicSide r c J K tag 2 (adderCellRows₂ c K)

structure AdderCubicSideBounds {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B) (tag : Fin n → Fin 3)
    (β L : ℝ) : Prop where
  first_sq : ∀ i, expect (adderCellSubcodeLaw W c J K)
    (fun z => (adderCubicSide₁ r c J K tag i z.2)^2) ≤ L*β*adderRowSquare (adderCellRows₁ c J) i
  second_sq : ∀ i, expect (adderCellSubcodeLaw W c J K)
    (fun z => (adderCubicSide₂ r c J K tag i z.2)^2) ≤ L*β*adderRowSquare (adderCellRows₂ c K) i
  product_sq : ∀ i, expect (adderCellSubcodeLaw W c J K)
    (fun z => (adderCubicSide₁ r c J K tag i z.2)^2*(adderCubicSide₂ r c J K tag i z.2)^2) ≤
    L^2*β^2*adderRowSquare (adderCellRows₁ c J) i*adderRowSquare (adderCellRows₂ c K) i

private theorem expect_split_second_fst {X Z U : Type*} [Fintype X] [Fintype Z] [Fintype U]
    {p : X → ℝ} {q : Z → ℝ} {s : U → ℝ} (hp : IsPMF p) (hs : IsPMF s) (f : Z → ℝ) :
    expect (prodDist p (prodDist q s)) (fun z => f z.2.1) = expect q f := by
  rw [expect_prod_fst]
  change expect p (fun _ => expect (prodDist q s) (fun y => f y.1)) = _
  rw [expect_const hp,expect_prod_fst]
  simp_rw [expect_const hs]

private theorem expect_split_second_snd {X Z U : Type*} [Fintype X] [Fintype Z] [Fintype U]
    {p : X → ℝ} {q : Z → ℝ} {s : U → ℝ} (hp : IsPMF p) (hq : IsPMF q) (f : U → ℝ) :
    expect (prodDist p (prodDist q s)) (fun z => f z.2.2) = expect s f := by
  rw [expect_prod_fst]
  change expect p (fun _ => expect (prodDist q s) (fun y => f y.2)) = _
  rw [expect_const hp,expect_prod_snd]
  simp_rw [expect_const hq]

/-- The conditional channel-noise contribution averaged over the actual
messages in the two subcodes. -/
theorem adderCellCubicNoise_le {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (J : Finset A) (K : Finset B) (hJ : J.Nonempty) (hK : K.Nonempty) (tag : Fin n → Fin 3)
    {β L T : ℝ} (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (hAnchor : ∀ i y, |adderCellAnchorRaw r c J i y| ≤ L)
    (hSide : ∀ y, |r.sumReadout y| ≤ L)
    (h₁ : BinaryCellMomentBounds J (fun m => c.enc₁ m.val) (2*β) T)
    (h₂ : BinaryCellMomentBounds K (fun m => c.enc₂ m.val) (2*β) T)
    (hm : AdderCubicSideBounds r c J K tag β L) :
    expect (prodDist (uniformPMF J) (uniformPMF K))
      (fun m => variance (adderCellWord W c J K m) (adderCellCubic r c J K tag)) ≤
      (L^4/4+64*L^5)*β^4*(n:ℝ) := by
  let I₀ := ColorBlock tag 0
  let I₁ := ColorBlock tag 1
  let I₂ := ColorBlock tag 2
  -- Use the same enumeration of the function spaces as the product variance lemmas.
  letI : DecidableEq I₀ := Classical.decEq I₀
  letI : DecidableEq I₁ := Classical.decEq I₁
  letI : DecidableEq I₂ := Classical.decEq I₂
  let e := splitThreeWords (Y := Y) (threeColorEquiv tag)
  let g := adderCellCubic r c J K tag
  let μ := prodDist (uniformPMF J) (uniformPMF K)
  let : Nonempty J := hJ.coe_sort
  let : Nonempty K := hK.coe_sort
  have hμ : IsPMF μ := uniformPMF_isPMF.prodDist uniformPMF_isPMF
  let Q (m : J × K) (t : Fin n) := W.transition (c.enc₁ m.1.val.val t,c.enc₂ m.2.val.val t)
  let p (m : J × K) := prodPMF (fun (i : I₀) => Q m i.val)
  let q (m : J × K) := prodPMF (fun (i : I₁) => Q m i.val)
  let s (m : J × K) := prodPMF (fun (i : I₂) => Q m i.val)
  have hp (m : J × K) : IsPMF (p m) := prodPMF_isPMF (fun _ => W.stochastic _)
  have hq (m : J × K) : IsPMF (q m) := prodPMF_isPMF (fun _ => W.stochastic _)
  have hs (m : J × K) : IsPMF (s m) := prodPMF_isPMF (fun _ => W.stochastic _)
  let shift (t : Fin n) :=
    expect (outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)) (adderCellAnchorRaw r c J t)
  let R (i : I₀) (y : I₀ → Y) := adderCellAnchorRaw r c J i (y i)-shift i
  let H₁ := adderCellRows₁ c J
  let H₂ := adderCellRows₂ c K
  let U (i : I₀) (y : I₁ → Y) := ∑ t : I₁, H₁ i t*adderCellSideReadout r c J K t (y t)
  let V (i : I₀) (y : I₂ → Y) := ∑ t : I₂, H₂ i t*adderCellSideReadout r c J K t (y t)
  have hx (i : I₀) (y : Fin n → Y) : adderCubicSide₁ r c J K tag i y = U i (e y).2.1 :=
    masked_row_sum_on_anchor tag 1 H₁ i (fun t => adderCellSideReadout r c J K t (y t))
  have hz (i : I₀) (y : Fin n → Y) : adderCubicSide₂ r c J K tag i y = V i (e y).2.2 :=
    masked_row_sum_on_anchor tag 2 H₂ i (fun t => adderCellSideReadout r c J K t (y t))
  have heK (m : J × K) (y : (I₀ → Y) × (I₁ → Y) × (I₂ → Y)) :
      adderCellWord W c J K m (e.symm y) = prodDist (p m) (prodDist (q m) (s m)) y :=
    prodPMF_splitThreeWords (threeColorEquiv tag) (Q m) y
  have hvar (m : J × K) :
      variance (adderCellWord W c J K m) g =
        variance (prodDist (p m) (prodDist (q m) (s m))) (cubicReadout R U V) :=
    variance_transfer_equiv e _ _ (heK m) (cubicReadout R U V)
  have hshift (t : Fin n) : |shift t| ≤ L :=
    abs_expect_bounded (outputLaw_isPMF W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t))
      _ L (hAnchor t)
  have hR : ∀ (m : J × K) (w : I₀ → ℝ),
      variance (p m) (fun y => ∑ i, w i*R i y) ≤ L^2*∑ i, (w i)^2 := by
    intro m w
    exact product_anchored_readout_variance (fun i : I₀ => Q m i.val)
      (fun i => adderCellAnchorRaw r c J i.val) (fun i => shift i.val) w
      (fun i => W.stochastic (c.enc₁ m.1.val.val i.val,c.enc₂ m.2.val.val i.val)) hL
      (fun i => hAnchor i.val)
  have hb₄ : 0 ≤ 4*β := by positivity
  have hk₁ := cubic_transpose_bound_of_opNorm H₁ hb₄ (h₁.offDiag_op.trans_eq (by ring))
  have hk₂ := cubic_transpose_bound_of_opNorm H₂ hb₄ (h₂.offDiag_op.trans_eq (by ring))
  let a (t : Fin n) := adderCellProb₁ c J t+adderCellProb₂ c K t
  have hU : ∀ (m : J × K) (w : I₀ → ℝ),
      variance (q m) (fun y => ∑ i, w i*U i y) ≤ L^2*(4*β)^2*∑ i, (w i)^2 := by
    intro m w
    have he (i : I₀) (y : I₁ → Y) : U i y = ∑ t : I₁, H₁ i t*(r.sumReadout (y t)-a t) := by
      exact sum_congr rfl fun t _ => by dsimp [adderCellSideReadout,BinaryAdderReadouts.centeredSum,a]; ring
    simp_rw [he]
    exact product_side_readout_variance (fun i : I₁ => Q m i.val)
      (fun _ => r.sumReadout) (fun i => a i.val) (fun (i : I₀) t => H₁ i.val t.val) w
      (fun i => W.stochastic (c.enc₁ m.1.val.val i.val,c.enc₂ m.2.val.val i.val)) hL (fun _ => hSide)
      (cubic_restricted_transpose_bound tag 1 H₁ hk₁)
  have hV : ∀ (m : J × K) (w : I₀ → ℝ),
      variance (s m) (fun y => ∑ i, w i*V i y) ≤ L^2*(4*β)^2*∑ i, (w i)^2 := by
    intro m w
    have he (i : I₀) (y : I₂ → Y) : V i y = ∑ t : I₂, H₂ i t*(r.sumReadout (y t)-a t) := by
      exact sum_congr rfl fun t _ => by dsimp [adderCellSideReadout,BinaryAdderReadouts.centeredSum,a]; ring
    simp_rw [he]
    exact product_side_readout_variance (fun i : I₂ => Q m i.val)
      (fun _ => r.sumReadout) (fun i => a i.val) (fun (i : I₀) t => H₂ i.val t.val) w
      (fun i => W.stochastic (c.enc₁ m.1.val.val i.val,c.enc₂ m.2.val.val i.val)) hL (fun _ => hSide)
      (cubic_restricted_transpose_bound tag 2 H₂ hk₂)
  have hBound (i : I₀) (y : I₀ → Y) : |R i y| ≤ 2*L := by
    have ha := abs_le.1 (hAnchor i.val (y i))
    have hb := abs_le.1 (hshift i.val)
    change |adderCellAnchorRaw r c J i (y i)-shift i| ≤ 2*L
    exact abs_le.2 ⟨by linarith only [ha.1,hb.2],by linarith only [ha.2,hb.1]⟩
  have hrow₁ (i : Fin n) : adderRowSquare H₁ i ≤ β/2 :=
    (offDiag_row_sq_le J _ h₁ i).trans_eq (by ring)
  have hrow₂ (i : Fin n) : adderRowSquare H₂ i ≤ β/2 :=
    (offDiag_row_sq_le K _ h₂ i).trans_eq (by ring)
  have hsz : (Fintype.card I₀:ℝ) ≤ n := by
    exact_mod_cast (Fintype.card_subtype_le (fun t : Fin n => tag t=0)).trans_eq (Fintype.card_fin n)
  have hcap {D : ℝ} (hD : 0 ≤ D) (f : I₀ → ℝ) (hf : ∀ i, f i ≤ D) :
      (∑ i, f i) ≤ (n:ℝ)*D := by
    calc
      _ ≤ ∑ _ : I₀, D := sum_le_sum fun i _ => hf i
      _ = (Fintype.card I₀:ℝ)*D := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsz hD
  let S₀ := (n:ℝ)*(L^2*β^2*(β/2)^2)
  let S₁ := (n:ℝ)*(L*β*(β/2))
  have hS₀ : (∑ i, expect μ (fun m => expect (q m) (fun y => (U i y)^2) *
      expect (s m) (fun y => (V i y)^2))) ≤ S₀ := by
    apply hcap (D := L^2*β^2*(β/2)^2) (by positivity)
    intro i
    have he : expect μ (fun m => expect (q m) (fun y => (U i y)^2) *
        expect (s m) (fun y => (V i y)^2)) =
        expect (adderCellSubcodeLaw W c J K)
          (fun z => (adderCubicSide₁ r c J K tag i z.2)^2*(adderCubicSide₂ r c J K tag i z.2)^2) := by
      rw [adderCellSubcodeLaw,finite_joint_expect]
      congr 1
      funext m
      simp_rw [hx,hz]
      exact (cubicReadout_side_secondMoment (hp m) U V i).symm.trans
        (expect_transfer_equiv e _ _ (heK m) (fun y => (U i y.2.1)^2*(V i y.2.2)^2)).symm
    rw [he]
    apply (hm.product_sq i).trans
    have h : adderRowSquare H₁ i * adderRowSquare H₂ i ≤ (β/2)^2 := by
      simpa only [pow_two] using mul_le_mul (hrow₁ i) (hrow₂ i)
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity : 0 ≤ β/2)
    calc
      _ = L^2*β^2*(adderRowSquare H₁ i*adderRowSquare H₂ i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hS₁ : (∑ i, expect μ (fun m => expect (q m) (fun y => (U i y)^2))) ≤ S₁ := by
    apply hcap (D := L*β*(β/2)) (by positivity)
    intro i
    have he : expect μ (fun m => expect (q m) (fun y => (U i y)^2)) =
        expect (adderCellSubcodeLaw W c J K) (fun z => (adderCubicSide₁ r c J K tag i z.2)^2) := by
      rw [adderCellSubcodeLaw,finite_joint_expect]
      congr 1
      funext m
      simp_rw [hx]
      exact (expect_split_second_fst (hp m) (hs m) (fun y => (U i y)^2)).symm.trans
        (expect_transfer_equiv e _ _ (heK m) (fun y => (U i y.2.1)^2)).symm
    rw [he]
    exact (hm.first_sq i).trans (mul_le_mul_of_nonneg_left (hrow₁ i) (by positivity))
  have hS₂ : (∑ i, expect μ (fun m => expect (s m) (fun y => (V i y)^2))) ≤ S₁ := by
    apply hcap (D := L*β*(β/2)) (by positivity)
    intro i
    have he : expect μ (fun m => expect (s m) (fun y => (V i y)^2)) =
        expect (adderCellSubcodeLaw W c J K) (fun z => (adderCubicSide₂ r c J K tag i z.2)^2) := by
      rw [adderCellSubcodeLaw,finite_joint_expect]
      congr 1
      funext m
      simp_rw [hz]
      exact (expect_split_second_snd (hp m) (hq m) (fun y => (V i y)^2)).symm.trans
        (expect_transfer_equiv e _ _ (heK m) (fun y => (V i y.2.2)^2)).symm
    rw [he]
    exact (hm.second_sq i).trans (mul_le_mul_of_nonneg_left (hrow₂ i) (by positivity))
  change expect μ (fun m => variance (adderCellWord W c J K m) g) ≤ _
  simp_rw [hvar]
  refine (cubicReadout_noise_average hμ p q s hp hq hs R U V (sq_nonneg _) (by positivity)
    (by positivity) (by positivity) hR hU hV hBound hS₀ hS₁ hS₂).trans_eq ?_
  dsimp [S₀,S₁]
  ring

private theorem separate_side_product_expect {X Z U : Type*} [Fintype X] [Fintype Z] [Fintype U]
    {p : X → ℝ} {q : Z → ℝ} {s : U → ℝ} (hp : IsPMF p) (f : Z → ℝ) (g : U → ℝ) :
    expect (prodDist p (prodDist q s)) (fun z => f z.2.1*g z.2.2) = expect q f*expect s g := by
  rw [expect_prod_fst]
  change expect p (fun _ => expect (prodDist q s) (fun y => f y.1*g y.2)) = _
  rw [expect_const hp,expect_prod_fst]
  simp_rw [expect_const_mul]
  have he (b : Z) : f b*expect s g = expect s g*f b := mul_comm _ _
  simp_rw [he,expect_const_mul,mul_comm]

private theorem adderCubicSide_mean_on_block {W : Channel Bool Bool Y}
    (r : BinaryAdderReadouts W) (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (tag : Fin n → Fin 3) (side : Fin 3) (rows : Fin n → Fin n → ℝ)
    (m : J × K) (i : ColorBlock tag 0) :
    expect (prodPMF (fun t : ColorBlock tag side =>
        W.transition (c.enc₁ m.1.val.val t.val,c.enc₂ m.2.val.val t.val)))
      (fun y => ∑ t : ColorBlock tag side, rows i.val t.val * adderCellSideReadout r c J K t.val (y t)) =
      adderCubicWordFactor c J K tag side rows i.val m := by
  let Q (t : ColorBlock tag side) := W.transition (c.enc₁ m.1.val.val t.val,c.enc₂ m.2.val.val t.val)
  have hQ (t : ColorBlock tag side) : IsPMF (Q t) := W.stochastic _
  change expect (prodPMF Q)
    (fun y => ∑ t : ColorBlock tag side, rows i.val t.val * adderCellSideReadout r c J K t.val (y t)) = _
  rw [expect_product_row_sum Q (fun t y => rows i.val t.val * adderCellSideReadout r c J K t.val y) hQ]
  let X := binaryCellVector J (fun w : A => c.enc₁ w.val)
  let Z := binaryCellVector K (fun w : B => c.enc₂ w.val)
  have he (t : ColorBlock tag side) :
      expect (Q t) (adderCellSideReadout r c J K t.val) = X m.1 t.val+Z m.2 t.val :=
    r.centeredSum_mean _ _ _ _
  simp_rw [expect_const_mul,he]
  rw [← masked_row_sum_on_anchor tag side rows i (fun t => X m.1 t+Z m.2 t)]
  unfold adderCubicWordFactor cubicWordRow
  simp only [mul_add,sum_add_distrib,X,Z]

private theorem adderCell_side_product_mean {W : Channel Bool Bool Y}
    (r : BinaryAdderReadouts W) (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (tag : Fin n → Fin 3) (m : J × K) (i : Fin n) :
    expect (adderCellWord W c J K m) (fun y =>
      adderCubicSide₁ r c J K tag i y*adderCubicSide₂ r c J K tag i y) =
      adderCubicWordFactor c J K tag 1 (adderCellRows₁ c J) i m *
        adderCubicWordFactor c J K tag 2 (adderCellRows₂ c K) i m := by
  by_cases hi : tag i = 0
  · let i₀ : ColorBlock tag 0 := ⟨i,hi⟩
    let Q (t : Fin n) := W.transition (c.enc₁ m.1.val.val t,c.enc₂ m.2.val.val t)
    let p := prodPMF (fun (t : ColorBlock tag 0) => Q t.val)
    let q := prodPMF (fun (t : ColorBlock tag 1) => Q t.val)
    let s := prodPMF (fun (t : ColorBlock tag 2) => Q t.val)
    let H₁ := adderCellRows₁ c J
    let H₂ := adderCellRows₂ c K
    let e := splitThreeWords (Y := Y) (threeColorEquiv tag)
    let U (y : ColorBlock tag 1 → Y) :=
      ∑ t : ColorBlock tag 1, H₁ i₀.val t.val*adderCellSideReadout r c J K t.val (y t)
    let V (y : ColorBlock tag 2 → Y) :=
      ∑ t : ColorBlock tag 2, H₂ i₀.val t.val*adderCellSideReadout r c J K t.val (y t)
    have he₁ (y : Fin n → Y) : adderCubicSide₁ r c J K tag i y = U (e y).2.1 :=
      masked_row_sum_on_anchor tag 1 H₁ i₀ (fun t => adderCellSideReadout r c J K t (y t))
    have he₂ (y : Fin n → Y) : adderCubicSide₂ r c J K tag i y = V (e y).2.2 :=
      masked_row_sum_on_anchor tag 2 H₂ i₀ (fun t => adderCellSideReadout r c J K t (y t))
    simp_rw [he₁,he₂]
    calc
      _ = expect (prodDist p (prodDist q s)) (fun y => U y.2.1*V y.2.2) :=
        expect_transfer_equiv e _ _ (prodPMF_splitThreeWords (threeColorEquiv tag) Q) _
      _ = expect q U*expect s V :=
        separate_side_product_expect (prodPMF_isPMF (fun _ => W.stochastic _)) U V
      _ = _ := congrArg₂ (·*·) (adderCubicSide_mean_on_block r c J K tag 1 H₁ m i₀)
        (adderCubicSide_mean_on_block r c J K tag 2 H₂ m i₀)
  · simp [adderCubicSide₁,adderCubicSide₂,adderCubicSide,adderCubicWordFactor,
      cubicWordRow,cubicRestrictedRows,hi,adderCellWord,expect_const (W.blockLaw_isPMF _ _)]

private theorem adderCell_word_conditional_mean {W : Channel Bool Bool Y}
    (r : BinaryAdderReadouts W) (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (tag : Fin n → Fin 3) (m : J × K)
    (hAnchor : ∀ i y, adderCellAnchorRaw r c J i y -
      expect (outputLaw W (rectInput₁ c A i) (rectInput₂ c B i)) (adderCellAnchorRaw r c J i) =
        r.anchor (adderCellProb₁ c J i) (adderCellOffset c (B := B) J i) y) :
    let X := binaryCellVector J (fun w : A => c.enc₁ w.val)
    let Z := binaryCellVector K (fun w : B => c.enc₂ w.val)
    expect (adderCellWord W c J K m) (adderCellCubic r c J K tag) =
      ∑ i, (X m.1 i*Z m.2 i+adderCellDeviation c J K i*X m.1 i+adderCellOffset c (B := B) J i)*
        adderCubicWordFactor c J K tag 1 (adderCellRows₁ c J) i m *
        adderCubicWordFactor c J K tag 2 (adderCellRows₂ c K) i m := by
  intro X Z
  let I₀ := ColorBlock tag 0
  let I₁ := ColorBlock tag 1
  let I₂ := ColorBlock tag 2
  let Q (t : Fin n) := W.transition (c.enc₁ m.1.val.val t,c.enc₂ m.2.val.val t)
  let p := prodPMF (fun (t : I₀) => Q t.val)
  let q := prodPMF (fun (t : I₁) => Q t.val)
  let s := prodPMF (fun (t : I₂) => Q t.val)
  let R (i : I₀) (y : I₀ → Y) := adderCellAnchorRaw r c J i.val (y i) -
    expect (outputLaw W (rectInput₁ c A i.val) (rectInput₂ c B i.val)) (adderCellAnchorRaw r c J i.val)
  let H₁ := adderCellRows₁ c J
  let H₂ := adderCellRows₂ c K
  let U (i : I₀) (y : I₁ → Y) := ∑ t : I₁, H₁ i.val t.val*adderCellSideReadout r c J K t.val (y t)
  let V (i : I₀) (y : I₂ → Y) := ∑ t : I₂, H₂ i.val t.val*adderCellSideReadout r c J K t.val (y t)
  let F (i : Fin n) := X m.1 i*Z m.2 i+adderCellDeviation c J K i*X m.1 i+adderCellOffset c (B := B) J i
  let G (i : Fin n) := F i*adderCubicWordFactor c J K tag 1 H₁ i m*adderCubicWordFactor c J K tag 2 H₂ i m
  have hR (i : I₀) : expect p (R i) = F i.val := by
    let f := r.anchor (adderCellProb₁ c J i.val) (adderCellOffset c (B := B) J i.val)
    have he (y : I₀ → Y) : R i y = f (y i) := hAnchor i.val (y i)
    rw [show R i = fun y => f (y i) from funext he]
    calc
      _ = ∑ y, p y * f (y i) := sum_congr rfl fun y _ => mul_comm _ _
      _ = ∑ y, Q i.val y*f y := sum_prodPMF_mul_eval (P := fun t : I₀ => Q t.val)
        (fun t => W.stochastic (c.enc₁ m.1.val.val t.val,c.enc₂ m.2.val.val t.val)) i f
      _ = expect (Q i.val) f := sum_congr rfl fun y _ => mul_comm _ _
      _ = _ := by
        have hh := r.anchor_mean (adderCellProb₁ c J i.val) (adderCellProb₂ c K i.val)
          (adderCellOffset c (B := B) J i.val) (c.enc₁ m.1.val.val i.val) (c.enc₂ m.2.val.val i.val)
        refine hh.trans ?_
        let a := adderCellProb₁ c J i.val
        let b := adderCellProb₂ c K i.val
        let x := binaryValue (c.enc₁ m.1.val.val i.val)
        let z := binaryValue (c.enc₂ m.2.val.val i.val)
        let θ := adderCellOffset c (B := B) J i.val
        change adderCenteredReadout₁ (x-a) (z-b) (b-a)+θ =
          (x-a)*(z-b)+(b-a)*(x-a)+θ
        unfold adderCenteredReadout₁
        ring
  have hU (i : I₀) : expect q (U i) = adderCubicWordFactor c J K tag 1 H₁ i.val m :=
    adderCubicSide_mean_on_block r c J K tag 1 H₁ m i
  have hV (i : I₀) : expect s (V i) = adderCubicWordFactor c J K tag 2 H₂ i.val m :=
    adderCubicSide_mean_on_block r c J K tag 2 H₂ m i
  change _ = ∑ i, G i
  calc
    _ = expect (prodDist p (prodDist q s)) (cubicReadout R U V) :=
      expect_transfer_equiv (splitThreeWords (threeColorEquiv tag)) _ _
        (prodPMF_splitThreeWords (threeColorEquiv tag) Q) (cubicReadout R U V)
    _ = ∑ i : I₀, G i.val := by
      rw [cubicReadout_mean]
      apply sum_congr rfl
      intro i _
      rw [hR,hU,hV]
    _ = _ := by
      rw [sum_colorBlock tag 0 G]
      apply sum_congr rfl
      intro i _
      by_cases hi : tag i=0
      · exact ite_eq_left hi
      · simp [G,hi,adderCubicWordFactor,cubicWordRow,cubicRestrictedRows]

private theorem adderCell_offset_secondMoment {W : Channel Bool Bool Y}
    (r : BinaryAdderReadouts W) (c : Code Bool Bool Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (hJ : J.Nonempty) (hK : K.Nonempty)
    (tag : Fin n → Fin 3) {β L T : ℝ} (hβ : 0 ≤ β) (hL : 0 ≤ L)
    (h₁ : BinaryCellMomentBounds J (fun m => c.enc₁ m.val) (2*β) T)
    (h₂ : BinaryCellMomentBounds K (fun m => c.enc₂ m.val) (2*β) T)
    (hm : AdderCubicSideBounds r c J K tag β L) :
    let X := binaryCellVector J (fun w : A => c.enc₁ w.val)
    let U := adderCubicWordFactor c J K tag 1 (adderCellRows₁ c J)
    let V := adderCubicWordFactor c J K tag 2 (adderCellRows₂ c K)
    expect (prodDist (uniformPMF J) (uniformPMF K)) (fun m =>
      (∑ i, (adderCellDeviation c J K i*X m.1 i+adderCellOffset c (B := B) J i) *
        (U i m*V i m))^2) ≤
      L^2*β^3*(n:ℝ)*adderCellOffsetEnergy c J K +
        L^2*β^4*(n:ℝ)*(∑ i, (adderCellOffset c (B := B) J i)^2)/2 := by
  intro X U V
  let : Nonempty J := hJ.coe_sort
  let : Nonempty K := hK.coe_sort
  let μ := prodDist (uniformPMF J) (uniformPMF K)
  have hμ : IsPMF μ := uniformPMF_isPMF.prodDist uniformPMF_isPMF
  have hK' : IsChannel (adderCellWord W c J K) := fun _ => W.blockLaw_isPMF _ _
  let H₁ := adderCellRows₁ c J
  let H₂ := adderCellRows₂ c K
  let w (i : Fin n) := Real.sqrt (adderRowSquare H₁ i)
  let v (i : Fin n) := Real.sqrt (adderRowSquare H₂ i)
  have hw (i : Fin n) : (w i)^2 = adderRowSquare H₁ i :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hv (i : Fin n) : (v i)^2 = adderRowSquare H₂ i :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hh (i : Fin n) : expect μ (fun m => (U i m*V i m)^2) ≤ ((L*β)*w i*v i)^2 := by
    have h := conditional_product_secondMoment_le hμ hK'
      (adderCubicSide₁ r c J K tag i) (adderCubicSide₂ r c J K tag i)
      (by simpa only [adderCellSubcodeLaw,μ,mul_pow] using hm.product_sq i)
    have he (m : J × K) := adderCell_side_product_mean r c J K tag m i
    simp_rw [he] at h
    simpa only [U,V,mul_pow,hw,hv] using h
  have hRow₁ (i : Fin n) : (w i)^2 ≤ β/2 := by
    rw [hw]
    exact (offDiag_row_sq_le J _ h₁ i).trans_eq (by ring)
  have hRow₂ (i : Fin n) : (v i)^2 ≤ β/2 := by
    rw [hv]
    exact (offDiag_row_sq_le K _ h₂ i).trans_eq (by ring)
  have hSum₂ : (∑ i, (v i)^2) ≤ (n:ℝ)*(β/2) := by
    exact (sum_le_sum fun i _ => hRow₂ i).trans_eq (by simp [nsmul_eq_mul])
  have hProd : (∑ i, (w i*v i)^2) ≤ (n:ℝ)*(β/2)^2 := by
    have h (i : Fin n) : (w i*v i)^2 ≤ (β/2)^2 := by
      rw [mul_pow]
      exact (mul_le_mul (hRow₁ i) (hRow₂ i) (sq_nonneg _) (by positivity)).trans_eq (by ring)
    exact (sum_le_sum fun i _ => h i).trans_eq (by simp [nsmul_eq_mul])
  have hOffset : (∑ i, (adderCellDeviation c J K i*w i)^2) = adderCellOffsetEnergy c J K := by
    unfold adderCellOffsetEnergy
    simp only [mul_pow,hw,H₁]
  let θ := adderCellOffset c (B := B) J
  have h := cubic_offset_secondMoment_le hμ (fun i m => X m.1 i)
    (fun i m => U i m*V i m) (adderCellDeviation c J K) θ w v (mul_nonneg hL hβ)
    (fun i m => h₁.abs_le_one i m.1) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _) hh
  refine h.trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hSum₂ (sum_nonneg fun _ _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_left hProd (sum_nonneg fun _ _ => sq_nonneg _))) (by positivity))
  rw [hOffset]
  dsimp [θ]
  ring_nf
  exact le_rfl

/-- Appendix D's fixed-cell variance estimate for the statistic used in
the adder proof. Its three side-row moments are explicit finite premises. -/
theorem adderCellCubic_variance_le {W : Channel Bool Bool Y}
    (r : BinaryAdderReadouts W) (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (tag : Fin n → Fin 3) {β L : ℝ} (hβ : 1 ≤ β) (hL : 0 ≤ L)
    (hAnchorBound : ∀ i y, |adderCellAnchorRaw r c l.1.val i y| ≤ L)
    (hSideBound : ∀ y, |r.sumReadout y| ≤ L)
    (hAnchor : ∀ i y, adderCellAnchorRaw r c l.1.val i y -
      expect (outputLaw W (rectInput₁ c A i) (rectInput₂ c B i)) (adderCellAnchorRaw r c l.1.val i) =
        r.anchor (adderCellProb₁ c l.1.val i) (adderCellOffset c (B := B) l.1.val i) y)
    (h₁ : BinaryCellMomentBounds l.1.val (fun m => c.enc₁ m.val) (2*β) ((n:ℝ)^(3/4:ℝ)))
    (h₂ : BinaryCellMomentBounds l.2.val (fun m => c.enc₂ m.val) (2*β) ((n:ℝ)^(3/4:ℝ)))
    (hm : AdderCubicSideBounds r c l.1.val l.2.val tag β L) :
    variance (pairCellLaw W c A B P S l) (fun z => adderCellCubic r c l.1.val l.2.val tag z.2) ≤
      (L^4/4+64*L^5+325+8*L^2)*((n:ℝ)*β^5 + (n:ℝ)*(n:ℝ)^(3/4:ℝ)*β^3 +
        (n:ℝ)*β^3*adderCellOffsetEnergy c l.1.val l.2.val +
        (n:ℝ)*β^4*(∑ i, (adderCellOffset c (B := B) l.1.val i)^2)) := by
  let J := l.1.val
  let K := l.2.val
  let g := adderCellCubic r c J K tag
  let Q := (n:ℝ)^(3/4:ℝ)
  let X := binaryCellVector J (fun w : A => c.enc₁ w.val)
  let Y' := binaryCellVector K (fun w : B => c.enc₂ w.val)
  let H₁ := adderCellRows₁ c J
  let H₂ := adderCellRows₂ c K
  let K₁ := cubicRestrictedRows tag 1 H₁
  let K₂ := cubicRestrictedRows tag 2 H₂
  let d := adderCellDeviation c J K
  let θ := adderCellOffset c (B := B) J
  let U := adderCubicWordFactor c J K tag 1 H₁
  let V := adderCubicWordFactor c J K tag 2 H₂
  let Er := adderCellOffsetEnergy c J K
  let Et := ∑ i, (θ i)^2
  let Br := L^2*β^3*(n:ℝ)*Er+L^2*β^4*(n:ℝ)*Et/2
  let Nc := L^4/4+64*L^5
  have hJ := P.nonempty_of_mem_parts l.1.property
  have hK := S.nonempty_of_mem_parts l.2.property
  let : Nonempty J := hJ.coe_sort
  let : Nonempty K := hK.coe_sort
  let μ := prodDist (uniformPMF J) (uniformPMF K)
  have hμ : IsPMF μ := uniformPMF_isPMF.prodDist uniformPMF_isPMF
  have hK' : IsChannel (adderCellWord W c J K) := fun _ => W.blockLaw_isPMF _ _
  have hβ₀ : 0 ≤ β := zero_le_one.trans hβ
  have hn := adderCellCubicNoise_le r c hA hB J K hJ hK tag hβ₀ hL hAnchorBound hSideBound h₁ h₂ hm
  have hr := adderCell_offset_secondMoment r c J K hJ hK tag hβ₀ hL h₁ h₂ hm
  have hc := cubic_codeword_variance_from_rows (p := uniformPMF J) (q := uniformPMF K)
    uniformPMF_isPMF uniformPMF_isPMF X Y' K₁ K₂ d θ (B₀ := Br)
    (mul_nonneg (by norm_num) hβ₀) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    h₁.abs_le_one h₂.abs_le_one h₁.linear_second h₂.linear_second h₁.linear_fourth h₂.linear_fourth
    h₁.quadratic_variance h₂.quadratic_variance
    (cubicRestrictedRows_disjoint tag (show (1:Fin 3) ≠ 0 by decide) H₁)
    (cubicRestrictedRows_disjoint tag (show (2:Fin 3) ≠ 0 by decide) H₂)
    (fun i => (cubicRestrictedRows_sq tag 1 H₁ i).trans (offDiag_row_sq_le J _ h₁ i))
    (fun i => (cubicRestrictedRows_sq tag 2 H₂ i).trans (offDiag_row_sq_le K _ h₂ i))
  have hr' : expect μ (fun m => (∑ i, (d i*X m.1 i+θ i)*U i m*V i m)^2) ≤ Br := by
    have he (m : J × K) : (∑ i, (d i*X m.1 i+θ i)*U i m*V i m) =
        ∑ i, (d i*X m.1 i+θ i)*(U i m*V i m) :=
      sum_congr rfl fun i _ => mul_assoc _ _ _
    simp_rw [he]
    exact hr
  have hcode := hc hr'
  have hmean (m : J × K) :
      expect (adderCellWord W c J K m) g =
        ∑ i, (X m.1 i*Y' m.2 i+d i*X m.1 i+θ i)*U i m*V i m :=
    adderCell_word_conditional_mean r c J K tag m hAnchor
  rw [pairCell_variance_subcode_output W c hA hB P S l g,adderCellSubcodeLaw,variance_joint_eq hμ hK']
  simp_rw [hmean]
  have hh := add_le_add hn hcode
  refine hh.trans ?_
  change Nc*β^4*(n:ℝ)+5*(2*(2*β)^5*(Fintype.card (Fin n):ℝ) +
    Q*(2*β)^3*(Fintype.card (Fin n):ℝ)/8 + Br) ≤ _
  simp only [Fintype.card_fin]
  have hpow : β^4 ≤ β^5 := by
    rw [show β^5 = β^4*β from pow_succ β 4]
    exact le_mul_of_one_le_right (pow_nonneg hβ₀ _) hβ
  have hN0 : 0 ≤ Nc := by unfold Nc; positivity
  have hEr : 0 ≤ Er := sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have hEt : 0 ≤ Et := sum_nonneg fun _ _ => sq_nonneg _
  let a := (n:ℝ)*β^5
  let b := (n:ℝ)*Q*β^3
  let u := (n:ℝ)*β^3*Er
  let v := (n:ℝ)*β^4*Et
  let C := Nc+325+8*L^2
  have ha' : 0 ≤ a := by unfold a; positivity
  have hb' : 0 ≤ b := by unfold b Q; positivity
  have hu' : 0 ≤ u := by unfold u; positivity
  have hv' : 0 ≤ v := by unfold v; positivity
  have ha : a ≤ a+b+u+v := by linarith only [hb',hu',hv']
  have hb : b ≤ a+b+u+v := by linarith only [ha',hu',hv']
  have hu : u ≤ a+b+u+v := by linarith only [ha',hb',hv']
  have hv : v ≤ a+b+u+v := by linarith only [ha',hb',hu']
  calc
    _ ≤ Nc*β^5*(n:ℝ)+5*(2*(2*β)^5*(n:ℝ) + Q*(2*β)^3*(n:ℝ)/8 + Br) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hN0)
        (Nat.cast_nonneg _)) le_rfl
    _ = (Nc+320)*a+5*b+5*L^2*u+(5*L^2/2)*v := by dsimp [a,b,u,v,Br]; ring
    _ ≤ (Nc+320)*(a+b+u+v)+5*(a+b+u+v)+
        5*L^2*(a+b+u+v)+(5*L^2/2)*(a+b+u+v) := by
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
        (mul_le_mul_of_nonneg_left hb (by norm_num)))
        (mul_le_mul_of_nonneg_left hu (by positivity))) (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = (Nc+325+(15/2)*L^2)*(a+b+u+v) := by ring
    _ ≤ C*(a+b+u+v) := mul_le_mul_of_nonneg_right (by unfold C; nlinarith only [sq_nonneg L])
      (by linarith only [ha',hb',hu',hv'])

end
end DMMAC
