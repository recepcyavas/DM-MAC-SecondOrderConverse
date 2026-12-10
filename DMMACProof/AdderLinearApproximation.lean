import DMMACProof.BinaryDensityDecomposition
import DMMACProof.BinaryCellMoments
import DMMACProof.AdderNoiseApproximation
import DMMACProof.AdderApproximationRates
import DMMACProof.PartCReferenceShift

/-! The one-user linear terms in the smoothed cell density decomposition. -/
namespace DMMAC
open InfoTheory Filter Topology Asymptotics
open Finset hiding expect
open Classical
noncomputable section

private theorem abs_mean_le {T : Type*} [Fintype T] {p : T → ℝ} (hp : IsPMF p)
    (f : T → ℝ) {D : ℝ} (hf : ∀ t, |f t| ≤ D) : |expect p f| ≤ D := by
  rw [abs_le]
  constructor
  · rw [← expect_const hp (-D)]
    exact expect_mono hp.nonneg (fun t => (abs_le.1 (hf t)).1)
  · rw [← expect_const hp D]
    exact expect_mono hp.nonneg (fun t => (abs_le.1 (hf t)).2)

private theorem binaryU_oneMinus {p : Bool → ℝ} (hp : IsPMF p) :
    p false = 1-p true := by
  have h := hp.sum_eq_one
  rw [Fintype.sum_bool] at h
  linarith

private theorem binaryTableFirst_expect (H : Bool → Bool → ℝ) {q : Bool → ℝ}
    (hq : IsPMF q) :
    binaryTableFirst H (q true) = expect q (fun b => H true b-H false b) := by
  simp only [binaryTableFirst,binaryTableCross,expect,Fintype.sum_bool,binaryU_oneMinus hq]
  ring

private theorem binaryTableSecond_expect (H : Bool → Bool → ℝ) {p : Bool → ℝ}
    (hp : IsPMF p) :
    binaryTableSecond H (p true) = expect p (fun a => H a true-H a false) := by
  simp only [binaryTableSecond,binaryTableCross,expect,Fintype.sum_bool,binaryU_oneMinus hp]
  ring

private theorem abs_binaryCross_le (H : Bool → Bool → ℝ) {D : ℝ}
    (h : ∀ a b, |H a b| ≤ D) : |binaryTableCross H| ≤ 4*D := by
  rw [abs_le]
  have h₁ := abs_le.1 (h true true)
  have h₂ := abs_le.1 (h true false)
  have h₃ := abs_le.1 (h false true)
  have h₄ := abs_le.1 (h false false)
  unfold binaryTableCross
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]

private theorem binaryFirst_coeff_diff_sq_le (H G : Bool → Bool → ℝ)
    {q : Bool → ℝ} (hq : IsPMF q) (b : ℝ)
    {F D : ℝ} (hF : 0 ≤ F) (hD : 0 ≤ D)
    (hHG : ∀ a z, |H a z-G a z| ≤ Real.sqrt F) (hG : ∀ a z, |G a z| ≤ D) :
    (binaryTableFirst H (q true)-binaryTableFirst G b)^2 ≤ 8*F+32*D^2*(q true-b)^2 := by
  let u := binaryTableFirst H (q true)-binaryTableFirst G (q true)
  let v := binaryTableFirst G (q true)-binaryTableFirst G b
  have hu : |u| ≤ 2*Real.sqrt F := by
    unfold u
    rw [binaryTableFirst_expect H hq,binaryTableFirst_expect G hq,← expect_sub]
    apply abs_mean_le hq
    intro z
    have h₁ := abs_le.mp (hHG true z)
    have h₂ := abs_le.mp (hHG false z)
    exact abs_le.2 ⟨by linarith only [h₁.1,h₂.2],by linarith only [h₁.2,h₂.1]⟩
  have hv : |v| ≤ 4*D*|q true-b| := by
    have he : v = binaryTableCross G*(q true-b) := by
      unfold v binaryTableFirst
      ring
    rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_binaryCross_le G hG) (abs_nonneg _)
  have hu' := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hv' := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs,mul_pow,Real.sq_sqrt hF] at hu'
  rw [sq_abs,mul_pow,mul_pow,sq_abs] at hv'
  have he : binaryTableFirst H (q true)-binaryTableFirst G b = u+v := by unfold u v; ring
  rw [he]
  nlinarith only [hu',hv',sq_nonneg (u-v)]

private theorem binarySecond_coeff_diff_sq_le (H G : Bool → Bool → ℝ)
    {p : Bool → ℝ} (hp : IsPMF p) (a : ℝ)
    {F D : ℝ} (hF : 0 ≤ F) (hD : 0 ≤ D)
    (hHG : ∀ x z, |H x z-G x z| ≤ Real.sqrt F) (hG : ∀ x z, |G x z| ≤ D) :
    (binaryTableSecond H (p true)-binaryTableSecond G a)^2 ≤ 8*F+32*D^2*(p true-a)^2 := by
  have he (K : Bool → Bool → ℝ) (b : ℝ) :
      binaryTableFirst (fun x y => K y x) b = binaryTableSecond K b := by
    unfold binaryTableFirst binaryTableSecond binaryTableCross
    ring
  simpa only [he] using binaryFirst_coeff_diff_sq_le
    (fun x y => H y x) (fun x y => G y x) hp a hF hD (fun x y => hHG y x) (fun x y => hG y x)

private theorem centered_binary_score {M : Type*} [Fintype M] {n : ℕ}
    (J : Finset M) (hJ : J.Nonempty) (x : M → Fin n → Bool)
    (f : Fin n → Bool → ℝ) (m : M) :
    (∑ t, (f t true-f t false)*binaryCenteredCellWord J x m t) =
      (∑ t, f t (x m t))-cellAvg J (fun w => ∑ t, f t (x w t)) := by
  rw [← expect_cellUniform,expect_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  let q := cellSymbolPMF J x t
  have hq : IsPMF q := cellSymbolPMF_isPMF hJ x t
  have he :
      expect (cellUniform J) (fun w => f t (x w t)) = expect q (f t) := by
    have hh := sum_dist_mul (cellUniform J) (fun w => x w t) (f t)
    rw [dist_cellUniform_symbol J x t] at hh
    simpa only [expect,mul_comm] using hh.symm
  rw [he]
  change (f t true-f t false)*(binaryValue (x m t) - q true) = _
  cases h : x m t <;> simp [h,binaryValue,expect,Fintype.sum_bool,binaryU_oneMinus hq] <;> ring

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def adderLinearCellTable (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (t : Fin n) (i : Fin 2) (a b : Bool) : ℝ :=
  expect (W.transition (a,b)) (fun y =>
    smoothInfoDensity W n (cellInput₁ c J t) p (cellInput₂ c K t) q ((a,b),y) i)

def adderLinearRectTable (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (t : Fin n) (i : Fin 2) (a b : Bool) : ℝ :=
  expect (W.transition (a,b)) (fun y => smoothedRectLetterDensity W c A B p q t ((a,b),y) i)

def adderCellLinear₁Raw (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (z : RectangleObservation A B Y n) (i : Fin 2) : ℝ :=
  ∑ t, binaryTableFirst (adderLinearCellTable W p q c J K t i) (cellInput₂ c K t true) *
    binaryCenteredCellWord J (fun m => c.enc₁ m.val) z.1.1 t

def adderCellLinear₂Raw (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (z : RectangleObservation A B Y n) (i : Fin 2) : ℝ :=
  ∑ t, binaryTableSecond (adderLinearCellTable W p q c J K t i) (cellInput₁ c J t true) *
    binaryCenteredCellWord K (fun m => c.enc₂ m.val) z.1.2 t

private theorem retained_first_linear_score (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (hJ : J.Nonempty) (hB : B.Nonempty)
    (i : Fin 2) (m : A) :
    (∑ t, binaryTableFirst (adderLinearRectTable W p q c A B t i) (rectInput₂ c B t true) *
      binaryCenteredCellWord J (fun w => c.enc₁ w.val) m t) =
      smoothedCodeScore₁ W c A B p q m i-cellAvg J (fun w => smoothedCodeScore₁ W c A B p q w i) := by
  let f (t : Fin n) (a : Bool) := expect (rectInput₂ c B t) (adderLinearRectTable W p q c A B t i a)
  have he (t : Fin n) : binaryTableFirst (adderLinearRectTable W p q c A B t i) (rectInput₂ c B t true) =
      f t true-f t false := by
    rw [binaryTableFirst_expect _ (rectInput₂_isPMF c B hB t),expect_sub]
  simp_rw [he]
  exact centered_binary_score J hJ _ f m

private theorem retained_second_linear_score (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (K : Finset B) (hK : K.Nonempty) (hA : A.Nonempty)
    (i : Fin 2) (m : B) :
    (∑ t, binaryTableSecond (adderLinearRectTable W p q c A B t i) (rectInput₁ c A t true) *
      binaryCenteredCellWord K (fun w => c.enc₂ w.val) m t) =
      smoothedCodeScore₂ W c A B p q m i-cellAvg K (fun w => smoothedCodeScore₂ W c A B p q w i) := by
  let f (t : Fin n) (b : Bool) := expect (rectInput₁ c A t) (fun a => adderLinearRectTable W p q c A B t i a b)
  have he (t : Fin n) : binaryTableSecond (adderLinearRectTable W p q c A B t i) (rectInput₁ c A t true) =
      f t true-f t false := by
    rw [binaryTableSecond_expect _ (rectInput₁_isPMF c A hA t),expect_sub]
  simp_rw [he]
  exact centered_binary_score K hK _ f m

private theorem binary_changed_linear_sq_le {M : Type*} [Fintype M]
    (J : Finset M) (hJ : J.Nonempty) (x : M → Fin n → Bool)
    (d d₀ : Fin n → ℝ) (L : M → ℝ) {b T : ℝ}
    (hm : BinaryCellMomentBounds J x b T)
    (href : ∀ m, (∑ t, d₀ t*binaryCenteredCellWord J x m t) = L m-cellAvg J L)
    (hscore : ∀ m ∈ J, |L m-cellAvg J L| ≤ 1) :
    expect (cellUniform J) (fun m => (∑ t, d t*binaryCenteredCellWord J x m t)^2) ≤
      2+2*b*(∑ t, (d t-d₀ t)^2) := by
  let f (m : M) := ∑ t, d₀ t*binaryCenteredCellWord J x m t
  let g (m : M) := ∑ t, (d t-d₀ t)*binaryCenteredCellWord J x m t
  let : Nonempty J := hJ.coe_sort
  have hJ' := cellUniform_isPMF J hJ
  have hf : expect (cellUniform J) (fun m => (f m)^2) ≤ 1 := by
    rw [expect_cellUniform,← expect_uniform_cell_subtype J]
    have hu : IsPMF (uniformPMF J) := uniformPMF_isPMF
    rw [← expect_const hu (1:ℝ)]
    apply expect_mono hu.nonneg
    intro m
    rw [show f m.val = L m.val-cellAvg J L from href m.val]
    simpa only [sq_abs,one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (hscore m.val m.property) 2
  have hg : expect (cellUniform J) (fun m => (g m)^2) ≤ b*∑ t, (d t-d₀ t)^2 := by
    rw [expect_cellUniform,← expect_uniform_cell_subtype J]
    exact hm.linear_second (fun t => d t-d₀ t)
  have he (m : M) : (∑ t, d t*binaryCenteredCellWord J x m t) = f m+g m := by
    unfold f g
    rw [← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  simp_rw [he]
  calc
    _ ≤ expect (cellUniform J) (fun m => 2*(f m)^2+2*(g m)^2) := by
      apply expect_mono hJ'.nonneg
      intro m
      nlinarith only [sq_nonneg (f m-g m)]
    _ = 2*expect (cellUniform J) (fun m => (f m)^2) +
        2*expect (cellUniform J) (fun m => (g m)^2) := by
      rw [expect_add,expect_const_mul,expect_const_mul]
    _ ≤ _ := by linarith only [hf,hg]

private theorem pairCell_linear_sq_add (W : Channel Bool Bool Y) (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (f : A → ℝ) (g : B → ℝ) :
    expect (pairCellLaw W c A B P S l) (fun z => (f z.1.1+g z.1.2)^2) ≤
      2*expect (cellUniform l.1.val) (fun a => (f a)^2) +
      2*expect (cellUniform l.2.val) (fun b => (g b)^2) := by
  have hp := cellUniform_isPMF l.1.val (P.nonempty_of_mem_parts l.1.property)
  have hq := cellUniform_isPMF l.2.val (S.nonempty_of_mem_parts l.2.property)
  rw [pairCellLaw_eq_joint W c A B hA hB,finite_joint_expect]
  have he (m : A × B) : expect (W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val))
      (fun _ => (f m.1+g m.2)^2) = (f m.1+g m.2)^2 :=
    expect_const (W.blockLaw_isPMF _ _) _
  simp_rw [he]
  calc
    _ ≤ expect (prodDist (cellUniform l.1.val) (cellUniform l.2.val)) (fun m => 2*(f m.1)^2+2*(g m.2)^2) :=
      expect_mono (hp.prodDist hq).nonneg (fun m => by nlinarith only [sq_nonneg (f m.1-g m.2)])
    _ = _ := by
      rw [expect_add,expect_const_mul,expect_const_mul,expect_prod_fst,
        expect_prod_snd (cellUniform l.1.val) (cellUniform l.2.val) (fun z => (g z.2)^2)]
      simp_rw [expect_const hp,expect_const hq]

/-- The retained one-user scores control the linear terms up to the
cell-reference perturbation and the shift of the opposite user's input law. -/
theorem adderCellLinear_sq_le (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (i : Fin 2) {KH KΦ D : ℝ} (hD : 0 ≤ D)
    (h₁ : CodebookPartitionBounds n (fun m : A => c.enc₁ m.val) (rectInput₁ c A)
      (smoothedCodeScore₁ W c A B p q) KH KΦ P)
    (h₂ : CodebookPartitionBounds n (fun m : B => c.enc₂ m.val) (rectInput₂ c B)
      (smoothedCodeScore₂ W c A B p q) KH KΦ S)
    (F : Fin n → ℝ) (hF₀ : ∀ t, 0 ≤ F t)
    (hF : ∀ t z,
      (smoothInfoDensity W n (cellInput₁ c l.1.val t) p (cellInput₂ c l.2.val t) q z i -
        smoothedRectLetterDensity W c A B p q t z i)^2 ≤ F t)
    (hlog : ∀ t z, |smoothedRectLetterDensity W c A B p q t z i| ≤ D) :
    let E := ‖cellMean l.1.val (centeredIndicatorStack (fun m : A => c.enc₁ m.val) (rectInput₁ c A))‖^2 +
      ‖cellMean l.2.val (centeredIndicatorStack (fun m : B => c.enc₂ m.val) (rectInput₂ c B))‖^2
    expect (pairCellLaw W c A B P S l) (fun z => (adderCellLinear₁Raw W p q c l.1.val l.2.val z i +
      adderCellLinear₂Raw W p q c l.1.val l.2.val z i)^2) ≤
      8+rectBeta n*(128*(∑ t, F t)+2048*D^2*E) := by
  intro E
  let J := l.1.val
  let K := l.2.val
  let H (t : Fin n) := adderLinearCellTable W p q c J K t i
  let G (t : Fin n) := adderLinearRectTable W p q c A B t i
  let d₁ (t : Fin n) := binaryTableFirst (H t) (cellInput₂ c K t true)
  let d₂ (t : Fin n) := binaryTableSecond (H t) (cellInput₁ c J t true)
  let e₁ (t : Fin n) := binaryTableFirst (G t) (rectInput₂ c B t true)
  let e₂ (t : Fin n) := binaryTableSecond (G t) (rectInput₁ c A t true)
  let f (m : A) := ∑ t, d₁ t*binaryCenteredCellWord J (fun w => c.enc₁ w.val) m t
  let g (m : B) := ∑ t, d₂ t*binaryCenteredCellWord K (fun w => c.enc₂ w.val) m t
  let β := rectBeta n
  have hβ : 0 ≤ β := pow_nonneg (Real.log_natCast_nonneg n) _
  have hJ := P.nonempty_of_mem_parts l.1.property
  have hK := S.nonempty_of_mem_parts l.2.property
  have hf := binary_changed_linear_sq_le J hJ (fun w => c.enc₁ w.val) d₁ e₁
    (fun m => smoothedCodeScore₁ W c A B p q m i)
    (binaryCellMomentBounds_of_partition P h₁ l.1.property)
    (retained_first_linear_score W p q c J hJ hB i) (by
      intro m hm
      have he := (P.part_eq_iff_mem l.1.property).2 hm
      simpa only [he] using h₁.score_bound m i)
  have hg := binary_changed_linear_sq_le K hK (fun w => c.enc₂ w.val) d₂ e₂
    (fun m => smoothedCodeScore₂ W c A B p q m i)
    (binaryCellMomentBounds_of_partition S h₂ l.2.property)
    (retained_second_linear_score W p q c K hK hA i) (by
      intro m hm
      have he := (S.part_eq_iff_mem l.2.property).2 hm
      simpa only [he] using h₂.score_bound m i)
  have hd (t : Fin n) (a b : Bool) : |H t a b-G t a b| ≤ Real.sqrt (F t) := by
    change |expect (W.transition (a,b)) _-expect (W.transition (a,b)) _| ≤ Real.sqrt (F t)
    rw [← expect_sub]
    apply abs_mean_le (W.stochastic (a,b))
    intro y
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).1
    rw [sq_abs,Real.sq_sqrt (hF₀ t)]
    exact hF t ((a,b),y)
  have hG (t : Fin n) (a b : Bool) : |G t a b| ≤ D :=
    abs_mean_le (W.stochastic (a,b)) _ (fun y => hlog t ((a,b),y))
  let z (t : Fin n) := cellShiftSize c J K t
  have hz₁ (t : Fin n) : (cellInput₂ c K t true-rectInput₂ c B t true)^2 ≤ (z t)^2 := by
    have he : |cellInput₂ c K t true-rectInput₂ c B t true| ≤ z t := by
      unfold z cellShiftSize marginalL1Shift
      exact (single_le_sum (f := fun b => |cellInput₂ c K t b-rectInput₂ c B t b|)
        (fun _ _ => abs_nonneg _) (mem_univ true)).trans
          (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have hz₂ (t : Fin n) : (cellInput₁ c J t true-rectInput₁ c A t true)^2 ≤ (z t)^2 := by
    have he : |cellInput₁ c J t true-rectInput₁ c A t true| ≤ z t := by
      unfold z cellShiftSize marginalL1Shift
      exact (single_le_sum (f := fun a => |cellInput₁ c J t a-rectInput₁ c A t a|)
        (fun _ _ => abs_nonneg _) (mem_univ true)).trans
          (le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have hscale : 0 ≤ 32*D^2 := by positivity
  have hs₁ (t : Fin n) : (d₁ t-e₁ t)^2 ≤ 8*F t+32*D^2*(z t)^2 :=
    (binaryFirst_coeff_diff_sq_le (H t) (G t) (cellInput₂_isPMF c hK t) _ (hF₀ t) hD (hd t) (hG t)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hz₁ t) hscale))
  have hs₂ (t : Fin n) : (d₂ t-e₂ t)^2 ≤ 8*F t+32*D^2*(z t)^2 :=
    (binarySecond_coeff_diff_sq_le (H t) (G t) (cellInput₁_isPMF c hJ t) _ (hF₀ t) hD (hd t) (hG t)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hz₂ t) hscale))
  have hz : (∑ t, (z t)^2) ≤ 4*E := by
    have h := cellShiftSize_energy c hJ hK
    simpa [z,E,show (2:ℝ)+2=4 by norm_num] using h
  have haux (u : Fin n → ℝ) (hu : ∀ t, u t ≤ 8*F t+32*D^2*(z t)^2) :
      (∑ t, u t) ≤ 8*(∑ t,F t)+128*D^2*E := by
    calc
      _ ≤ (∑ t, (8*F t+32*D^2*(z t)^2)) := sum_le_sum fun t _ => hu t
      _ = 8*(∑ t,F t)+32*D^2*(∑ t, (z t)^2) := by rw [sum_add_distrib,← mul_sum,← mul_sum]
      _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_left hz hscale).trans_eq (by ring))
  change expect (pairCellLaw W c A B P S l) (fun z => (f z.1.1+g z.1.2)^2) ≤ _
  refine (pairCell_linear_sq_add W c hA hB P S l f g).trans ?_
  change expect (cellUniform J) (fun m => (f m)^2) ≤
    2+2*(2*β)*(∑ t, (d₁ t-e₁ t)^2) at hf
  change expect (cellUniform K) (fun m => (g m)^2) ≤
    2+2*(2*β)*(∑ t, (d₂ t-e₂ t)^2) at hg
  have ha₁ := mul_le_mul_of_nonneg_left (haux _ hs₁) (show 0 ≤ 2*(2*β) by positivity)
  have ha₂ := mul_le_mul_of_nonneg_left (haux _ hs₂) (show 0 ≤ 2*(2*β) by positivity)
  change _ ≤ 8+β*(128*(∑ t,F t)+2048*D^2*E)
  linarith only [hf,hg,ha₁,ha₂]

private theorem retained_linear_sq_le (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (i : Fin 2) {KH KΦ D : ℝ} (hD : 0 ≤ D)
    (h₁ : CodebookPartitionBounds n (fun m : A => c.enc₁ m.val) (rectInput₁ c A)
      (smoothedCodeScore₁ W c A B p q) KH KΦ P)
    (h₂ : CodebookPartitionBounds n (fun m : B => c.enc₂ m.val) (rectInput₂ c B)
      (smoothedCodeScore₂ W c A B p q) KH KΦ S)
    (F : (P.parts × S.parts) → Fin n → ℝ) (hF₀ : ∀ l t, 0 ≤ F l t)
    (hF : ∀ l t z,
      (smoothInfoDensity W n (cellInput₁ c l.1.val t) p (cellInput₂ c l.2.val t) q z i -
        smoothedRectLetterDensity W c A B p q t z i)^2 ≤ F l t)
    (hlog : ∀ t z, |smoothedRectLetterDensity W c A B p q t z i| ≤ D) :
    let μ := retainedJoint W c A B
    let tags := retainedPairTags P S (Y := Y) (n := n)
    expect μ (fun z => (adderCellLinear₁Raw W p q c (tags z).1.val (tags z).2.val z i +
      adderCellLinear₂Raw W p q c (tags z).1.val (tags z).2.val z i)^2) ≤
      8+rectBeta n*(128*expect (InfoTheory.dist μ tags) (fun l => ∑ t,F l t) +
        2048*D^2*(2*KΦ*rectDelta n)) := by
  intro μ tags
  let E (l : P.parts × S.parts) :=
    ‖cellMean l.1.val (centeredIndicatorStack (fun m : A => c.enc₁ m.val) (rectInput₁ c A))‖^2 +
      ‖cellMean l.2.val (centeredIndicatorStack (fun m : B => c.enc₂ m.val) (rectInput₂ c B))‖^2
  let h (l : P.parts × S.parts) (z : RectangleObservation A B Y n) :=
    (adderCellLinear₁Raw W p q c l.1.val l.2.val z i+adderCellLinear₂Raw W p q c l.1.val l.2.val z i)^2
  let ν := InfoTheory.dist μ tags
  have hμ := retainedJoint_isPMF W c hA hB
  have hν : IsPMF ν := hμ.dist tags
  have he (l : P.parts × S.parts) :
      expect (pairCellLaw W c A B P S l) (h l) ≤
        8+rectBeta n*(128*(∑ t,F l t)+2048*D^2*E l) :=
    adderCellLinear_sq_le W p q c hA hB P S l i hD h₁ h₂ (F l) (hF₀ l) (hF l) hlog
  have hc : expect μ (fun z => h (tags z) z) =
      expect ν (fun l => expect (pairCellLaw W c A B P S l) (h l)) := by
    have ht := expect_label_rows hμ tags id h
    simpa only [expect,mul_comm,pairCellLaw,id_eq] using ht
  change expect μ (fun z => h (tags z) z) ≤ _
  rw [hc]
  have hE : expect ν E ≤ 2*KΦ*rectDelta n :=
    retained_cell_mean_energy_le W c hA hB P S h₁ h₂
  have hβ : 0 ≤ rectBeta n := pow_nonneg (Real.log_natCast_nonneg n) _
  have hh := expect_mono hν.nonneg he
  rw [expect_add,expect_const hν,expect_const_mul,expect_add,expect_const_mul,expect_const_mul] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by positivity))) hβ))

variable {W : Channel Bool Bool Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- On the retained law, the sum of the two linear terms divided by the
square root of blocklength converges to zero in second moment. -/
theorem adder_linear_approximation_coordinate
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hf₁ : ∀ x, 0 < p x) (hf₂ : ∀ x, 0 < q x)
    {KH KΦ : ℝ} (hKΦ : 0 ≤ KΦ) (hb : AdderPartitionsGood p q c r P S KH KΦ)
    (hbad : ∀ ρ > 0, (fun k => ((badPositions p q (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)) =O[atTop]
          (fun k => smoothedRectScale (k+1))) (i : Fin 2) :
    Tendsto (fun k => expect (retainedJoint W (c.code k) (r k).first (r k).second) (fun z =>
      let l := retainedPairTags (P k) (S k) z
      ((adderCellLinear₁Raw W p q (c.code k) l.1.val l.2.val z i +
        adderCellLinear₂Raw W p q (c.code k) l.1.val l.2.val z i)/sqrtBlock k)^2)) atTop (𝓝 0) := by
  obtain ⟨ρ,L,D,hρ,hL,hD,hF⟩ := averaged_smoothedCellRectDensity_envelope W hp hq hf₁ hf₂
  obtain ⟨D₀,hD₀,hLog⟩ := uniform_smoothInfoDensity_log_bound W hp hq hf₁ hf₂
  let bad (k : ℕ) : ℝ := ((badPositions p q (rectInput₁ (c.code k) (r k).first)
    (rectInput₂ (c.code k) (r k).second) (ρ/4)).card:ℝ)
  let C₀ := 128*(2*L^2)*(2*KΦ)
  let C₁ := 128*(2*D)^2*2
  let C₂ := (128*(2*D)^2*(16/ρ^2)+2048*D₀^2)*(2*KΦ)
  let U (k : ℕ) := (8:ℝ)/blockLengthReal k +
    C₀*(rectBeta (k+1)*smoothedRectScale (k+1)/blockLengthReal k) +
    C₁*(rectBeta (k+1)*(Real.log (k+1:ℕ))^2*bad k/blockLengthReal k) +
    C₂*(rectBeta (k+1)*(Real.log (k+1:ℕ))^2*smoothedRectScale (k+1)/blockLengthReal k)
  have hN : Tendsto blockLengthReal atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have h₀ : Tendsto (fun k => (8:ℝ)/blockLengthReal k) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp hN).const_mul (8:ℝ)
  have hv₀ : Tendsto (fun k => rectBeta (k+1)*smoothedRectScale (k+1)/blockLengthReal k)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,blockLengthReal,pow_one,pow_zero,mul_one] using
      (adder_beta_log_budget_normalized 1 0).comp (tendsto_add_atTop_nat 1)
  have hv₁ : Tendsto (fun k => rectBeta (k+1)*(Real.log (k+1:ℕ))^2*bad k/blockLengthReal k)
      atTop (𝓝 0) := by
    simpa only [pow_one,blockLengthReal] using adder_beta_log_normalized_of_isBigO
      (G := bad) (Eventually.of_forall (fun _ => Nat.cast_nonneg _)) (hbad (ρ/4) (by positivity)) 1 2
  have hv₂ : Tendsto (fun k => rectBeta (k+1)*(Real.log (k+1:ℕ))^2*smoothedRectScale (k+1)/blockLengthReal k)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,blockLengthReal,pow_one] using
      (adder_beta_log_budget_normalized 1 2).comp (tendsto_add_atTop_nat 1)
  have hU : Tendsto U atTop (𝓝 0) := by
    simpa only [U,mul_zero,add_zero] using (((h₀.add (hv₀.const_mul C₀)).add (hv₁.const_mul C₁)).add
      (hv₂.const_mul C₂))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
  · exact Eventually.of_forall fun k =>
      InfoTheory.expect_nonneg
        (retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty).nonneg
        (fun _ => sq_nonneg _)
  · filter_upwards [hb,eventually_ge_atTop (2:ℕ)] with k hk hn₀
    let c₀ := c.code k
    let A := (r k).first
    let B := (r k).second
    let μ := retainedJoint W c₀ A B
    let tag := retainedPairTags (P k) (S k) (Y := Y) (n := k+1)
    let ν := InfoTheory.dist μ tag
    let β := rectBeta (k+1)
    let N := blockLengthReal k
    let ℓ := Real.log (k+1:ℕ)
    let Δ := smoothedRectScale (k+1)
    let E := 2*KΦ*Δ
    let D' := D₀*ℓ
    let f (z : RectangleObservation A B Y (k+1)) :=
      adderCellLinear₁Raw W p q c₀ (tag z).1.val (tag z).2.val z i +
      adderCellLinear₂Raw W p q c₀ (tag z).1.val (tag z).2.val z i
    have hn : 3 ≤ k+1 := by omega
    have hA := (r k).first_nonempty
    have hB := (r k).second_nonempty
    have hβ : 0 ≤ β := pow_nonneg (Real.log_natCast_nonneg (k+1)) _
    have hD' : 0 ≤ D' := mul_nonneg hD₀ (Real.log_natCast_nonneg _)
    obtain ⟨F,hF₀,hFpt,hFavg⟩ := hF c₀ hn hA hB (P k) (S k) hk.1 hk.2
    have hE : 2*(KΦ*Real.log (k+1:ℕ))*rectDelta (k+1) = E := by
      unfold E Δ smoothedRectScale
      ring
    rw [hE] at hFavg
    have hFavg' : expect ν (fun l => ∑ t,F l t) ≤
        2*L^2*E+(2*D*ℓ)^2*(2*bad k+(16/ρ^2)*E) := hFavg
    have hs := retained_linear_sq_le W p q c₀ hA hB (P k) (S k) i hD' hk.1 hk.2 F hF₀
      (fun l t z => hFpt l t z i) (fun t z => hLog hn
        (rectInput₁_isPMF c₀ A hA t) (rectInput₂_isPMF c₀ B hB t) z i)
    dsimp only at hs
    rw [hE] at hs
    have hs' : expect μ (fun z => (f z)^2) ≤
        8+β*(128*expect ν (fun l => ∑ t,F l t)+2048*(D')^2*E) := hs
    have hraw : expect μ (fun z => (f z)^2) ≤
        8+β*(128*(2*L^2*E+(2*D*ℓ)^2*(2*bad k+(16/ρ^2)*E))+2048*(D')^2*E) := by
      exact hs'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hFavg' (by norm_num)) le_rfl) hβ))
    have he : expect μ (fun z => (f z/sqrtBlock k)^2) = expect μ (fun z => (f z)^2)/N := by
      simp_rw [div_pow,show (sqrtBlock k)^2 = N from Real.sq_sqrt (Nat.cast_nonneg _),
        div_eq_inv_mul,expect_const_mul]
    change expect μ (fun z => (f z/sqrtBlock k)^2) ≤ U k
    rw [he]
    refine (div_le_div_of_nonneg_right hraw (Nat.cast_nonneg (k+1))).trans_eq ?_
    dsimp [C₀,C₁,C₂,U,E,D',β,ℓ,N,Δ,blockLengthReal]
    ring

end
end DMMAC
