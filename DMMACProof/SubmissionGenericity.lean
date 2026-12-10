import DMMACProof.GeneralizedAdderMinor
import DMMACProof.TwoUseExpansion
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Ingredients of the genericity remark after Theorem 2 of v9.0.4. The
Lebesgue coordinates omit exactly one entry of each stochastic channel row.
The null set for positivity and the posterior gap is independent of the input
law, even when the candidate optimizing inputs have proper supports. -/

namespace DMMAC.Literature
open MeasureTheory
/-- B. S. Mityagin, *The Zero Set of a Real Analytic Function*, Prop. 0,
arXiv:1512.07276, Mathematical Notes 107 (2020), 529–530, on a connected open domain of finite-dimensional real coordinate space. -/
axiom mityaginOn {ι : Type*} [Fintype ι] (U : Set (ι → ℝ))
    (hU : IsOpen U) (hconn : IsConnected U) (f : (ι → ℝ) → ℝ)
    (hf : ∀ x ∈ U, AnalyticAt ℝ f x) (hn : ∃ x ∈ U, f x ≠ 0) :
    ∀ᵐ x ∂volume, x ∈ U → f x ≠ 0

theorem mityagin {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ)
    (hf : ∀ x, AnalyticAt ℝ f x) (hn : ∃ x, f x ≠ 0) : ∀ᵐ x ∂volume, f x ≠ 0 := by
  obtain ⟨x,hx⟩ := hn
  simpa using mityaginOn Set.univ isOpen_univ isConnected_univ f
    (fun x _ => hf x) ⟨x,Set.mem_univ _,hx⟩
end DMMAC.Literature

namespace DMMAC.Genericity
open InfoTheory MeasureTheory Finset Matrix
open scoped BigOperators

noncomputable section
variable {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
  [Nonempty A] [Nonempty B] [Nonempty Y]

/-- A nonzero minor on four used inputs suffices. Symbols outside these
two pairs may have zero mass. The argument applies the posterior factorization
criterion on the positive output fiber, as in GeneralizedAdderMinor. -/
theorem positiveGap_of_supported_minor (W : Channel A B Y)
    {p₁ : A → ℝ} {p₂ : B → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂)
    (a a' : A) (b b' : B) (y : Y)
    (hpa : 0 < p₁ a) (hpa' : 0 < p₁ a') (hqb : 0 < p₂ b) (hqb' : 0 < p₂ b')
    (hpos : 0 < W.transition (a,b) y)
    (hminor : W.transition (a,b) y * W.transition (a',b') y ≠
      W.transition (a,b') y * W.transition (a',b) y) :
    positiveGap W p₁ p₂ := by
  have hy : 0 < dist (macJoint p₁ p₂ W.transition) Prod.snd y :=
    dist_pos (ω := ((a,b),y)) (macJoint_isPMF h₁ h₂ W.stochastic) Prod.snd
      (mul_pos (mul_pos hpa hqb) hpos)
  let μ := macJoint p₁ p₂ W.transition
  let X : (A × B) × Y → A := fun z => z.1.1
  let Z : (A × B) × Y → B := fun z => z.1.2
  have hμ : IsPMF μ := macJoint_isPMF h₁ h₂ W.stochastic
  have hnn := condMutualInfo_nonneg hμ X Z Prod.snd
  change 0 < condMutualInfo μ X Z Prod.snd
  by_contra! h
  have hind := (condMutualInfo_eq_zero_iff hμ X Z Prod.snd).mp (le_antisymm h hnn)
  obtain ⟨u,v,hAB⟩ := (condIndep_iff_factorization hμ X Prod.snd Z).mp hind
  have hfactor (s : A) (t : B) : μ ((s,t),y) = u s y * v y t := by
    let f : ((A × B) × Y) → A × Y × B := fun z => (z.1.1,z.2,z.1.2)
    have hf : Function.Injective f := by
      rintro ⟨⟨s,t⟩,v⟩ ⟨⟨s',t'⟩,v'⟩ e
      simp only [f,Prod.mk.injEq] at e ⊢
      exact ⟨⟨e.1,e.2.2⟩,e.2.1⟩
    have he : dist μ (pair X (pair Prod.snd Z)) (s,y,t) = μ ((s,t),y) :=
      (dist_eq_of_injective μ f hf (U := id) (fun _ => rfl) ((s,t),y)).trans
        (congrFun (dist_id μ) ((s,t),y))
    rw [← he]
    exact hAB s y t hy
  have hdet : μ ((a,b),y) * μ ((a',b'),y) = μ ((a,b'),y) * μ ((a',b),y) := by
    simp only [hfactor]
    ring
  change (p₁ a*p₂ b*W.transition (a,b) y)*(p₁ a'*p₂ b'*W.transition (a',b') y) =
    (p₁ a*p₂ b'*W.transition (a,b') y)*(p₁ a'*p₂ b*W.transition (a',b) y) at hdet
  have hprod := mul_pos (mul_pos (mul_pos hpa hpa') hqb) hqb'
  apply hminor
  apply mul_left_cancel₀ hprod.ne'
  linear_combination hdet

private theorem two_support_of_entropy_pos {I : Type*} [Fintype I] {p : I → ℝ}
    (hp : IsPMF p) (hh : 0 < entropy p) :
    ∃ i j, i ≠ j ∧ 0 < p i ∧ 0 < p j := by
  classical
  obtain ⟨i,_,hi⟩ := (sum_pos_iff_of_nonneg (fun k (_ : k ∈ univ) => hp.nonneg k)).mp
    (show 0 < ∑ i, p i by rw [hp.sum_eq_one]; norm_num)
  by_contra ex
  have hother (j : I) (hj : j ≠ i) : p j = 0 := by
    by_contra h
    exact ex ⟨i,j,Ne.symm hj,hi,(hp.nonneg j).lt_of_ne (Ne.symm h)⟩
  have hone : p i = 1 := by
    rw [← hp.sum_eq_one]
    exact (sum_eq_single i (fun j _ h => hother j h) (by simp)).symm
  apply hh.ne'
  exact (entropy_eq_zero_iff hp).2 ⟨i, fun j => by
    split_ifs with h
    · simpa [h] using hone
    · exact hother j h⟩

/-- Positive corner rates preclude a single supported symbol for either user. -/
theorem corner_supports (W : Channel A B Y)
    {p : A → ℝ} {q : B → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (h₁ : 0 < (productCorner W p q).1) (h₂ : 0 < (productCorner W p q).2) :
    (∃ a a', a ≠ a' ∧ 0 < p a ∧ 0 < p a') ∧
    (∃ b b', b ≠ b' ∧ 0 < q b ∧ 0 < q b') := by
  let μ := macJoint p q W.transition
  let X : (A × B) × Y → A := fun z => z.1.1
  let Z : (A × B) × Y → B := fun z => z.1.2
  have hμ : IsPMF μ := macJoint_isPMF hp hq W.stochastic
  apply And.intro
  · apply two_support_of_entropy_pos hp
    change 0 < condEntropy μ X Z - condEntropy μ X (pair Prod.snd Z) at h₁
    have h := condEntropy_le_entropy hμ X Z
    have he : entropyRV μ X = entropy p := by
      rw [entropyRV,show dist μ X = p from dist_macJoint_fst hq W.stochastic]
    linarith [condEntropy_nonneg hμ X (pair Prod.snd Z)]
  · apply two_support_of_entropy_pos hq
    rw [productCorner_snd_eq_mutualInfo W hp hq,mutualInfo_eq_entropy_sub_condEntropy hμ] at h₂
    have he : entropyRV μ Z = entropy q := by
      rw [entropyRV,show dist μ Z = q from dist_macJoint_snd hp W.stochastic]
    change 0 < entropyRV μ Z - condEntropy μ Z Prod.snd at h₂
    linarith [condEntropy_nonneg hμ Z Prod.snd]

variable {O : Type*} [Fintype O]
abbrev Coordinates (A B O : Type*) := ((A × B) × O) → ℝ

/-- The omitted coordinate is one minus the sum of the free entries. -/
def entry (x : Coordinates A B O) (i : A × B) : Option O → ℝ
  | some o => x (i,o)
  | none => 1 - ∑ o, x (i,o)

def valid (x : Coordinates A B O) : Prop := ∀ i y, 0 ≤ entry x i y

def channel (x : Coordinates A B O) (hx : valid x) : Channel A B (Option O) where
  transition := entry x
  stochastic i := ⟨hx i, by simp [Fintype.sum_option,entry]⟩

private theorem analytic_coordinate {I : Type*} [Fintype I] (i : I) (x : I → ℝ) :
    AnalyticAt ℝ (fun t : I → ℝ => t i) x :=
  (ContinuousLinearMap.proj (R := ℝ) i).analyticAt x

omit [Nonempty A] [Nonempty B] in
theorem almostEvery_nonzero_entries :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ i y, entry x i y ≠ 0 := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun y => ?_
  cases y with
  | none =>
    apply Literature.mityagin (fun x : Coordinates A B O => 1 - ∑ o, x (i,o))
    · intro x
      exact analyticAt_const.sub (univ.analyticAt_fun_sum (fun o _ => analytic_coordinate (i,o) x))
    · exact ⟨0, by simp⟩
  | some o =>
    apply Literature.mityagin (fun x : Coordinates A B O => x (i,o))
    · exact analytic_coordinate (i,o)
    · exact ⟨fun _ => 1, one_ne_zero⟩

omit [Nonempty A] [Nonempty B] in
theorem almostEvery_minors (o : O) :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ a a' : A, ∀ b b' : B, a ≠ a' → b ≠ b' →
      x ((a,b),o) * x ((a',b'),o) ≠ x ((a,b'),o) * x ((a',b),o) := by
  classical
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun a' =>
    ae_all_iff.2 fun b => ae_all_iff.2 fun b' => ?_
  by_cases ha : a = a'
  · exact Filter.Eventually.of_forall fun _ h _ => (h ha).elim
  by_cases hb : b = b'
  · exact Filter.Eventually.of_forall fun _ _ h => (h hb).elim
  let f := fun x : Coordinates A B O =>
    x ((a,b),o) * x ((a',b'),o) - x ((a,b'),o) * x ((a',b),o)
  have h := Literature.mityagin f (fun x =>
    ((analytic_coordinate ((a,b),o) x).mul (analytic_coordinate ((a',b'),o) x)).sub
      ((analytic_coordinate ((a,b'),o) x).mul (analytic_coordinate ((a',b),o) x))) (by
    refine ⟨fun c => if c.1 = (a,b) ∨ c.1 = (a',b') then 1 else 0,?_⟩
    simp [f,ha,hb,Ne.symm ha,Ne.symm hb])
  filter_upwards [h] with x hx
  exact fun _ _ => sub_ne_zero.mp hx

/-- Almost everywhere on the channel polytope, every product input giving
positive corner rates has a positive conditional information gap. This
quantifies over all supports after choosing the same null set of channels. -/
theorem almostEvery_positive_and_gap (o : O) :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x,
      (∀ i y, 0 < (channel x hx).transition i y) ∧
      ∀ p q, IsPMF p → IsPMF q → 0 < (productCorner (channel x hx) p q).1 →
        0 < (productCorner (channel x hx) p q).2 → positiveGap (channel x hx) p q := by
  filter_upwards [almostEvery_nonzero_entries (A := A) (B := B) (O := O),
    almostEvery_minors (A := A) (B := B) o] with x hn hm
  intro hx
  have hpos (i y) : 0 < entry x i y := (hx i y).lt_of_ne (hn i y).symm
  refine ⟨hpos,?_⟩
  intro p q hp hq h₁ h₂
  obtain ⟨⟨a,a',ha,hpa,hpa'⟩,⟨b,b',hb,hqb,hqb'⟩⟩ :=
    corner_supports (channel x hx) hp hq h₁ h₂
  exact positiveGap_of_supported_minor (channel x hx) hp hq a a' b b' (some o)
    hpa hpa' hqb hqb' (hpos (a,b) (some o)) (hm a a' b b' ha hb)

/-- Rank of the diagonal block of the two users' covariance matrices. -/
theorem block_rank {I J : Type*} [Fintype I] [Fintype J]
    (U : Matrix I I ℝ) (V : Matrix J J ℝ) :
    (Matrix.fromBlocks U 0 0 V).rank = U.rank + V.rank := by
  let D := Matrix.fromBlocks U 0 0 V
  let E := LinearEquiv.sumArrowLequivProdArrow I J ℝ ℝ
  let S := LinearMap.range U.mulVecLin
  let T := LinearMap.range V.mulVecLin
  have hm (z : I ⊕ J → ℝ) : E (D.mulVecLin z) =
      (U.mulVecLin (z ∘ Sum.inl), V.mulVecLin (z ∘ Sum.inr)) := by
    change E ((Matrix.fromBlocks U 0 0 V).mulVec z) = _
    rw [Matrix.fromBlocks_mulVec]
    ext <;> simp [E]
  have hr : (LinearMap.range D.mulVecLin).map E.toLinearMap = S.prod T := by
    ext z
    constructor
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      change (E (D.mulVecLin v)).1 ∈ S ∧ (E (D.mulVecLin v)).2 ∈ T
      rw [hm]
      exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
    · rintro ⟨⟨v,hv⟩,⟨w,hw⟩⟩
      refine ⟨_,⟨Sum.elim v w,rfl⟩,?_⟩
      change E (D.mulVecLin _) = _
      rw [hm]
      exact Prod.ext hv hw
  have hd := E.finrank_map_eq (LinearMap.range D.mulVecLin)
  rw [hr] at hd
  change Module.finrank ℝ (LinearMap.range D.mulVecLin) = _
  rw [← hd,(S.prodEquiv T).finrank_eq,Module.finrank_prod]
  rfl

/-- Left multiplication by the stacked rows, transposed, preserves rank
on arrays whose first-user coordinates have zero sum in every column. -/
theorem rank_map_centered {I : Type*} [Fintype I] (W : Channel A B Y)
    {p : A → ℝ} {q : B → ℝ} (hp : IsPMF p) (hr : outputRankCondition W p q)
    (M : Matrix (A ⊕ B) I ℝ) (hc : ∀ i, ∑ a, M (.inl a) i = 0) :
    ((stackedOutput W p q)ᵀ*M).rank = M.rank := by
  let P := stackedOutput W p q
  have hker : (Pᵀ*M).mulVecLin.ker = M.mulVecLin.ker := by
    ext v
    simp only [LinearMap.mem_ker,Matrix.mulVecLin_mul,LinearMap.comp_apply]
    constructor
    · intro hz
      let w := M.mulVec v
      have he : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := funext (fun s => by cases s <;> rfl)
      have hsum : ∑ a, w (.inl a) = 0 := by
        simp only [w,Matrix.mulVec,dotProduct]
        rw [sum_comm]
        simp only [← sum_mul,hc,zero_mul,sum_const_zero]
      have hd : Pᵀ.mulVecLin (Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr)) = 0 := by
        rw [← he]
        exact hz
      obtain ⟨h₁,h₂⟩ := outputRank_tangent_injective W hp hr _ _ hsum hd
      change w = 0
      funext s
      cases s with
      | inl a => exact congrFun h₁ a
      | inr b => exact congrFun h₂ b
    · intro h
      rw [h,map_zero]
  have h1 := (Pᵀ*M).mulVecLin.finrank_range_add_finrank_ker
  have h2 := M.mulVecLin.finrank_range_add_finrank_ker
  rw [hker] at h1
  change Module.finrank ℝ (LinearMap.range (Pᵀ*M).mulVecLin) = _
  exact Nat.add_right_cancel (h1.trans h2.symm)

private theorem stacked_rank_both (W : Channel A B Y) {p : A → ℝ} {q : B → ℝ}
    (hp : IsPMF p) (hr : outputRankCondition W p q)
    (D : Matrix (A ⊕ B) (A ⊕ B) ℝ) (hc : ∀ i, ∑ a, D (.inl a) i = 0)
    (hrw : ∀ i, ∑ a, D i (.inl a) = 0) :
    ((stackedOutput W p q)ᵀ*D*stackedOutput W p q).rank = D.rank := by
  let P := stackedOutput W p q
  have hL := rank_map_centered W hp hr D hc
  have hR : ∀ i, ∑ a, ((Pᵀ*D)ᵀ) (.inl a) i = 0 := by
    intro y
    simp only [Matrix.transpose_apply,Matrix.mul_apply]
    rw [sum_comm]
    simp only [← mul_sum,hrw,mul_zero,sum_const_zero]
  have he := rank_map_centered W hp hr (Pᵀ*D)ᵀ hR
  rw [← Matrix.transpose_mul,Matrix.rank_transpose,Matrix.rank_transpose] at he
  exact he.trans hL

private theorem residual_rank_sum (W : Channel A B Y) {p : A → ℝ} {q : B → ℝ}
    (hp : IsPMF p) (hr : outputRankCondition W p q)
    (j : A × A → ℝ) (k : B × B → ℝ) (hj : IsPMF j) :
    (Matrix.of fun y z => twoUseLinear W p p q q (pairResidual j) (pairResidual k) (y,z)).rank =
    (Matrix.of fun a a' => pairResidual j (a,a')).rank +
      (Matrix.of fun b b' => pairResidual k (b,b')).rank := by
  let U : Matrix A A ℝ := Matrix.of fun a a' => pairResidual j (a,a')
  let V : Matrix B B ℝ := Matrix.of fun b b' => pairResidual k (b,b')
  let D := Matrix.fromBlocks U 0 0 V
  have hl : (Matrix.of fun y z => twoUseLinear W p p q q (pairResidual j) (pairResidual k) (y,z)) =
      (stackedOutput W p q)ᵀ * D * stackedOutput W p q := by
    ext y z
    exact twoUseLinear_eq_matrix _ _ _ _ _ _ _ _ _
  rw [hl,stacked_rank_both W hp hr D]
  · exact block_rank U V
  · intro i
    cases i with
    | inl a => exact pairResidual_second hj a
    | inr b => simp [D]
  · intro i
    cases i with
    | inl a => exact pairResidual_first hj a
    | inr b => simp [D]

private def bitSign (a : Bool) : ℝ := if a then -1 else 1

private theorem binary_residual (j : Bool × Bool → ℝ) (hj : IsPMF j) (a a' : Bool) :
    pairResidual j (a,a') = pairResidual j (false,false) * bitSign a * bitSign a' := by
  have h₁ := pairResidual_first hj false
  have h₂ := pairResidual_second hj false
  have h₃ := pairResidual_first hj true
  simp only [pairFirst,pairSecond,Fintype.sum_bool] at h₁ h₂ h₃
  cases a <;> cases a' <;> norm_num [bitSign] <;> linarith

private theorem matrix_eq_zero_of_rank_zero {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (h : M.rank = 0) : M = 0 := by
  classical
  have hbot : LinearMap.range M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  ext i j
  have hm : M.mulVecLin (Pi.single j 1) ∈ LinearMap.range M.mulVecLin := ⟨_,rfl⟩
  rw [hbot,Submodule.mem_bot] at hm
  have h' := congrFun hm i
  simpa [Matrix.mulVecLin_apply,Matrix.mulVec_single_one] using h'

/-- For a binary first input the interaction term factors through the
second user's residual matrix. No symmetry of that matrix is needed. -/
private theorem binary_interaction_factor (W : Channel Bool B Y)
    {j : Bool × Bool → ℝ} (hj : IsPMF j) (k : B × B → ℝ) :
    let H := Matrix.of fun b y => W.transition (false,b) y - W.transition (true,b) y
    let V := Matrix.of fun b b' => pairResidual k (b,b')
    (Matrix.of fun y z => -twoUseOutput W (pairResidual j) (pairResidual k) (y,z)) =
      ((-pairResidual j (false,false)) • H)ᵀ * V * H := by
  ext y z
  simp only [Matrix.of_apply,twoUseOutput_eq_sum]
  simp only [Fintype.sum_bool]
  rw [binary_residual j hj false true,binary_residual j hj true false,binary_residual j hj true true]
  simp only [bitSign,Bool.false_eq_true,ite_false,ite_true,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.of_apply,sum_mul]
  conv_rhs => rw [sum_comm]
  simp only [← sum_add_distrib,← sum_neg_distrib]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

/-- When the first input is binary, one-use rank already implies two-use
identification at every pair of marginals, including on boundary faces. -/
theorem binary_first_twoUse (W : Channel Bool B Y) {p : Bool → ℝ} {q : B → ℝ}
    (hp : IsPMF p) (hr : outputRankCondition W p q) : twoUseCondition W p q := by
  intro j k hj hk ho
  let U := Matrix.of fun a a' => pairResidual j (a,a')
  let V := Matrix.of fun b b' => pairResidual k (b,b')
  let L := twoUseLinear W p p q q (pairResidual j) (pairResidual k)
  let M := Matrix.of fun y z => L (y,z)
  let H := Matrix.of fun b y => W.transition (false,b) y - W.transition (true,b) y
  have hj1 : pairFirst j = p := funext hj.first
  have hj2 : pairSecond j = p := funext hj.second
  have hk1 : pairFirst k = q := funext hk.first
  have hk2 : pairSecond k = q := funext hk.second
  have hx := twoUseOutput_expand W j k
  dsimp only at hx
  rw [hj1,hj2,hk1,hk2,twoUseOutput_product,ho,sub_self] at hx
  have hm : M = ((-pairResidual j (false,false)) • H)ᵀ * V * H := by
    rw [← binary_interaction_factor W hj.pmf k]
    ext y z
    have h := congrFun hx (y,z)
    change 0 = L (y,z) + twoUseOutput W (pairResidual j) (pairResidual k) (y,z) at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hl : M.rank = U.rank + V.rank := residual_rank_sum W hp hr j k hj.pmf
  have hu : M.rank ≤ V.rank := by
    rw [hm]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hz : U = 0 := matrix_eq_zero_of_rank_zero U (by omega)
  have hjz : pairResidual j = 0 := funext fun a => congrFun (congrFun hz a.1) a.2
  have hM : M = 0 := by
    rw [hm,congrFun hjz (false,false)]
    simp
  have hv : V = 0 := matrix_eq_zero_of_rank_zero V (by rw [hM,Matrix.rank_zero] at hl; omega)
  have hkz : pairResidual k = 0 := funext fun b => congrFun (congrFun hv b.1) b.2
  simpa [pairResidual,hj1,hj2,hk1,hk2,sub_eq_zero] using And.intro hjz hkz

/-- Exchanging the users does not affect either identification condition. -/
def swapped (W : Channel A B Y) : Channel B A Y where
  transition x := W.transition (x.2,x.1)
  stochastic x := W.stochastic (x.2,x.1)

theorem rank_swapped (W : Channel A B Y) {p : A → ℝ} {q : B → ℝ}
    (hr : outputRankCondition W p q) : outputRankCondition (swapped W) q p := by
  let e : B ⊕ A ≃ A ⊕ B := Equiv.sumComm _ _
  have h : stackedOutput (swapped W) q p =
      (stackedOutput W p q).submatrix e (Equiv.refl Y) := by
    ext s y
    cases s <;> rfl
  unfold outputRankCondition at hr ⊢
  rw [h,Matrix.rank_submatrix,add_comm]
  exact hr

theorem output_swapped (W : Channel A B Y) (p : A → ℝ) (q : B → ℝ) :
    outputLaw (swapped W) q p = outputLaw W p q := by
  funext y
  simp only [outputLaw_eq_sum,swapped]
  rw [sum_comm]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

theorem twoUse_swapped (W : Channel A B Y) (j : A × A → ℝ) (k : B × B → ℝ) :
    twoUseOutput (swapped W) k j = twoUseOutput W j k := by
  funext yz
  simp only [twoUseOutput,InfoTheory.expect,sum_mul,swapped]
  rw [sum_comm]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

theorem binary_second_twoUse (W : Channel A Bool Y) {p : A → ℝ} {q : Bool → ℝ}
    (hq : IsPMF q) (hr : outputRankCondition W p q) : twoUseCondition W p q := by
  intro j k hj hk ho
  have h := binary_first_twoUse (swapped W) hq (rank_swapped W hr) k j hk hj
  rw [twoUse_swapped,output_swapped] at h
  exact (h ho).symm

/-- Stacking each user's two-symbol table as a matrix on joint input pairs
exhibits the two independent channel operations as left and right factors. -/
def jointPair (j : A × A → ℝ) (k : B × B → ℝ) : Matrix (A × B) (A × B) ℝ :=
  Matrix.of fun x z => j (x.1,z.1) * k (x.2,z.2)

theorem twoUse_joint_matrix (W : Channel A B Y) (j : A × A → ℝ) (k : B × B → ℝ) :
    (Matrix.of fun y z => twoUseOutput W j k (y,z)) =
    (Matrix.of W.transition)ᵀ * jointPair j k * Matrix.of W.transition := by
  ext y z
  simp only [Matrix.of_apply,twoUseOutput_eq_sum,Matrix.mul_apply,Matrix.transpose_apply,
    Fintype.sum_prod_type,sum_mul,jointPair]
  conv_rhs => enter [2, a']; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro a' _
  conv_rhs => rw [sum_comm]
  repeat' (apply sum_congr rfl; intro _ _)
  ring

/-- Full rank on all joint inputs suffices for two-use identification at
every pair of marginals. This also applies to alphabets larger than binary. -/
theorem twoUse_of_jointRank (W : Channel A B Y)
    (hW : (Matrix.of W.transition).rank = Fintype.card (A × B))
    {p : A → ℝ} {q : B → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    twoUseCondition W p q := by
  classical
  let K := Matrix.of W.transition
  have hsur : Function.Surjective K.mulVec := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hW
  choose f hf using fun x : A × B => hsur (Pi.single x 1)
  let T : Matrix Y (A × B) ℝ := Matrix.of fun y x => f x y
  have hT : K*T = 1 := by
    ext i x
    change K.mulVec (f x) i = _
    rw [hf,Pi.single_apply,Matrix.one_apply]
  intro j k hj hk h
  rw [← twoUseOutput_product W p q] at h
  have he : Kᵀ*jointPair j k*K = Kᵀ*jointPair (prodDist p p) (prodDist q q)*K := by
    rw [← twoUse_joint_matrix,← twoUse_joint_matrix,h]
  have hcancel (M : Matrix (A × B) (A × B) ℝ) : Tᵀ*(Kᵀ*M*K)*T = M := by
    calc
      _ = (K*T)ᵀ*M*(K*T) := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hT,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
  have hid := congrArg (fun M => Tᵀ*M*T) he
  simp only [hcancel] at hid
  have hpoint (a a' : A) (b b' : B) :
      j (a,a')*k (b,b') = prodDist p p (a,a')*prodDist q q (b,b') :=
    congrFun (congrFun hid (a,b)) (a',b')
  constructor
  · funext a
    have hs := congrArg (fun f : B × B → ℝ => ∑ b, f b)
      (funext fun b : B × B => hpoint a.1 a.2 b.1 b.2)
    simpa only [← mul_sum,hk.pmf.sum_eq_one,(hq.prodDist hq).sum_eq_one,mul_one] using hs
  · funext b
    have hs := congrArg (fun f : A × A → ℝ => ∑ a, f a)
      (funext fun a : A × A => hpoint a.1 a.2 b.1 b.2)
    simpa only [← sum_mul,hj.pmf.sum_eq_one,(hp.prodDist hp).sum_eq_one,one_mul] using hs

end
end DMMAC.Genericity

namespace DMMAC.Literature
/-- Horn and Johnson, *Topics in Matrix Analysis*, Theorem 4.2.15, rank
consequence of the singular-value formula. See also K. Schäcke, *On the
Kronecker Product*, KRON 16, p. 10, where the rank identity is displayed.
Only real matrices are used here. -/
axiom kroneckerRank {I J : Type*} [Fintype I] [Fintype J]
    (U : Matrix I I ℝ) (V : Matrix J J ℝ) :
    (Matrix.kronecker U V).rank = U.rank * V.rank
end DMMAC.Literature

namespace DMMAC.Genericity
open InfoTheory Finset Matrix
noncomputable section
variable {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
  [Nonempty A] [Nonempty B] [Nonempty Y]

/-- Cancellation in two uses forces the sum of the two temporal residual
ranks to be no larger than their product. The input tables may be asymmetric. -/
theorem cancellation_rank_bound (W : Channel A B Y) {p : A → ℝ} {q : B → ℝ}
    (hp : IsPMF p) (hr : outputRankCondition W p q)
    {j : A × A → ℝ} {k : B × B → ℝ} (hj : HasTwoMarginals j p) (hk : HasTwoMarginals k q)
    (ho : twoUseOutput W j k = prodDist (outputLaw W p q) (outputLaw W p q)) :
    let U := Matrix.of fun a a' => pairResidual j (a,a')
    let V := Matrix.of fun b b' => pairResidual k (b,b')
    U.rank + V.rank ≤ U.rank * V.rank := by
  let U := Matrix.of fun a a' => pairResidual j (a,a')
  let V := Matrix.of fun b b' => pairResidual k (b,b')
  let K := Matrix.of W.transition
  let L := Matrix.of fun y z => twoUseLinear W p p q q (pairResidual j) (pairResidual k) (y,z)
  have hx := twoUseOutput_expand W j k
  dsimp only at hx
  rw [show pairFirst j = p from funext hj.first,show pairSecond j = p from funext hj.second,
    show pairFirst k = q from funext hk.first,show pairSecond k = q from funext hk.second,
    twoUseOutput_product,ho,sub_self] at hx
  have he : L = (-Kᵀ) * Matrix.kronecker U V * K := by
    rw [Matrix.neg_mul,Matrix.neg_mul]
    change L = -(Kᵀ * jointPair (pairResidual j) (pairResidual k) * K)
    rw [← twoUse_joint_matrix]
    ext y z
    exact eq_neg_of_add_eq_zero_left (congrFun hx (y,z)).symm
  change U.rank + V.rank ≤ U.rank * V.rank
  calc
    _ = L.rank := (residual_rank_sum W hp hr j k hj.pmf).symm
    _ ≤ (Matrix.kronecker U V).rank := by
      rw [he]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    _ = _ := Literature.kroneckerRank U V

/-- The only rank pair satisfying the cancellation inequality with a
component below two is (0,0). -/
theorem cancellation_ranks {r s : ℕ} (h : r+s ≤ r*s) :
    (r = 0 ∧ s = 0) ∨ (2 ≤ r ∧ 2 ≤ s) := by
  by_cases hr : 2 ≤ r
  · by_cases hs : 2 ≤ s
    · exact Or.inr ⟨hr,hs⟩
    · interval_cases s <;> simp_all
  · interval_cases r <;> simp_all

/-- Accounting for both variable input marginals in the codimension bound.
The two ternary inputs and five outputs are the unique equality case
at the sharp size threshold. Dimensions here count independent coordinates. -/
theorem codimension_exceeds_marginal_dimensions {a b d r s : ℤ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hd : a+b ≤ d) (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hra : r ≤ a) (hsb : s ≤ b) :
    4*d-2*(a+b)-4 ≤ a*s+b*r-r*s+(d-(a+b))*(r+s) ∧
    (a+b < 4*d-2*(a+b)-4 ∨ (a=2 ∧ b=2 ∧ d=4)) := by
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hsb),
      mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ha),
      mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ r+s-4 by omega)]
  · omega

/-- Centered indicator basis with an omitted reference symbol. -/
def centered {I : Type*} [DecidableEq I] (p : Option I → ℝ) (i : Option I) (u : I) : ℝ :=
  (if i = some u then 1 else 0) - p (some u)

theorem centered_mean {I : Type*} [Fintype I] [DecidableEq I]
    {p : Option I → ℝ} (hp : IsPMF p) (u : I) : ∑ i, p i * centered p i u = 0 := by
  simp [centered,mul_sub,sum_sub_distrib,← sum_mul,hp.sum_eq_one,mul_ite]

private theorem centered_test {I : Type*} [Fintype I] [DecidableEq I]
    (p g : Option I → ℝ) (u : I) :
    ∑ i, p i * centered p i u * g i =
      p (some u) * (g (some u) - ∑ i, p i*g i) := by
  have h (i) : p i * centered p i u * g i =
      (if i = some u then p i*g i else 0) - p (some u)*(p i*g i) := by
    by_cases h : i = some u <;> simp [centered,h] <;> ring
  simp only [h,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,mul_sub]

private theorem constant_of_centered_tests {I : Type*} [Fintype I] [DecidableEq I]
    {p : Option I → ℝ} (hp : IsPMF p) (hpos : ∀ i, 0 < p i) (g : Option I → ℝ)
    (h : ∀ u, ∑ i, p i*centered p i u*g i = 0) : ∀ i, g i = g none := by
  let c := ∑ i, p i*g i
  have hv (u : I) : g (some u) = c := by
    have he := h u
    rw [centered_test] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hpos _).ne')
  have hc : ∑ i, p i*(g i-c) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hp.sum_eq_one,one_mul,c,sub_self]
  rw [Fintype.sum_option] at hc
  simp only [hv,sub_self,mul_zero,sum_const_zero,add_zero] at hc
  have hn : g none = c := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (hpos none).ne')
  intro i
  cases i with
  | none => rfl
  | some u => exact (hv u).trans hn.symm

abbrev Plane := Fin 2
abbrev Four := Plane ⊕ Plane
abbrev Three := Option Plane

def effectFirst (p : Three → ℝ) (i : Three) : Four → ℝ :=
  Sum.elim (centered p i) (fun _ => 0)
def effectSecond (q : Three → ℝ) (j : Three) : Four → ℝ :=
  Sum.elim (fun _ => 0) (centered q j)

def ternaryFeatures (p q : Three → ℝ) (α : ℝ) (K : Matrix Four (Plane × Plane) ℝ)
    (i j : Three) (v : Four) : ℝ :=
  effectFirst p i v + α*effectSecond q j v +
    ∑ u, ∑ w, K v (u,w) * (centered p i u * centered q j w)

theorem mean_features_first (p : Three → ℝ) {q : Three → ℝ} (hq : IsPMF q)
    (α : ℝ) (K : Matrix Four (Plane × Plane) ℝ) (i : Three) (v : Four) :
    ∑ j, q j*ternaryFeatures p q α K i j v = effectFirst p i v := by
  have hm (u w : Plane) :
      ∑ j, q j*(K v (u,w)*(centered p i u*centered q j w)) = 0 := by
    calc
      _ = (K v (u,w)*centered p i u) * ∑ j, q j*centered q j w := by
        rw [mul_sum]; apply sum_congr rfl; intro j _; ring
      _ = 0 := by rw [centered_mean hq,mul_zero]
  have hmix : ∑ j, q j * (∑ u, ∑ w, K v (u,w)*(centered p i u*centered q j w)) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]; apply sum_eq_zero; intro u _; rw [sum_comm]; simp [hm]
  have hs : ∑ j, q j*(α*effectSecond q j v) = 0 := by
    cases v with
    | inl u => simp [effectSecond]
    | inr w =>
      change ∑ j, q j*(α*centered q j w) = 0
      simp only [mul_left_comm,← mul_sum,centered_mean hq,mul_zero]
  simp only [ternaryFeatures,mul_add,sum_add_distrib,hmix,hs,add_zero,← sum_mul,hq.sum_eq_one,one_mul]

theorem mean_features_second {p : Three → ℝ} (hp : IsPMF p) (q : Three → ℝ)
    (α : ℝ) (K : Matrix Four (Plane × Plane) ℝ) (j : Three) (v : Four) :
    ∑ i, p i*ternaryFeatures p q α K i j v = α*effectSecond q j v := by
  have hm (u w : Plane) :
      ∑ i, p i*(K v (u,w)*(centered p i u*centered q j w)) = 0 := by
    calc
      _ = (K v (u,w)*centered q j w) * ∑ i, p i*centered p i u := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      _ = 0 := by rw [centered_mean hp,mul_zero]
  have hmix : ∑ i, p i * (∑ u, ∑ w, K v (u,w)*(centered p i u*centered q j w)) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]; apply sum_eq_zero; intro u _; rw [sum_comm]; simp [hm]
  have hs : ∑ i, p i*effectFirst p i v = 0 := by
    cases v with
    | inl u => exact centered_mean hp u
    | inr w => simp [effectFirst]
  simp only [ternaryFeatures,mul_add,sum_add_distrib,hmix,hs,zero_add,add_zero,← sum_mul,hp.sum_eq_one,one_mul]

private theorem centered_spans (p : Three → ℝ) (v : Plane → ℝ)
    (h : ∀ i, ∑ u, centered p i u * v u = 0) : v = 0 := by
  funext u
  have he := sub_eq_zero.mpr ((h (some u)).trans (h none).symm)
  simp only [← sum_sub_distrib] at he
  simp [centered,sub_mul,ite_mul,Finset.sum_ite_eq] at he
  simpa using he

private theorem projection_zero (p q : Three → ℝ) (hp : IsPMF p) (hq : IsPMF q)
    {α : ℝ} (hα : α ≠ 0) (K : Matrix Four (Plane × Plane) ℝ) (v : Four → ℝ)
    (h : ∀ i j, ∑ l, ternaryFeatures p q α K i j l * v l = 0) : v = 0 := by
  have hm (r : Three → ℝ) (F : Three → Four → ℝ)
      (hh : ∀ i, ∑ l, F i l*v l = 0) : ∑ l, (∑ i, r i*F i l)*v l = 0 := by
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum,hh,mul_zero,sum_const_zero]
  have hfst (i : Three) : ∑ u, centered p i u * v (.inl u) = 0 := by
    have hv := hm q (fun (j : Three) (l : Four) => ternaryFeatures p q α K i j l) (h i)
    simpa only [mean_features_first p hq,Fintype.sum_sum_type,effectFirst,Sum.elim_inl,
      Sum.elim_inr,zero_mul,sum_const_zero,add_zero] using hv
  have hsnd (j : Three) : ∑ w, centered q j w * v (.inr w) = 0 := by
    have hv := hm p (fun (i : Three) (l : Four) => ternaryFeatures p q α K i j l) (fun i => h i j)
    simp only [mean_features_second hp q,Fintype.sum_sum_type,effectSecond,Sum.elim_inl,
      Sum.elim_inr,zero_mul,sum_const_zero,zero_add,mul_assoc,← mul_sum] at hv
    exact (mul_eq_zero.mp hv).resolve_left hα
  funext i
  cases i with
  | inl u => exact congrFun (centered_spans p _ hfst) u
  | inr w => exact congrFun (centered_spans q _ hsnd) w

def rowSecondMoment (q : Three → ℝ) (Z : Three → Three → Four → ℝ)
    (i : Three) (r s : Four) := ∑ j, q j*(Z i j r*Z i j s)

/-- In the ternary/five-output borderline case, some first-user centered
score has a nonzero matrix coefficient in the quadratic expansion, for every
choice of interaction K and every pair of interior input distributions. -/
theorem ternary_nonzero_second_moment (p q : Three → ℝ) (hp : IsPMF p) (hq : IsPMF q)
    (hp' : ∀ i, 0 < p i) (hq' : ∀ j, 0 < q j) {α : ℝ} (hα : 0 < α)
    (K : Matrix Four (Plane × Plane) ℝ) :
    ∃ u r s, (∑ i, p i*centered p i u *
      rowSecondMoment q (ternaryFeatures p q α K) i r s) ≠ 0 := by
  let Z := ternaryFeatures p q α K
  let F := Matrix.of fun (j : Three) l => Z none j l
  have hf := F.mulVecLin.finrank_range_add_finrank_ker
  have hl := F.rank_le_card_height
  change F.rank + _ = _ at hf
  norm_num [Three,Four,Plane,Module.finrank_pi] at hf hl
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℝ F.mulVecLin.ker by omega)
  have hnone (j : Three) : ∑ l, Z none j l*v.1 l = 0 := congrFun v.2 j
  by_contra! h
  have hconst (i r s) : rowSecondMoment q Z i r s = rowSecondMoment q Z none r s :=
    constant_of_centered_tests hp hp' _ (fun u => h u r s) i
  have he (i : Three) : (∑ j, q j*(∑ l, Z i j l*v.1 l)^2) =
      ∑ r, ∑ s, v.1 r*v.1 s*rowSecondMoment q Z i r s := by
    simp only [pow_two,rowSecondMoment,mul_sum,sum_mul]
    conv_rhs => enter [2,r]; rw [sum_comm]
    conv_rhs => rw [sum_comm]
    repeat' (apply sum_congr rfl; intro _ _)
    ring
  have hall (i j) : ∑ l, Z i j l * v.1 l = 0 := by
    have hh := he i
    simp_rw [hconst i] at hh
    rw [← he none] at hh
    simp only [hnone,zero_pow (by decide : 2 ≠ 0),mul_zero,Finset.sum_const_zero] at hh
    have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hq.nonneg j) (sq_nonneg _))).mp hh j (mem_univ j)
    have hz' := (mul_eq_zero.mp hz).resolve_left (hq' _).ne'
    exact sq_eq_zero_iff.mp hz'
  exact hv (Subtype.ext (projection_zero p q hp hq hα.ne' K v hall))

/-- The matrix witness in the ternary case gives a scalar projection with
nonvanishing second score; this polarization step permits a rank-one test
direction in the ambient output-coordinate chart. -/
theorem ternary_nonzero_projected_square (p q : Three → ℝ) (hp : IsPMF p) (hq : IsPMF q)
    (hp' : ∀ i, 0 < p i) (hq' : ∀ j, 0 < q j) {α : ℝ} (hα : 0 < α)
    (K : Matrix Four (Plane × Plane) ℝ) :
    ∃ (u : Plane) (v : Four → ℝ), (∑ i, p i*centered p i u *
      ∑ j, q j*(dotProduct (ternaryFeatures p q α K i j) v)^2) ≠ 0 := by
  classical
  obtain ⟨u,r,t,hu⟩ := ternary_nonzero_second_moment p q hp hq hp' hq' hα K
  let Z := ternaryFeatures p q α K
  let score (f : Three → Three → ℝ) := ∑ i, p i*centered p i u * ∑ j, q j*f i j
  have polar : 2*score (fun i j => Z i j r*Z i j t) =
      score (fun i j => (Z i j r + Z i j t)^2) -
        score (fun i j => (Z i j r)^2) - score (fun i j => (Z i j t)^2) := by
    simp only [score,mul_sum,← sum_sub_distrib]
    repeat' (apply sum_congr rfl; intro _ _)
    ring
  by_contra! h
  have h₁ := h u (Pi.single r 1)
  have h₂ := h u (Pi.single t 1)
  have h₃ := h u (Pi.single r 1 + Pi.single t 1)
  simp only [dotProduct_add,dotProduct_single_one] at h₁ h₂ h₃
  change score (fun i j => (Z i j r)^2) = 0 at h₁
  change score (fun i j => (Z i j t)^2) = 0 at h₂
  change score (fun i j => (Z i j r + Z i j t)^2) = 0 at h₃
  change score (fun i j => Z i j r * Z i j t) ≠ 0 at hu
  exact hu (by linarith only [polar,h₁,h₂,h₃])

open Filter Topology

/-- One output coordinate in the relative-entropy contrast along a line.
Channel probabilities are normalized by their positive value at the origin. -/
def logTerm (a b t : ℝ) := (1+t*a)*Real.log (1+t*b)

private theorem diff_affine (a t : ℝ) : HasDerivAt (fun x : ℝ => 1+x*a) a t := by
  simpa using ((hasDerivAt_id t).mul_const a).const_add 1

private theorem logTerm_contDiff (a b : ℝ) : ContDiffAt ℝ 2 (logTerm a b) 0 := by
  unfold logTerm
  fun_prop (disch := norm_num)

theorem logTerm_second (a b : ℝ) : iteratedDeriv 2 (logTerm a b) 0 = 2*a*b-b^2 := by
  let g := fun t : ℝ => a*Real.log (1+t*b) + (1+t*a)*(b/(1+t*b))
  have hn : ∀ᶠ t : ℝ in 𝓝 0, 1+t*b ≠ 0 :=
    (show ContinuousAt (fun t : ℝ => 1+t*b) 0 by fun_prop).eventually_ne (by norm_num)
  have hg : deriv (logTerm a b) =ᶠ[𝓝 0] g := by
    filter_upwards [hn] with t ht
    exact ((diff_affine a t).mul ((diff_affine b t).log ht)).deriv
  have h₀ : (1:ℝ)+0*b ≠ 0 := by simp
  have h := (((diff_affine b 0).log h₀).const_mul a).add
    ((diff_affine a 0).mul ((hasDerivAt_const 0 b).div (diff_affine b 0) h₀))
  rw [show (2:ℕ) = 1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,hg.deriv_eq]
  change deriv g 0 = _
  rw [show deriv g 0 = _ from h.deriv]
  simp
  ring

private def weightedLogTerm (α a b t : ℝ) :=
  logTerm a a t - (1-α)*logTerm a b t

private theorem weightedLogTerm_second (α a b : ℝ) :
    iteratedDeriv 2 (weightedLogTerm α a b) 0 =
      (a-(1-α)*b)^2 + α*(1-α)*b^2 := by
  unfold weightedLogTerm
  rw [iteratedDeriv_fun_sub (logTerm_contDiff a a)
    ((contDiffAt_const (c := 1-α)).mul (logTerm_contDiff a b)),
    iteratedDeriv_const_mul_field,logTerm_second,logTerm_second]
  ring

private theorem feature_projection_shift (p q : Three → ℝ) (α : ℝ)
    (K : Matrix Four (Plane × Plane) ℝ) (i j : Three) (v : Four → ℝ) :
    dotProduct (ternaryFeatures p q 1 K i j) v - (1-α)*dotProduct (effectSecond q j) v =
      dotProduct (ternaryFeatures p q α K i j) v := by
  simp only [dotProduct,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  simp only [ternaryFeatures]
  ring

/-- The two varied output coordinates have opposite perturbations around a
uniform reference. The other three normalized output coordinates stay equal
to one and contribute zero to the score. -/
def ternaryLineScore (p q : Three → ℝ) (α : ℝ) (K : Matrix Four (Plane × Plane) ℝ)
    (u : Plane) (v : Four → ℝ) (t : ℝ) : ℝ :=
  ∑ i, p i*centered p i u * ∑ j, q j*
    (let a := dotProduct (ternaryFeatures p q 1 K i j) v
     let b := dotProduct (effectSecond q j) v
     weightedLogTerm α a b t + weightedLogTerm α (-a) (-b) t)

private theorem weighted_contDiff (α a b : ℝ) : ContDiffAt ℝ 2 (weightedLogTerm α a b) 0 :=
  (logTerm_contDiff a a).sub (contDiffAt_const.mul (logTerm_contDiff a b))

private theorem weighted_second_sum {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (f : I → J → ℝ → ℝ)
    (hf : ∀ i j, ContDiffAt ℝ 2 (f i j) 0) :
    iteratedDeriv 2 (fun t => ∑ i, p i * ∑ j, q j*f i j t) 0 =
      ∑ i, p i * ∑ j, q j*iteratedDeriv 2 (f i j) 0 := by
  have hi (i) : ContDiffAt ℝ 2 (fun t => ∑ j, q j*f i j t) 0 :=
    ContDiffAt.sum fun j _ => contDiffAt_const.mul (hf i j)
  rw [iteratedDeriv_fun_sum (fun i _ => contDiffAt_const.mul (hi i))]
  simp_rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_sum
    (fun j _ => contDiffAt_const.mul (hf _ j)),iteratedDeriv_const_mul_field]

theorem ternaryLineScore_second (p q : Three → ℝ) (hp : IsPMF p) (α : ℝ)
    (K : Matrix Four (Plane × Plane) ℝ) (u : Plane) (v : Four → ℝ) :
    iteratedDeriv 2 (ternaryLineScore p q α K u v) 0 =
      2*∑ i, p i*centered p i u * ∑ j, q j*(dotProduct (ternaryFeatures p q α K i j) v)^2 := by
  let a := fun i j => dotProduct (ternaryFeatures p q 1 K i j) v
  let b := fun j => dotProduct (effectSecond q j) v
  let d := fun i j => dotProduct (ternaryFeatures p q α K i j) v
  let f := fun i j t => weightedLogTerm α (a i j) (b j) t + weightedLogTerm α (-a i j) (-b j) t
  have hrow i j : iteratedDeriv 2 (f i j) 0 =
      2*(d i j)^2 + (2*α*(1-α))*(b j)^2 := by
    change iteratedDeriv 2 (fun t => weightedLogTerm _ _ _ t + weightedLogTerm _ _ _ t) _ = _
    rw [iteratedDeriv_fun_add (weighted_contDiff _ _ _) (weighted_contDiff _ _ _),
      weightedLogTerm_second,weightedLogTerm_second]
    have hd : a i j - (1-α)*b j = d i j := feature_projection_shift p q α K i j v
    rw [← hd]; ring
  change iteratedDeriv 2 (fun t => ∑ i, p i*centered p i u * ∑ j, q j*f i j t) 0 = _
  rw [weighted_second_sum _ _ f (fun i j => (weighted_contDiff _ _ _).add (weighted_contDiff _ _ _))]
  simp_rw [hrow]
  have hsplit i : (∑ j, q j * (2*(d i j)^2 + (2*α*(1-α))*(b j)^2)) =
      2*(∑ j, q j*(d i j)^2) + (2*α*(1-α))*(∑ j, q j*(b j)^2) := by
    simp only [mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro j _ <;> ring
  simp_rw [hsplit]
  simp only [mul_add,sum_add_distrib,← sum_mul,centered_mean hp,zero_mul,add_zero]
  rw [mul_sum]
  apply sum_congr rfl; intro i _; ring

/-- For every triple (K,p,q) on the full-support ternary fiber there are
arbitrarily small perturbations where a first-user stationarity score is
nonzero. The scalar line may use singular output maps at its test points. -/
theorem ternary_nonstationary_near_origin (p q : Three → ℝ) (hp : IsPMF p) (hq : IsPMF q)
    (hp' : ∀ i, 0 < p i) (hq' : ∀ j, 0 < q j) {α : ℝ} (hα : 0 < α)
    (K : Matrix Four (Plane × Plane) ℝ) :
    ∃ (u : Plane) (v : Four → ℝ), ∃ᶠ t in 𝓝 0, ternaryLineScore p q α K u v t ≠ 0 := by
  obtain ⟨u,v,hv⟩ := ternary_nonzero_projected_square p q hp hq hp' hq' hα K
  refine ⟨u,v,?_⟩
  by_contra! h
  have he : ternaryLineScore p q α K u v =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := h
  have hh := he.iteratedDeriv_eq 2
  rw [ternaryLineScore_second p q hp] at hh
  simp only [iteratedDeriv_const,OfNat.ofNat_ne_zero,ite_false] at hh
  exact hv (by linarith only [hh])

/-- Free coordinates for the four output probabilities and the four by four
matrix of output directions in the ternary-input proof. -/
abbrev Fiber := (Four ⊕ (Four × Four)) → ℝ

def fiberRow (h : Fiber) (z : Four → ℝ) : Option Four → ℝ
  | some y => h (.inl y) + ∑ l, h (.inr (y,l))*z l
  | none => 1 - ∑ y, (h (.inl y) + ∑ l, h (.inr (y,l))*z l)

private theorem fiberRow_analytic (z : Four → ℝ) (y : Option Four) (h : Fiber) :
    AnalyticAt ℝ (fun t => fiberRow t z y) h := by
  have hf (r : Four) : AnalyticAt ℝ (fun t : Fiber => t (.inl r) + ∑ l, t (.inr (r,l))*z l) h :=
    (analytic_coordinate (.inl r) h).add (univ.analyticAt_fun_sum fun l _ =>
      (analytic_coordinate (.inr (r,l)) h).mul analyticAt_const)
  cases y with
  | some y => exact hf y
  | none => exact analyticAt_const.sub (univ.analyticAt_fun_sum (fun y _ => hf y))

private theorem fiberRow_affine (h k : Fiber) (a b : ℝ) (hab : a+b=1) (z : Four → ℝ)
    (y : Option Four) : fiberRow (a • h + b • k) z y = a*fiberRow h z y+b*fiberRow k z y := by
  have hs (r : Four) : fiberRow (a • h+b • k) z (some r) =
      a*fiberRow h z (some r)+b*fiberRow k z (some r) := by
    simp only [fiberRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
      mul_assoc,mul_add,mul_sum]
    ring
  cases y with
  | some y => exact hs y
  | none =>
    change 1-(∑ y, fiberRow (a • h+b • k) z (some y)) =
      a*(1-∑ y, fiberRow h z (some y))+b*(1-∑ y, fiberRow k z (some y))
    simp only [hs,sum_add_distrib,← mul_sum]
    linarith

private def origin : Fiber := Sum.elim (fun _ => 1/5) (fun _ => 0)

private theorem origin_row (z : Four → ℝ) (y : Option Four) : fiberRow origin z y = 1/5 := by
  cases y <;> norm_num [fiberRow,origin,Four,Plane,Fintype.card_sum]

abbrev RowLabels := Unit ⊕ (Three ⊕ Three × Three)

def rowFeature (p q : Three → ℝ) (K : Matrix Four (Plane × Plane) ℝ) :
    RowLabels → Four → ℝ :=
  Sum.elim (fun _ => 0) (Sum.elim (effectSecond q)
    (fun ij => ternaryFeatures p q 1 K ij.1 ij.2))

/-- The connected open domain includes singular output maps. -/
def fiberDomain (p q : Three → ℝ) (K : Matrix Four (Plane × Plane) ℝ) : Set Fiber :=
  {h | ∀ i y, 0 < fiberRow h (rowFeature p q K i) y}

private theorem domain_open (p q : Three → ℝ) (K : Matrix Four (Plane × Plane) ℝ) :
    IsOpen (fiberDomain p q K) := by
  rw [fiberDomain,show {h : Fiber | ∀ i y, 0 < fiberRow h (rowFeature p q K i) y} =
      ⋂ i, ⋂ y, {h : Fiber | 0 < fiberRow h (rowFeature p q K i) y} by ext; simp]
  exact isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun y =>
    isOpen_lt continuous_const (continuous_iff_continuousAt.2
      (fun h => (fiberRow_analytic _ y h).continuousAt))))

private theorem domain_connected (p q : Three → ℝ) (K : Matrix Four (Plane × Plane) ℝ) :
    IsConnected (fiberDomain p q K) := by
  have hcv : Convex ℝ (fiberDomain p q K) := by
    rintro h hh k hk a b ha hb hab i y
    rw [fiberRow_affine _ _ _ _ hab]
    rcases ha.eq_or_lt with rfl | ha
    · simp only [zero_add] at hab
      simpa [hab] using hk i y
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hh i y)) (mul_nonneg hb (hk i y).le)
  exact ⟨⟨origin,fun i y => by rw [origin_row]; norm_num⟩,hcv.isPreconnected⟩

def scalarScore (α x q b : ℝ) := x*(Real.log (x/q)-(1-α)*Real.log (b/q))

/-- The first-user stationarity score as a function of the twenty free
fiber coordinates. The three row arrays are the joint-input row, total
output law, and second-input row respectively. -/
def fiberScore (p q : Three → ℝ) (α : ℝ) (K : Matrix Four (Plane × Plane) ℝ)
    (u : Plane) (h : Fiber) : ℝ :=
  ∑ i, p i*centered p i u * ∑ j, q j * ∑ y,
    scalarScore α (fiberRow h (ternaryFeatures p q 1 K i j) y) (fiberRow h 0 y)
      (fiberRow h (effectSecond q j) y)

private theorem score_analytic (p q : Three → ℝ) (α : ℝ) (K : Matrix Four (Plane × Plane) ℝ)
    (u : Plane) (h : Fiber) (hh : h ∈ fiberDomain p q K) : AnalyticAt ℝ (fiberScore p q α K u) h := by
  let F := fun (i j : Three) (y : Option Four) (c : Fiber) =>
    scalarScore α (fiberRow c (ternaryFeatures p q 1 K i j) y) (fiberRow c 0 y)
      (fiberRow c (effectSecond q j) y)
  have hf (i j y) : AnalyticAt ℝ (F i j y) h := by
    have hw : 0 < fiberRow h (ternaryFeatures p q 1 K i j) y := hh (.inr (.inr (i,j))) y
    have ht : 0 < fiberRow h 0 y := hh (.inl ()) y
    have hb : 0 < fiberRow h (effectSecond q j) y := hh (.inr (.inl j)) y
    have logRatio (z : Four → ℝ) (hz : 0 < fiberRow h z y) :
        AnalyticAt ℝ (fun c : Fiber => Real.log (fiberRow c z y / fiberRow c 0 y)) h :=
      (analyticAt_log (div_pos hz ht)).comp (f := fun c : Fiber => fiberRow c z y / fiberRow c 0 y) (x := h)
        ((fiberRow_analytic z y h).div (fiberRow_analytic 0 y h) ht.ne')
    exact (fiberRow_analytic _ y h).mul
      ((logRatio _ hw).sub (analyticAt_const.mul (logRatio _ hb)))
  have hj (i j) : AnalyticAt ℝ (fun c : Fiber => q j * ∑ y, F i j y c) h :=
    analyticAt_const.mul (univ.analyticAt_fun_sum (fun y _ => hf i j y))
  have hi (i) : AnalyticAt ℝ (fun c : Fiber => p i*centered p i u * ∑ j, q j* ∑ y, F i j y c) h :=
    analyticAt_const.mul (univ.analyticAt_fun_sum (fun j _ => hj i j))
  exact univ.analyticAt_fun_sum (fun i _ => hi i)

private def variedOutput : Four := .inl 0

private def fiberLine (v : Four → ℝ) (t : ℝ) : Fiber := Sum.elim (fun _ => 1/5)
  (fun yl => if yl.1=variedOutput then t*v yl.2/5 else 0)

private theorem fiberLine_row (v z : Four → ℝ) (t : ℝ) :
    (∀ y : Four, fiberRow (fiberLine v t) z (some y) =
      1/5 + (if y=variedOutput then t*dotProduct z v/5 else 0)) ∧
    fiberRow (fiberLine v t) z none = 1/5 - t*dotProduct z v/5 := by
  have h (y : Four) : fiberRow (fiberLine v t) z (some y) =
      1/5 + (if y=variedOutput then t*dotProduct z v/5 else 0) := by
    by_cases e : y=variedOutput
    · simp only [fiberRow,fiberLine,Sum.elim_inl,Sum.elim_inr,e,ite_true,add_right_inj,
        dotProduct,mul_sum,sum_div]
      apply sum_congr rfl; intro l _; ring
    · simp [fiberRow,fiberLine,e]
  refine ⟨h,?_⟩
  change 1-(∑ y, fiberRow (fiberLine v t) z (some y)) = _
  simp only [h,sum_add_distrib,sum_const,card_univ,sum_ite_eq',mem_univ,ite_true]
  norm_num [Four,Plane,Fintype.card_sum]
  ring

private theorem scalar_on_line (α a b t : ℝ) :
    scalarScore α (1/5+t*a/5) (1/5) (1/5+t*b/5) = weightedLogTerm α a b t/5 := by
  unfold scalarScore weightedLogTerm logTerm
  rw [show (1/5+t*a/5)/(1/5) = 1+t*a by ring,
    show (1/5+t*b/5)/(1/5) = 1+t*b by ring]
  ring

theorem fiberScore_line (p q : Three → ℝ) (α : ℝ) (K : Matrix Four (Plane × Plane) ℝ)
    (u : Plane) (v : Four → ℝ) (t : ℝ) :
    fiberScore p q α K u (fiberLine v t) = ternaryLineScore p q α K u v t/5 := by
  have each (i j : Three) :
      (∑ y, scalarScore α (fiberRow (fiberLine v t) (ternaryFeatures p q 1 K i j) y)
        (fiberRow (fiberLine v t) 0 y) (fiberRow (fiberLine v t) (effectSecond q j) y)) =
      (let a := dotProduct (ternaryFeatures p q 1 K i j) v
       let b := dotProduct (effectSecond q j) v
       (weightedLogTerm α a b t + weightedLogTerm α (-a) (-b) t)/5) := by
    let z := ternaryFeatures p q 1 K i j
    let g := effectSecond q j
    let a := dotProduct z v
    let b := dotProduct g v
    have first (y : Four) :
        scalarScore α (fiberRow (fiberLine v t) z (some y)) (fiberRow (fiberLine v t) 0 (some y))
          (fiberRow (fiberLine v t) g (some y)) =
        if y=variedOutput then weightedLogTerm α a b t/5 else 0 := by
      rw [(fiberLine_row v z t).1,(fiberLine_row v 0 t).1,(fiberLine_row v g t).1]
      by_cases hy : y=variedOutput
      · simp only [hy,ite_true,zero_dotProduct,mul_zero,zero_div,add_zero]
        exact scalar_on_line α a b t
      · norm_num [hy,scalarScore]
    have last : scalarScore α (fiberRow (fiberLine v t) z none) (fiberRow (fiberLine v t) 0 none)
          (fiberRow (fiberLine v t) g none) = weightedLogTerm α (-a) (-b) t/5 := by
      rw [(fiberLine_row v z t).2,(fiberLine_row v 0 t).2,(fiberLine_row v g t).2]
      simpa only [mul_neg,neg_div,sub_eq_add_neg,zero_dotProduct,mul_zero,zero_div,neg_zero,add_zero]
        using scalar_on_line α (-a) (-b) t
    rw [Fintype.sum_option]
    change scalarScore α (fiberRow (fiberLine v t) z none) (fiberRow (fiberLine v t) 0 none)
        (fiberRow (fiberLine v t) g none) +
        (∑ y, scalarScore α (fiberRow (fiberLine v t) z (some y))
          (fiberRow (fiberLine v t) 0 (some y)) (fiberRow (fiberLine v t) g (some y))) =
       (weightedLogTerm α a b t + weightedLogTerm α (-a) (-b) t)/5
    simp only [first,last,sum_ite_eq',mem_univ,ite_true]
    ring
  simp only [fiberScore,each,ternaryLineScore,← mul_div_assoc,← sum_div]

/-- On every fixed ternary (K,p,q) fiber, the simultaneous stationarity
equations cut out a Lebesgue-null subset of the twenty real parameters. -/
theorem almostEvery_ternaryFiber_nonstationary (p q : Three → ℝ) (hp : IsPMF p) (hq : IsPMF q)
    (hp' : ∀ i, 0 < p i) (hq' : ∀ j, 0 < q j) {α : ℝ} (hα : 0 < α)
    (K : Matrix Four (Plane × Plane) ℝ) :
    ∀ᵐ h : Fiber ∂MeasureTheory.volume, h ∈ fiberDomain p q K →
      ∃ u, fiberScore p q α K u h ≠ 0 := by
  obtain ⟨u,v,hn⟩ := ternary_nonstationary_near_origin p q hp hq hp' hq' hα K
  have hcont : Continuous (fiberLine v) := by
    apply continuous_pi
    intro x
    cases x with
    | inl r => exact continuous_const
    | inr yl => by_cases e : yl.1=variedOutput <;> simp [fiberLine,e] <;> fun_prop
  have h0 : fiberLine v 0 = origin := by
    funext x
    cases x <;> simp [origin,fiberLine]
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), fiberLine v t ∈ fiberDomain p q K := by
    apply hcont.continuousAt.eventually
    apply (domain_open p q K).mem_nhds
    rw [h0]
    exact fun i y => by rw [origin_row]; norm_num
  obtain ⟨t,ht,htd⟩ := (hn.and_eventually hd).exists
  have hex : ∃ h ∈ fiberDomain p q K, fiberScore p q α K u h ≠ 0 :=
    ⟨fiberLine v t,htd,by rw [fiberScore_line]; exact div_ne_zero ht (by norm_num)⟩
  filter_upwards [Literature.mityaginOn _ (domain_open p q K) (domain_connected p q K)
    _ (score_analytic p q α K u) hex] with h hh
  exact fun hd => ⟨u,hh hd⟩

end
end DMMAC.Genericity