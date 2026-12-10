import DMMACProof.ConverseChannel
import Mathlib.LinearAlgebra.Matrix.Rank

/-! One-use rank and two-use identifiability for a finite MAC with full joint row rank. -/
namespace DMMAC.JointRank
open InfoTheory Matrix Finset
open scoped BigOperators
noncomputable section
variable {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
  [Nonempty A] [Nonempty B] [Nonempty Y]

private theorem outputRank_upper (W : Channel A B Y) {p : A → ℝ} (hp : IsPMF p) (q : B → ℝ) :
    (stackedOutput W p q).rank ≤ Fintype.card A + Fintype.card B - 1 := by
  let M := stackedOutput W p q
  have hker : 0 < Module.finrank ℝ M.transpose.mulVecLin.ker := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨Sum.elim p (-q),stackedOutput_rowRelation W p q⟩,?_⟩
    intro he
    have hz : p = 0 := funext fun a => congrFun (congrArg Subtype.val he) (.inl a)
    have := hp.sum_eq_one
    simp [hz] at this
  have h := M.transpose.mulVecLin.finrank_range_add_finrank_ker
  change M.transpose.rank + _ = _ at h
  rw [Matrix.rank_transpose,Module.finrank_pi,Fintype.card_sum] at h
  change M.rank ≤ _
  omega

/-- A one-dimensional row relation characterizes (29). The two marginal
directions may be normalized by setting their first component sum to zero. -/
private theorem outputRank_of_tangent_injective (W : Channel A B Y) {p : A → ℝ} (hp : IsPMF p) (q : B → ℝ)
    (h : ∀ (u : A → ℝ) (v : B → ℝ), ∑ i, u i = 0 →
      (stackedOutput W p q).transpose.mulVecLin (Sum.elim u v) = 0 → u = 0 ∧ v = 0) :
    outputRankCondition W p q := by
  let M := stackedOutput W p q
  let R : A ⊕ B → ℝ := Sum.elim p (-q)
  have hR : R ∈ M.transpose.mulVecLin.ker := stackedOutput_rowRelation W p q
  have hk : M.transpose.mulVecLin.ker ≤ Submodule.span ℝ {R} := by
    intro z hz
    let c := ∑ i, z (.inl i)
    let u (i : A) := z (.inl i) - c*p i
    let v (j : B) := z (.inr j) + c*q j
    have he : Sum.elim u v = z - c • R := by
      funext i
      cases i <;> simp [R,u,v]
    have hzero : M.transpose.mulVecLin (Sum.elim u v) = 0 := by
      rw [he,map_sub,map_smul,LinearMap.mem_ker.mp hz,LinearMap.mem_ker.mp hR,smul_zero,sub_zero]
    obtain ⟨hu,hv⟩ := h u v (by simp [u,sum_sub_distrib,← mul_sum,hp.sum_eq_one,c]) hzero
    refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
    funext i
    cases i with
    | inl a =>
      have := congrFun hu a
      change z (.inl a) - c*p a = 0 at this
      change c*p a = _
      linarith
    | inr b =>
      have := congrFun hv b
      change z (.inr b) + c*q b = 0 at this
      change c*(-q b) = _
      linarith
  have hspan : Module.finrank ℝ (Submodule.span ℝ {R}) ≤ 1 := by
    classical
    simpa using (finrank_span_le_card (R := ℝ) ({R} : Set (A ⊕ B → ℝ)))
  have hdim := (Submodule.finrank_mono hk).trans hspan
  have hsum := M.transpose.mulVecLin.finrank_range_add_finrank_ker
  change M.transpose.rank + _ = _ at hsum
  rw [Matrix.rank_transpose,Module.finrank_pi,Fintype.card_sum] at hsum
  have hle := outputRank_upper W hp q
  change M.rank ≤ _ at hle
  change M.rank = _
  omega

/-- A channel that distinguishes all signed joint input laws satisfies (29)
simultaneously for every product input, including boundary input laws. -/
theorem outputRank (W : Channel A B Y) {p : A → ℝ} {q : B → ℝ}
    (hp : IsPMF p) (hq : IsPMF q)
    (hfull : Matrix.rank W.transition = Fintype.card (A × B)) :
    outputRankCondition W p q := by
  classical
  let T : Matrix (A × B) Y ℝ := W.transition
  have hn := T.transpose.mulVecLin.finrank_range_add_finrank_ker
  change T.transpose.rank + _ = _ at hn
  rw [Matrix.rank_transpose,Module.finrank_pi] at hn
  have hf : T.rank = Fintype.card (A × B) := hfull
  have hker : T.transpose.mulVecLin.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  apply outputRank_of_tangent_injective W hp q
  intro u v hu huv
  let s (i : A × B) := u i.1 * q i.2 + p i.1 * v i.2
  have hTs : T.transpose.mulVecLin s = 0 := by
    funext y
    have h := congrFun huv y
    rw [stackedOutput_apply] at h
    change ∑ i, W.transition i y*s i = 0
    change (∑ a, u a * ∑ b, q b * W.transition (a,b) y) +
      ∑ b, v b * ∑ a, p a * W.transition (a,b) y = 0 at h
    rw [Fintype.sum_prod_type]
    simp only [s,mul_add,sum_add_distrib]
    simp only [mul_sum] at h
    rw [sum_comm (f := fun a b => W.transition (a,b) y * (p a * v b))]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h
  have hmem := LinearMap.mem_ker.mpr hTs
  rw [hker] at hmem
  have hs : s = 0 := hmem
  have hv : v = 0 := by
    funext b
    have h := congrArg (fun f : A × B → ℝ => ∑ a, f (a,b)) hs
    simpa [s,sum_add_distrib,← sum_mul,hu,hp.sum_eq_one] using h
  refine ⟨?_,hv⟩
  funext a
  have h := congrArg (fun f : A × B → ℝ => ∑ b, f (a,b)) hs
  simpa [s,hv,← mul_sum,hq.sum_eq_one] using h

private def jointPair (j : A × A → ℝ) (k : B × B → ℝ) : Matrix (A × B) (A × B) ℝ :=
  Matrix.of fun x z => j (x.1,z.1) * k (x.2,z.2)

private theorem twoUse_joint_matrix (W : Channel A B Y) (j : A × A → ℝ) (k : B × B → ℝ) :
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
theorem twoUse (W : Channel A B Y)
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
end DMMAC.JointRank


