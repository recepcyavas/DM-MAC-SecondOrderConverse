import DMMACProof.ConverseChannel
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Linear algebra of the one-use condition in the genericity remark. -/
namespace DMMAC.Genericity
open InfoTheory Matrix Finset
open scoped BigOperators
noncomputable section
variable {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
  [Nonempty A] [Nonempty B] [Nonempty Y]

theorem outputRank_upper (W : Channel A B Y) {p : A → ℝ} (hp : IsPMF p) (q : B → ℝ) :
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
theorem outputRank_of_tangent_injective (W : Channel A B Y) {p : A → ℝ} (hp : IsPMF p) (q : B → ℝ)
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
theorem outputRank_of_jointRank (W : Channel A B Y) {p : A → ℝ} {q : B → ℝ}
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

end
end DMMAC.Genericity

