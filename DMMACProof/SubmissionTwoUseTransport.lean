import DMMACProof.SubmissionGenericity
import Mathlib.MeasureTheory.Constructions.Pi

/-! Relabeling finite input alphabets in Lebesgue row coordinates. -/
namespace DMMAC.Genericity.Relabel
open InfoTheory MeasureTheory Finset Matrix
open scoped BigOperators
noncomputable section

variable {A B X Z Y O : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Z]
  [Fintype Y] [Fintype O]

def pull (a : X ≃ A) (b : Z ≃ B) (x : Coordinates A B O) : Coordinates X Z O :=
  fun r => x ((a r.1.1,b r.1.2),r.2)

omit [Fintype A] [Fintype B] [Fintype X] [Fintype Z] in
theorem entry_pull (a : X ≃ A) (b : Z ≃ B) (x : Coordinates A B O)
    (ij : X × Z) (y : Option O) :
    entry (pull a b x) ij y = entry x (a ij.1,b ij.2) y := by cases y <;> rfl

omit [Fintype A] [Fintype B] [Fintype X] [Fintype Z] in
theorem valid_pull (a : X ≃ A) (b : Z ≃ B) {x : Coordinates A B O} (hx : valid x) :
    valid (pull a b x) := by
  intro ij y
  rw [entry_pull]
  exact hx _ y

theorem measurePreserving_pull (a : X ≃ A) (b : Z ≃ B) :
    MeasurePreserving (pull a b : Coordinates A B O → Coordinates X Z O) volume volume := by
  let e := (a.prodCongr b).prodCongr (Equiv.refl O)
  have he : (pull a b : Coordinates A B O → Coordinates X Z O) =
      MeasurableEquiv.piCongrLeft (fun _ : (X × Z) × O => ℝ) e.symm := by
    funext x r
    obtain ⟨s,rfl⟩ := e.symm.surjective r
    rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
    change x (e (e.symm s)) = _
    rw [e.apply_symm_apply]
  rw [he]
  exact volume_measurePreserving_piCongrLeft _ _

def channelPull [Nonempty A] [Nonempty B] [Nonempty X] [Nonempty Z] [Nonempty Y]
    (a : X ≃ A) (b : Z ≃ B) (W : Channel A B Y) : Channel X Z Y where
  transition r := W.transition (a r.1,b r.2)
  stochastic r := W.stochastic (a r.1,b r.2)

variable [Nonempty A] [Nonempty B] [Nonempty X] [Nonempty Z] [Nonempty Y]

theorem channel_pull_coordinates (a : X ≃ A) (b : Z ≃ B) {x : Coordinates A B O} (hx : valid x) :
    channel (pull a b x) (valid_pull a b hx) = channelPull a b (channel x hx) := by
  congr 1

theorem pmf {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    {p : J → ℝ} (h : IsPMF p) : IsPMF (p ∘ e) :=
  ⟨fun _ => h.nonneg _,(e.sum_comp _).trans h.sum_eq_one⟩

theorem output_first (a : X ≃ A) (b : Z ≃ B) (W : Channel A B Y) (q : B → ℝ)
    (i : X) (y : Y) : outputGivenFirst (channelPull a b W) (q ∘ b) i y = outputGivenFirst W q (a i) y :=
  b.sum_comp (fun j => q j*W.transition (a i,j) y)

theorem output_second (a : X ≃ A) (b : Z ≃ B) (W : Channel A B Y) (p : A → ℝ)
    (j : Z) (y : Y) : outputGivenSecond (channelPull a b W) (p ∘ a) j y = outputGivenSecond W p (b j) y :=
  a.sum_comp (fun i => p i*W.transition (i,b j) y)

theorem output (a : X ≃ A) (b : Z ≃ B) (W : Channel A B Y) (p : A → ℝ) (q : B → ℝ) :
    outputLaw (channelPull a b W) (p ∘ a) (q ∘ b) = outputLaw W p q := by
  funext y
  rw [← first_rows_average,← first_rows_average W]
  simp_rw [output_first]
  exact a.sum_comp (fun i => p i*outputGivenFirst W q i y)

theorem info (a : X ≃ A) (b : Z ≃ B) (W : Channel A B Y) (p : A → ℝ) (q : B → ℝ)
    (x : (X × Z) × Y) :
    infoDensity (channelPull a b W) (p ∘ a) (q ∘ b) x =
      infoDensity W p q ((a x.1.1,b x.1.2),x.2) := by
  simp only [infoDensity,output,output_second]
  rfl

theorem product_objective (a : X ≃ A) (b : Z ≃ B) (W : Channel A B Y) (α : ℝ)
    {p : A → ℝ} {q : B → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    productObjective (channelPull a b W) α (p ∘ a) (q ∘ b) = productObjective W α p q := by
  let W' := channelPull a b W
  let e := (a.prodCongr b).prodCongr (Equiv.refl Y)
  have H (i : Fin 2) : (∑ x, macJoint (p ∘ a) (q ∘ b) W'.transition x *
      infoDensity W' (p ∘ a) (q ∘ b) x i) =
      ∑ x, macJoint p q W.transition x * infoDensity W p q x i := by
    rw [← e.sum_comp (fun x => macJoint p q W.transition x * infoDensity W p q x i)]
    apply sum_congr rfl
    intro x _
    rw [show infoDensity W' (p ∘ a) (q ∘ b) x =
      infoDensity W p q ((a x.1.1,b x.1.2),x.2) from info a b W p q x]
    rfl
  unfold productObjective
  rw [← mean_infoDensity_zero W hp hq,← mean_infoDensity_one W hp hq,
    ← mean_infoDensity_zero W' (pmf a hp) (pmf b hq),← mean_infoDensity_one W' (pmf a hp) (pmf b hq),
    H 0,H 1]

private theorem eq_of_transition {W₁ W₂ : Channel A B Y}
    (h : W₁.transition = W₂.transition) : W₁ = W₂ := by
  cases W₁; cases W₂; cases h; rfl

theorem capacity (a : X ≃ A) (b : Z ≃ B) (W : Channel A B Y) (α : Set.Ioc (0:ℝ) 1) :
    weightedCapacity (channelPull a b W) α = weightedCapacity W α := by
  let W' := channelPull a b W
  have hW : channelPull a.symm b.symm W' = W := by
    have hh : (channelPull a.symm b.symm W').transition = W.transition := by
      funext x y
      simp [channelPull,W']
    exact eq_of_transition hh
  apply le_antisymm
  · obtain ⟨p,q,hp,hq,h⟩ := (weightedCapacity_isGreatest_product W' α).1
    rw [← h]
    have he := product_objective a.symm b.symm W' α hp hq
    rw [hW] at he
    exact he.symm.trans_le (productObjective_le_weightedCapacity W α (pmf a.symm hp) (pmf b.symm hq))
  · obtain ⟨p,q,hp,hq,h⟩ := (weightedCapacity_isGreatest_product W α).1
    rw [← h,← product_objective a b W α hp hq]
    exact productObjective_le_weightedCapacity W' α (pmf a hp) (pmf b hq)

theorem rank (a : X ≃ A) (b : Z ≃ B) (W : Channel A B Y) (p : A → ℝ) (q : B → ℝ) :
    outputRankCondition (channelPull a b W) (p ∘ a) (q ∘ b) ↔ outputRankCondition W p q := by
  have he : stackedOutput (channelPull a b W) (p ∘ a) (q ∘ b) =
      (stackedOutput W p q).submatrix (a.sumCongr b) (Equiv.refl Y) := by
    ext ij y
    cases ij with
    | inl i => exact output_first a b W q i y
    | inr j => exact output_second a b W p j y
  unfold outputRankCondition
  rw [he,Matrix.rank_submatrix,Fintype.card_congr a,Fintype.card_congr b]

private theorem paired_marginal {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    {p : J → ℝ} {j : J × J → ℝ} (h : HasTwoMarginals j p) :
    HasTwoMarginals (j ∘ (e.prodCongr e)) (p ∘ e) := by
  refine ⟨pmf (e.prodCongr e) h.pmf,fun i => ?_,fun i => ?_⟩
  · exact (e.sum_comp (fun a => j (e i,a))).trans (h.first _)
  · exact (e.sum_comp (fun a => j (a,e i))).trans (h.second _)

theorem two_output (a : X ≃ A) (b : Z ≃ B) (W : Channel A B Y)
    (j : A × A → ℝ) (k : B × B → ℝ) :
    twoUseOutput (channelPull a b W) (j ∘ (a.prodCongr a)) (k ∘ (b.prodCongr b)) =
      twoUseOutput W j k := by
  funext yz
  let F (r : A × A) := InfoTheory.expect k (fun s =>
    W.transition (r.1,s.1) yz.1 * W.transition (r.2,s.2) yz.2)
  have he (r : X × X) : InfoTheory.expect (k ∘ (b.prodCongr b)) (fun s =>
      (channelPull a b W).transition (r.1,s.1) yz.1 * (channelPull a b W).transition (r.2,s.2) yz.2) =
      F ((a.prodCongr a) r) :=
    (b.prodCongr b).sum_comp (fun s => (W.transition (a r.1,s.1) yz.1 *
      W.transition (a r.2,s.2) yz.2)*k s)
  unfold twoUseOutput
  simp_rw [he]
  exact (a.prodCongr a).sum_comp (fun r => F r*j r)

theorem twoUse_of_pull (a : X ≃ A) (b : Z ≃ B) (W : Channel A B Y)
    {p : A → ℝ} {q : B → ℝ} (h : twoUseCondition (channelPull a b W) (p ∘ a) (q ∘ b)) :
    twoUseCondition W p q := by
  intro j k hj hk ho
  have h' := h _ _ (paired_marginal a hj) (paired_marginal b hk)
    (by rw [two_output,output,ho])
  constructor
  · funext ij
    obtain ⟨v,rfl⟩ := (a.prodCongr a).surjective ij
    exact congrFun h'.1 v
  · funext ij
    obtain ⟨v,rfl⟩ := (b.prodCongr b).surjective ij
    exact congrFun h'.2 v

end
end DMMAC.Genericity.Relabel