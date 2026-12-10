import DMMACProof.SubmissionTwoUseTransport

/-! Relabeling the free output coordinates fixes the omitted output symbol. -/
namespace DMMAC.Genericity.Relabel
open InfoTheory MeasureTheory Matrix Finset
noncomputable section

variable {A B O P Y Z : Type*} [Fintype A] [Fintype B] [Fintype O] [Fintype P]
  [Fintype Y] [Fintype Z]

def pullOutput (c : P ≃ O) (x : Coordinates A B O) : Coordinates A B P :=
  fun r => x (r.1,c r.2)

omit [Fintype A] [Fintype B] in
theorem entry_pullOutput (c : P ≃ O) (x : Coordinates A B O) (ij : A × B) (y : Option P) :
    entry (pullOutput c x) ij y = entry x ij (c.optionCongr y) := by
  cases y with
  | some j => rfl
  | none =>
    change 1-(∑ j, x (ij,c j)) = 1-∑ o, x (ij,o)
    rw [c.sum_comp (fun o => x (ij,o))]

omit [Fintype A] [Fintype B] in
theorem valid_pullOutput (c : P ≃ O) {x : Coordinates A B O} (hx : valid x) :
    valid (pullOutput c x) := by
  intro ij y; rw [entry_pullOutput]; exact hx _ _

theorem measurePreserving_pullOutput (c : P ≃ O) :
    MeasurePreserving (pullOutput c : Coordinates A B O → Coordinates A B P) volume volume := by
  let e := (Equiv.refl (A×B)).prodCongr c
  have he : (pullOutput c : Coordinates A B O → Coordinates A B P) =
      MeasurableEquiv.piCongrLeft (fun _ : (A × B) × P => ℝ) e.symm := by
    funext x r
    obtain ⟨s,rfl⟩ := e.symm.surjective r
    rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_apply]
    change x (e (e.symm s)) = _
    rw [e.apply_symm_apply]
  rw [he]
  exact volume_measurePreserving_piCongrLeft _ _

variable [Nonempty A] [Nonempty B] [Nonempty Y] [Nonempty Z]

def channelPullOutput (c : Z ≃ Y) (W : Channel A B Y) : Channel A B Z where
  transition ij y := W.transition ij (c y)
  stochastic ij := pmf c (W.stochastic ij)

theorem channel_pullOutput_coordinates (c : P ≃ O) {x : Coordinates A B O} (hx : valid x) :
    channel (pullOutput c x) (valid_pullOutput c hx) = channelPullOutput c.optionCongr (channel x hx) := by
  have h (i : A × B) : entry (pullOutput c x) i = entry x i ∘ c.optionCongr :=
    funext (entry_pullOutput c x i)
  change (⟨entry (pullOutput c x),_⟩ : Channel A B (Option P)) = ⟨_,_⟩
  congr 1
  exact funext h

theorem product_objective_output (c : Z ≃ Y) (W : Channel A B Y) (α : ℝ)
    {p : A → ℝ} {q : B → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    productObjective (channelPullOutput c W) α p q = productObjective W α p q := by
  let V := channelPullOutput c W
  let e := (Equiv.refl (A×B)).prodCongr c
  have h (i : Fin 2) : (∑ x, macJoint p q V.transition x * infoDensity V p q x i) =
      ∑ x, macJoint p q W.transition x * infoDensity W p q x i :=
    e.sum_comp (fun x => macJoint p q W.transition x * infoDensity W p q x i)
  unfold productObjective
  rw [← mean_infoDensity_zero W hp hq,← mean_infoDensity_one W hp hq,
    ← mean_infoDensity_zero V hp hq,← mean_infoDensity_one V hp hq,h 0,h 1]

theorem capacity_output (c : Z ≃ Y) (W : Channel A B Y) (α : Set.Ioc (0:ℝ) 1) :
    weightedCapacity (channelPullOutput c W) α = weightedCapacity W α := by
  let V := channelPullOutput c W
  apply le_antisymm
  · obtain ⟨p,q,hp,hq,h⟩ := (weightedCapacity_isGreatest_product V α).1
    rw [← h,product_objective_output c W α hp hq]
    exact productObjective_le_weightedCapacity W α hp hq
  · obtain ⟨p,q,hp,hq,h⟩ := (weightedCapacity_isGreatest_product W α).1
    rw [← h,← product_objective_output c W α hp hq]
    exact productObjective_le_weightedCapacity V α hp hq

theorem rank_output (c : Z ≃ Y) (W : Channel A B Y) (p : A → ℝ) (q : B → ℝ) :
    outputRankCondition (channelPullOutput c W) p q ↔ outputRankCondition W p q := by
  have he : stackedOutput (channelPullOutput c W) p q =
      (stackedOutput W p q).submatrix (Equiv.refl _) c := by
    ext ij y
    cases ij <;> rfl
  simp only [outputRankCondition,he,Matrix.rank_submatrix]

theorem twoUse_of_pullOutput (c : Z ≃ Y) (W : Channel A B Y) {p : A → ℝ} {q : B → ℝ}
    (h : twoUseCondition (channelPullOutput c W) p q) : twoUseCondition W p q := by
  intro j k hj hk ho
  apply h _ _ hj hk
  funext yz
  exact congrFun ho (c yz.1,c yz.2)

end
end DMMAC.Genericity.Relabel