import DMMACProof.Pentagon

/-! Section II-B: the corner of the pentagon for a fixed finite time-sharing law. -/

namespace DMMAC

open InfoTheory Finset
open scoped BigOperators

section Disintegration

variable {ι Ω A B : Type*} [Fintype ι] [Fintype Ω] [Fintype A] [Fintype B]
variable {q : ι → ℝ} {k : ι → Ω → ℝ}

omit [Fintype A] in
/-- Keeping the label and mapping the observation pushes each conditional law forward. -/
private theorem dist_label_pair (q : ι → ℝ) (k : ι → Ω → ℝ) (f : Ω → A) :
    dist (jointOf q k) (pair Prod.fst (f ∘ Prod.snd)) = jointOf q (fun i => dist (k i) f) := by
  classical
  funext z
  rcases z with ⟨j, a⟩
  simp only [InfoTheory.dist, Fintype.sum_prod_type, pair_apply, Function.comp_apply, Prod.mk.injEq, jointOf]
  calc
    (∑ i, ∑ w, if i = j ∧ f w = a then q i * k i w else 0) =
        ∑ i, if i = j then q i * (∑ w, if f w = a then k i w else 0) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hij : i = j <;> simp [hij, mul_sum, mul_ite]
    _ = _ := by simp

private theorem condEntropy_mixture (q : ι → ℝ) (hk : IsChannel k) (f : Ω → A) :
    condEntropy (jointOf q k) (f ∘ Prod.snd) Prod.fst = ∑ i, q i * entropyRV (k i) f := by
  rw [condEntropy, dist_jointOf_fst hk]
  apply sum_congr rfl
  intro i _
  by_cases h : q i = 0
  · simp [h]
  · congr 1
    unfold condEntropyAt entropyRV
    congr 1
    funext a
    simp [condDist, dist_label_pair, dist_jointOf_fst hk, jointOf, h]

/-- Conditional mutual information given U is the average of the ordinary
mutual informations evaluated at each U, including zero-mass labels. -/
theorem condMutualInfo_mixture (hq : IsPMF q) (hk : IsChannel k) (f : Ω → A) (g : Ω → B) :
    condMutualInfo (jointOf q k) (f ∘ Prod.snd) (g ∘ Prod.snd) Prod.fst =
      ∑ i, q i * mutualInfo (k i) f g := by
  rw [condMutualInfo_eq_add_sub (jointOf_isPMF hq hk)]
  change condEntropy _ (f ∘ Prod.snd) _ + condEntropy _ (g ∘ Prod.snd) _ -
    condEntropy _ (pair f g ∘ Prod.snd) _ = _
  rw [condEntropy_mixture q hk, condEntropy_mixture q hk, condEntropy_mixture q hk,
    ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mutualInfo_eq_add_sub (hk i)]
  ring

/-- After conditioning also on an observation, keep that same observation
in the conditional information of every component. This gives the averaged
interpretation used for both of the individual-rate bounds (4) and (5). -/
theorem condMutualInfo_mixture_given {C : Type*} [Fintype C]
    (hq : IsPMF q) (hk : IsChannel k) (f : Ω → A) (g : Ω → B) (h : Ω → C) :
    condMutualInfo (jointOf q k) (f ∘ Prod.snd) (g ∘ Prod.snd) (pair (h ∘ Prod.snd) Prod.fst) =
      ∑ i, q i * condMutualInfo (k i) f g h := by
  have hμ := jointOf_isPMF hq hk
  have hchain := chain_rule_condMutualInfo hμ (g ∘ Prod.snd) (f ∘ Prod.snd) (h ∘ Prod.snd) Prod.fst
  rw [condMutualInfo_comm hμ (g ∘ Prod.snd) (f ∘ Prod.snd)] at hchain
  have hpair : condMutualInfo (jointOf q k) (g ∘ Prod.snd) (pair (f ∘ Prod.snd) (h ∘ Prod.snd)) Prod.fst =
      ∑ i, q i * mutualInfo (k i) g (pair f h) := condMutualInfo_mixture hq hk g (pair f h)
  rw [hpair, condMutualInfo_mixture hq hk g h] at hchain
  have he : ∑ i, q i * mutualInfo (k i) g (pair f h) =
      (∑ i, q i * mutualInfo (k i) g h) + ∑ i, q i * condMutualInfo (k i) f g h := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [chain_rule_mutualInfo₂ (hk i), condMutualInfo_comm (hk i) g f h, mul_add]
  linarith

end Disintegration

variable {X₁ X₂ Y U : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y] [Fintype U]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The first-rate corner when each u has its own product input law. -/
noncomputable def timeSharingCorner (W : Channel X₁ X₂ Y) (q : U → ℝ)
    (a : U → X₁ → ℝ) (b : U → X₂ → ℝ) : ℝ × ℝ :=
  (∑ u, q u * (productCorner W (a u) (b u)).1, ∑ u, q u * (productCorner W (a u) (b u)).2)

/-- The first and sum constraints are attained simultaneously for the mixture. -/
theorem timeSharingCorner_constraints (W : Channel X₁ X₂ Y) {q : U → ℝ}
    {a : U → X₁ → ℝ} {b : U → X₂ → ℝ}
    (hq : IsPMF q) (ha : ∀ u, IsPMF (a u)) (hb : ∀ u, IsPMF (b u)) :
    let R := timeSharingCorner W q a b
    0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.1 = ∑ u, q u * macInfo₁ (a u) (b u) W.transition ∧
    R.2 ≤ ∑ u, q u * macInfo₂ (a u) (b u) W.transition ∧
    R.1 + R.2 = ∑ u, q u * macInfo₁₂ (a u) (b u) W.transition := by
  have hmem (u : U) := productCorner_mem W (ha u) (hb u)
  refine ⟨sum_nonneg (fun u _ => mul_nonneg (hq.nonneg u) (hmem u).1),
    sum_nonneg (fun u _ => mul_nonneg (hq.nonneg u) (hmem u).2.1), rfl,
    sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hmem u).2.2.2.1 (hq.nonneg u)), ?_⟩
  dsimp [timeSharingCorner, productCorner]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun u _ => by ring

/-- Equality in the weighted upper bound of equation (8), with the same U. -/
theorem weightedRate_timeSharingCorner (W : Channel X₁ X₂ Y) (α : ℝ)
    (q : U → ℝ) (a : U → X₁ → ℝ) (b : U → X₂ → ℝ) :
    weightedRate α (timeSharingCorner W q a b) = ∑ u, q u * productObjective W α (a u) (b u) := by
  unfold weightedRate timeSharingCorner productCorner productObjective
  dsimp
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by ring

/-- Both coordinates of the corner expressed as conditional mutual information
under the single joint law of (U,X₁,X₂,Y). -/
theorem timeSharingCorner_eq_conditional (W : Channel X₁ X₂ Y) {q : U → ℝ}
    {a : U → X₁ → ℝ} {b : U → X₂ → ℝ}
    (hq : IsPMF q) (ha : ∀ u, IsPMF (a u)) (hb : ∀ u, IsPMF (b u)) :
    let μ := jointOf q (fun u => macJoint (a u) (b u) W.transition)
    let x₁ := fun z : U × ((X₁ × X₂) × Y) => z.2.1.1
    let x₂ := fun z : U × ((X₁ × X₂) × Y) => z.2.1.2
    let y := fun z : U × ((X₁ × X₂) × Y) => z.2.2
    timeSharingCorner W q a b =
      (condMutualInfo μ x₁ y (pair x₂ Prod.fst), condMutualInfo μ x₂ y Prod.fst) := by
  let k := fun u => macJoint (a u) (b u) W.transition
  have hk : IsChannel k := fun u => macJoint_isPMF (ha u) (hb u) W.stochastic
  dsimp only
  let x₁ := fun z : U × ((X₁ × X₂) × Y) => z.2.1.1
  let x₂ := fun z : U × ((X₁ × X₂) × Y) => z.2.1.2
  let y := fun z : U × ((X₁ × X₂) × Y) => z.2.2
  let μ := jointOf q k
  let R := timeSharingCorner W q a b
  have h₁ : R.1 = condMutualInfo μ x₁ y (pair x₂ Prod.fst) :=
    (condMutualInfo_mixture_given hq hk (fun z : (X₁ × X₂) × Y => z.1.1)
      Prod.snd (fun z => z.1.2)).symm
  have h₂ : R.2 = condMutualInfo μ x₂ y Prod.fst := by
    calc
      R.2 = ∑ u, q u * mutualInfo (k u) (fun z => z.1.2) Prod.snd := by
        apply sum_congr rfl
        intro u _
        rw [productCorner_snd_eq_mutualInfo W (ha u) (hb u)]
      _ = _ := (condMutualInfo_mixture hq hk (fun z : (X₁ × X₂) × Y => z.1.2) Prod.snd).symm
  exact Prod.ext h₁ h₂

end DMMAC
