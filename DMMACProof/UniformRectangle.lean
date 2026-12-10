import DMMACProof.DivergenceBound

/-! Uniform estimates over all choices of the attaining codes and retained
rectangles. These choices can be made independently at each blocklength. -/
namespace DMMAC
open Filter Topology InfoTheory
open scoped BigOperators
noncomputable section

/-- If admissible experiments at different blocklengths can be spliced, a
monotone eventual bound for every sequence has a common constant and cutoff.
At each k, choose an experiment failing the largest integer threshold up to k. -/
private theorem uniform_of_splice {D : Type*} (P : D → ℕ → ℝ → Prop)
    (mono : ∀ d k a b, a ≤ b → P d k a → P d k b)
    (splice : ∀ f : ℕ → D, ∃ d, ∀ k B, P d k B ↔ P (f k) k B)
    (bounds : ∀ d, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, P d k B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ d, P d k C := by
  classical
  by_cases hD : Nonempty D
  · let bad := fun k (j : ℕ) => ∃ d, ¬ P d k (j:ℝ)
    let m := fun k => Nat.findGreatest (bad k) k
    let f := fun k => if h : bad k (m k) then Classical.choose h else Classical.choice hD
    have hf (k : ℕ) (h : bad k (m k)) : ¬ P (f k) k (m k : ℝ) := by
      simp only [f, dite_eq_left h]
      exact Classical.choose_spec h
    obtain ⟨d,hd⟩ := splice f
    obtain ⟨B,_,hB⟩ := bounds d
    obtain ⟨j,hj⟩ := exists_nat_ge B
    refine ⟨j, Nat.cast_nonneg j, ?_⟩
    filter_upwards [hB,eventually_ge_atTop j] with k h kge
    intro d'
    by_contra hbad
    have hb : bad k j := ⟨d',hbad⟩
    have hm : j ≤ m k := Nat.le_findGreatest (P := bad k) kge hb
    have hbad' : bad k (m k) := Nat.findGreatest_spec (P := bad k) kge hb
    exact hf k hbad' (mono (f k) k B _ (hj.trans (by exact_mod_cast hm)) ((hd k B).mp h))
  · exact ⟨0, le_rfl, Eventually.of_forall (fun _ d => (hD ⟨d⟩).elim)⟩

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
variable {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

abbrev RectangleExperiment (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1) (α : Set.Ioc (0:ℝ) 1) :=
  (c : OptimalCodeSequence W ε α) × RectangleSequence c

/-- Take the kth code and the kth rectangle from the kth experiment. -/
def spliceRectangles (f : ℕ → RectangleExperiment W ε α) : RectangleExperiment W ε α :=
  ⟨{ m₁ := fun k => (f k).1.m₁ k
     m₂ := fun k => (f k).1.m₂ k
     code := fun k => (f k).1.code k
     admissible := fun k => (f k).1.admissible k
     attains := fun k => (f k).1.attains k },
    fun k => (f k).2 k⟩

/-- Transfer an estimate for fixed rectangle sequences to all rectangle choices
when the estimate at k only uses the selected code and rectangle at k. -/
theorem uniform_rectangle_bound (P : RectangleExperiment W ε α → ℕ → ℝ → Prop)
    (mono : ∀ d k a b, a ≤ b → P d k a → P d k b)
    (locality : ∀ (f : ℕ → RectangleExperiment W ε α) k B,
      P (spliceRectangles f) k B ↔ P (f k) k B)
    (bounds : ∀ d, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, P d k B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ c (r : RectangleSequence c), P ⟨c,r⟩ k C := by
  obtain ⟨C,hC,h⟩ := uniform_of_splice P mono (fun f => ⟨spliceRectangles f,locality f⟩) bounds
  exact ⟨C,hC,h.mono (fun _ hk c r => hk ⟨c,r⟩)⟩

/-- The constant in the divergence-plus-deficit bound of Lemma 2 is uniform
over attaining codes, choices of rectangles, and sufficiently large n. -/
theorem uniform_divergence_and_deficit
    (hW : ∀ x y, 0 < W.transition x y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hs : IsUniqueProductMaximizer W α p₁ p₂) (hg : positiveGap W p₁ p₂)
    (inner : ScarlettLocalInnerBound W ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop, ∀ (c : OptimalCodeSequence W ε α) (r : RectangleSequence c),
      rectOutputDivergence W (c.code k) (r k).first (r k).second +
        rectDeficit W α (c.code k) (r k).first (r k).second ≤ K * rectDelta (k+1) := by
  let P := fun (e : RectangleExperiment W ε α) (k : ℕ) (K : ℝ) =>
    rectOutputDivergence W (e.1.code k) (e.2 k).first (e.2 k).second +
      rectDeficit W α (e.1.code k) (e.2 k).first (e.2 k).second ≤ K * rectDelta (k+1)
  apply uniform_rectangle_bound P _ (fun _ _ _ => Iff.rfl)
    (fun e => rectangle_divergence_and_deficit_le e.1 e.2 hW hs hg inner)
  intro d k a b hab h
  exact h.trans (mul_le_mul_of_nonneg_right hab (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))

/-- Uniform in the code and rectangle at each fixed positive radius in Lemma 2. -/
theorem uniform_bad_positions
    (hW : ∀ x y, 0 < W.transition x y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hs : IsUniqueProductMaximizer W α p₁ p₂) (hg : positiveGap W p₁ p₂)
    (inner : ScarlettLocalInnerBound W ε) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k in atTop, ∀ (c : OptimalCodeSequence W ε α) (r : RectangleSequence c),
      ((badPositions p₁ p₂ (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card : ℝ) ≤ K * rectDelta (k+1) := by
  obtain ⟨K,hK,hu⟩ := uniform_divergence_and_deficit hW hs hg inner
  obtain ⟨J,hJ,hcount⟩ := badPosition_count_le_deficit W α hs hρ
  refine ⟨J*K,mul_nonneg hJ hK,?_⟩
  filter_upwards [hu] with k hk
  intro c r
  let A := (r k).first
  let B := (r k).second
  have hA := (r k).first_nonempty
  have hB := (r k).second_nonempty
  have hD := rectOutputDivergence_nonneg W (c.code k) A B hA hB hW
    ((sub_pos.mpr ε.2.2).trans_le (r k).success_ge)
  have hdef : rectDeficit W α (c.code k) A B ≤ K*rectDelta (k+1) :=
    (le_add_of_nonneg_left hD).trans (hk c r)
  calc
    _ ≤ J * rectDeficit W α (c.code k) A B := hcount (k+1) _ _
      (rectInput₁_isPMF (c.code k) A hA) (rectInput₂_isPMF (c.code k) B hB)
    _ ≤ J * (K * rectDelta (k+1)) := mul_le_mul_of_nonneg_left hdef hJ
    _ = _ := (mul_assoc ..).symm

end
end DMMAC
