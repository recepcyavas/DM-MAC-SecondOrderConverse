import DMMACProof.SubmissionGenericUniqueGradient

/-! A measurable maximizing law on a fixed support rectangle. -/
namespace DMMAC.Literature
/-- Aliprantis and Border, *Infinite Dimensional Analysis*, third edition,
Theorem 18.19 (Measurable Maximum Theorem). Also stated as Proposition 4.2
of arXiv:0904.4143. Here the feasible correspondence is the fixed space K,
which is nonempty, compact and weakly measurable. -/
axiom measurableMaximumCompact {S K : Type*} [MeasurableSpace S]
    [MetricSpace K] [SecondCountableTopology K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] (f : S → K → ℝ)
    (hS : ∀ k, Measurable (fun s => f s k)) (hK : ∀ s, Continuous (f s)) :
    ∃ g : S → K, Measurable g ∧ ∀ s k, f s k ≤ f s (g s)
end DMMAC.Literature

namespace DMMAC.Genericity
open InfoTheory MeasureTheory
open Finset hiding expect
open Classical
noncomputable section
variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O] [Nonempty A] [Nonempty B]

abbrev ProbPairs (A B : Type*) [Fintype A] [Fintype B] :=
  {p : (A → ℝ) × (B → ℝ) // IsPMF p.1 ∧ IsPMF p.2}

omit [Nonempty A] [Nonempty B] in
private theorem continuous_extendedObjective (α : ℝ) :
    Continuous (fun z : Coordinates A B O × ProbPairs A B =>
      extendedObjective z.1 α z.2.1.1 z.2.1.2) := by
  let S := Coordinates A B O × ProbPairs A B
  have hp : Continuous (fun z : S => z.2.1.1) := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hq : Continuous (fun z : S => z.2.1.2) := continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have hE (r : A × B) (y : Option O) : Continuous (fun z : S => entry z.1 r y) := by
    dsimp only [S]
    cases y <;> unfold entry <;> fun_prop
  have hp' (i : A) := (continuous_apply i).comp hp
  have hq' (j : B) := (continuous_apply j).comp hq
  have hprod (r : A × B) : Continuous (fun z : S => prodDist z.2.1.1 z.2.1.2 r) :=
    (hp' r.1).mul (hq' r.2)
  have hout : Continuous (fun z : S => rowMixture z.1 (prodDist z.2.1.1 z.2.1.2)) :=
    continuous_pi fun _ => continuous_finsetSum _ fun i _ => (hprod i).mul (hE i _)
  have hcol (b : B) : Continuous (fun z : S => rowMixture z.1 (columnWeight z.2.1.1 b)) := by
    apply continuous_pi
    intro y
    simp_rw [combined_column]
    exact continuous_finsetSum _ fun i _ => (hp' i).mul (hE _ _)
  unfold extendedObjective
  exact ((continuous_const.mul (continuous_entropy.comp hout)).add
    (continuous_const.mul (continuous_finsetSum _ fun b _ => (hq' b).mul (continuous_entropy.comp (hcol b))))).sub
      (continuous_finsetSum _ fun r _ => (hprod r).mul (continuous_entropy.comp (continuous_pi (hE r))))

set_option maxHeartbeats 900000 in
theorem measurable_optimizer (α : Set.Ioc (0:ℝ) 1) :
    ∃ g : Coordinates A B O → ProbPairs A B, Measurable g ∧
      ∀ x (hx : valid x), productObjective (channel x hx) α.1 (g x).1.1 (g x).1.2 =
        weightedCapacity (channel x hx) α := by
  let : CompactSpace (ProbPairs A B) := isCompact_iff_compactSpace.mp
    (show IsCompact ({p : (A → ℝ) × (B → ℝ) | IsPMF p.1 ∧ IsPMF p.2}) from
      isCompact_setOf_isPMF.prod isCompact_setOf_isPMF)
  let : Nonempty (ProbPairs A B) := ⟨⟨(uniformPMF A,uniformPMF B),uniformPMF_isPMF,uniformPMF_isPMF⟩⟩
  let f := fun (x : Coordinates A B O) (p : ProbPairs A B) => extendedObjective x α.1 p.1.1 p.1.2
  have hc := continuous_extendedObjective (A := A) (B := B) (O := O) α.1
  have hS (p : ProbPairs A B) : Measurable (fun x => f x p) := by
    exact (hc.comp (continuous_id.prodMk (continuous_const (y := p)))).measurable
  have hK (x : Coordinates A B O) : Continuous (f x) := by
    have hv : Continuous (fun p : ProbPairs A B => (x,p)) := continuous_const.prodMk continuous_id
    change Continuous ((fun z : Coordinates A B O × ProbPairs A B => extendedObjective z.1 α.1 z.2.1.1 z.2.1.2) ∘ fun p => (x,p))
    exact hc.comp hv
  obtain ⟨g,hg,hmax⟩ := Literature.measurableMaximumCompact f hS hK
  refine ⟨g,hg,?_⟩
  intro x hx
  obtain ⟨p,q,hp,hq,he⟩ := (weightedCapacity_isGreatest_product (channel x hx) α).1
  refine le_antisymm (productObjective_le_weightedCapacity _ _ (g x).2.1 (g x).2.2) ?_
  rw [← he, ← extendedObjective_eq x hx α.1 hp hq,
    ← extendedObjective_eq x hx α.1 (g x).2.1 (g x).2.2]
  exact hmax x ⟨(p,q),hp,hq⟩

end
end DMMAC.Genericity

