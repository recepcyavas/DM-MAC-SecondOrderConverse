import DMMACProof.PartCTesting
import DMMACProof.PartCReference
import DMMACProof.GaussianThreshold

/-! Specialization of the two-constraint test to a particular pair of cells. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

private theorem expect_cell_subtype {M : Type*} (J : Finset M) (f : M → ℝ) :
    expect (uniformPMF J) (fun m => f m.val) = cellAvg J f := by
  simp only [expect, uniformPMF, cellAvg, Fintype.card_coe, ← sum_mul, div_eq_mul_inv, one_mul]
  rw [Finset.sum_coe_sort]

private theorem cell_event_restrict (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (E : RectangleObservation A B Y n → Prop) :
    let K := fun m : (l.1.val : Type) × (l.2.val : Type) =>
      W.blockLaw (c.enc₁ m.1.val.val) (c.enc₂ m.2.val.val)
    eventMass (pairCellLaw W c A B P S l) E =
      eventMass (jointOf (prodDist (uniformPMF l.1.val) (uniformPMF l.2.val)) K)
        (fun z => E ((z.1.1.val,z.1.2.val),z.2)) := by
  intro K
  unfold eventMass
  rw [pairCell_expect_rows W c A B hA hB P S l, finite_joint_expect]
  let f := fun (i : A) (j : B) => expect (W.blockLaw (c.enc₁ i.val) (c.enc₂ j.val))
    (fun y => if E ((i,j),y) then 1 else 0)
  change cellAvg l.1.val (fun i => cellAvg l.2.val (f i)) =
    expect (prodDist (uniformPMF l.1.val) (uniformPMF l.2.val)) (fun z => f z.1.val z.2.val)
  simp only [← expect_cell_subtype (J := l.1.val), ← expect_cell_subtype (J := l.2.val),
    expect, prodDist, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def cellTestLogSize (J : Finset A) (K : Finset B) (k : Fin 2) : ℝ :=
  if k = 0 then Real.log J.card else Real.log ((J.card : ℝ)*K.card)

def cellTestThreshold (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (k : Fin 2) : ℝ :=
  (cellTestLogSize l.1.val l.2.val k - Real.log (n : ℝ) -
    expect (pairCellLaw W c A B P S l) (fun z => cellInfoDensitySum W c l.1.val l.2.val z k)) /
    Real.sqrt (n : ℝ)

/-- Equation (vh), with the same event observed under the conditional cell law. -/
theorem cell_success_le_threshold (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (hn : 0 < n) (hW : ∀ xy y, 0 < W.transition xy y) :
    let b := cellTestThreshold W c P S l
    let μ := pairCellLaw W c A B P S l
    eventMass μ (retainedSuccess c A B) ≤
      eventMass μ (fun z => b 0 ≤ cellZeta W c P S l z 0 ∧ b 1 ≤ cellZeta W c P S l z 1) +
        2/(n:ℝ) := by
  intro b μ
  let L := l.1.val
  let R := l.2.val
  have hL := P.nonempty_of_mem_parts l.1.property
  have hR := S.nonempty_of_mem_parts l.2.property
  let _ : Nonempty L := hL.coe_sort
  let _ : Nonempty R := hR.coe_sort
  let K (m : L × R) := W.blockLaw (c.enc₁ m.1.val.val) (c.enc₂ m.2.val.val)
  let Q₁ (j : R) (t : Fin n) := outputGivenSecond W (cellInput₁ c L t) (c.enc₂ j.val.val t)
  let QSum (t : Fin n) := outputLaw W (cellInput₁ c L t) (cellInput₂ c R t)
  let decodes (m : L × R) (y : Fin n → Y) := retainedSuccess c A B ((m.1.val,m.2.val),y)
  have hdis (i j : L × R) (y : Fin n → Y) (hi : decodes i y) (hj : decodes j y) : i = j := by
    have he : (i.1.val.val,i.2.val.val) = (j.1.val.val,j.2.val.val) :=
      (show c.dec y = _ from hi).symm.trans (show c.dec y = _ from hj)
    exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst he)))
      (Subtype.ext (Subtype.ext (congrArg Prod.snd he)))
  have hKpos (i : L × R) (y : Fin n → Y) : 0 < K i y := by
    rw [show K i y = ∏ t, W.transition (c.enc₁ i.1.val.val t,c.enc₂ i.2.val.val t) (y t) from rfl]
    exact prod_pos (fun t _ => hW _ _)
  have hQ₁ (j : R) (t : Fin n) : IsPMF (Q₁ j t) :=
    outputGivenSecond_isChannel W (cellInput₁_isPMF c hL t) _
  have hQSum (t : Fin n) : IsPMF (QSum t) :=
    outputLaw_isPMF W (cellInput₁_isPMF c hL t) (cellInput₂_isPMF c hR t)
  have hQ₁pos (j : R) (t : Fin n) (y : Y) : 0 < Q₁ j t y :=
    positive_outputGivenSecond W hW (cellInput₁_isPMF c hL t) _ _
  have hQSumpos (t : Fin n) (y : Y) : 0 < QSum t y :=
    positive_outputLaw W hW (cellInput₁_isPMF c hL t) (cellInput₂_isPMF c hR t) _
  let F (z : RectangleObservation A B Y n) :=
    cellTestLogSize L R 0 - Real.log (n : ℝ) < cellInfoDensitySum W c L R z 0 ∧
    cellTestLogSize L R 1 - Real.log (n : ℝ) < cellInfoDensitySum W c L R z 1
  have hlog (z : (L × R) × (Fin n → Y)) :
      Real.log (Fintype.card L) - Real.log (n : ℝ) <
          Real.log (K z.1 z.2 / prodPMF (Q₁ z.1.2) z.2) ∧
      Real.log ((Fintype.card L : ℝ) * Fintype.card R) - Real.log (n : ℝ) <
          Real.log (K z.1 z.2 / prodPMF QSum z.2) ↔ F ((z.1.1.val,z.1.2.val),z.2) := by
    have hfactor (q : Fin n → Y → ℝ) (hq : ∀ t, 0 < q t (z.2 t)) :
        Real.log (K z.1 z.2 / prodPMF q z.2) =
          ∑ t, Real.log (W.transition (c.enc₁ z.1.1.val.val t,c.enc₂ z.1.2.val.val t) (z.2 t) /
            q t (z.2 t)) := by
      rw [show K z.1 z.2 = ∏ t, W.transition
          (c.enc₁ z.1.1.val.val t,c.enc₂ z.1.2.val.val t) (z.2 t) from rfl,
        prodPMF, ← prod_div_distrib]
      exact Real.log_prod (fun t _ => div_ne_zero (hW _ _).ne' (hq t).ne')
    rw [hfactor _ (fun t => hQ₁pos _ t _), hfactor _ (fun t => hQSumpos t _)]
    simp [F, cellTestLogSize, cellInfoDensitySum, cellInfoDensity, infoDensity, Q₁, QSum]
  have h₀ := two_constraint_test_log K (fun m => W.blockLaw_isPMF _ _) hKpos
    (fun j => prodPMF (Q₁ j)) (fun j => prodPMF_isPMF (hQ₁ j))
    (fun j y => prod_pos (fun t _ => hQ₁pos j t (y t)))
    (prodPMF QSum) (prodPMF_isPMF hQSum)
    (fun y => prod_pos (fun t _ => hQSumpos t (y t))) decodes hdis (Real.log (n : ℝ))
  dsimp only at h₀
  simp_rw [hlog] at h₀
  have hF := cell_event_restrict W c hA hB P S l F
  have hD := cell_event_restrict W c hA hB P S l (retainedSuccess c A B)
  dsimp only at hF hD
  have ht : eventMass μ (retainedSuccess c A B) ≤ eventMass μ F + 2*Real.exp (-Real.log (n : ℝ)) := by
    refine (Eq.trans ?_ hD).trans_le (h₀.trans_eq
      (congrArg (fun x => x + 2*Real.exp (-Real.log (n : ℝ))) (Eq.trans ?_ (hF.symm.trans ?_))))
    all_goals exact @eventMass_predicate_congr _ _ _ _ _ _ _ (fun _ => Iff.rfl)
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.exp_neg, Real.exp_log hnp, ← div_eq_mul_inv] at ht
  refine ht.trans (add_le_add ?_ le_rfl)
  apply expect_mono (pairCellLaw_isPMF W c A B hA hB P S l).nonneg
  intro z
  by_cases hz : F z
  · have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnp
    have hle (k : Fin 2) (hk : cellTestLogSize L R k - Real.log (n : ℝ) <
        cellInfoDensitySum W c L R z k) : b k ≤ cellZeta W c P S l z k := by
      unfold b cellTestThreshold cellZeta
      apply div_le_div_of_nonneg_right _ hsqrt.le
      linarith only [hk]
    simp only [hz, hle 0 hz.1, hle 1 hz.2, true_and, ↓reduceIte, le_refl]
  · simp only [hz, ↓reduceIte]
    split_ifs <;> norm_num

/-- The finite weighted threshold bound with the exact loss `log n`. -/
theorem cell_threshold_weighted_ge (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (α : Set.Ioc (0 : ℝ) 1) :
    (weightedLogSize α.1 l.1.val.card l.2.val.card - (n : ℝ)*weightedCapacity W α -
        Real.log (n : ℝ))/Real.sqrt (n : ℝ) ≤
      thresholdObjective α.1 (cellTestThreshold W c P S l) := by
  have h₁ : 0 < (l.1.val.card : ℝ) := by
    exact_mod_cast (P.nonempty_of_mem_parts l.1.property).card_pos
  have h₂ : 0 < (l.2.val.card : ℝ) := by
    exact_mod_cast (S.nonempty_of_mem_parts l.2.property).card_pos
  have hm := cellInfoDensitySum_weighted_mean_le W c hA hB P S l α
  dsimp only at hm
  unfold thresholdObjective cellTestThreshold weightedLogSize
  simp only [cellTestLogSize, Fin.isValue, ↓reduceIte, one_ne_zero,
    Real.log_mul h₁.ne' h₂.ne']
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith only [hm]

end
end DMMAC
