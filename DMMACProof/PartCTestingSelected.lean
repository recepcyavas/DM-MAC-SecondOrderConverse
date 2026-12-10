import DMMACProof.PartCTestingCompletion
import DMMACProof.PartCCellSelectionMAC

/-! Join cell selection to the finite testing and weak-limit arguments. -/
namespace DMMAC

open InfoTheory MeasureTheory ProbabilityTheory Filter Topology
open Finset hiding expect
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
  {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- Part C's conclusion from the exact output of `select_retained_cells`. -/
theorem converseUpper_of_selected_cells
    (hW : ∀ xy y, 0 < W.transition xy y)
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    (hSelection : ∃ l : ∀ k, (P k).parts × (S k).parts,
      (∀ η > 0, ∀ᶠ k in atTop, 1-ε.1-η ≤
        eventMass (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) (l k))
          (retainedSuccess (c.code k) (r k).first (r k).second)) ∧
      Tendsto (fun k => partCCellSizeLoss (P k) (S k) (l k)/sqrtBlock k) atTop (𝓝 0) ∧
      Tendsto (fun k => partCCellZetaLaw W (c.code k) (r k).first_nonempty (r k).second_nonempty
        (P k) (S k) (l k)) atTop (𝓝 ⟨multivariateGaussian 0 (dispersion W p₁ p₂), inferInstance⟩)) :
    converseUpper W ε α p₁ p₂ := by
  obtain ⟨l,hs,hsize,hweak⟩ := hSelection
  let laws k := partCCellZetaLaw W (c.code k) (r k).first_nonempty (r k).second_nonempty
    (P k) (S k) (l k)
  refine converseUpper_of_selected_cell_laws hW p₁ p₂ c r P S l laws hweak ?_ hs ?_
  · intro k
    let b := cellTestThreshold W (c.code k) (P k) (S k) (l k)
    have hm := finiteVectorLaw_real_event
      (pairCellLaw_isPMF W (c.code k) (r k).first (r k).second
        (r k).first_nonempty (r k).second_nonempty (P k) (S k) (l k))
      (fun z => WithLp.toLp 2 (cellZeta W (c.code k) (P k) (S k) (l k) z)
        : RectangleObservation (r k).first (r k).second Y (k+1) → EuclideanSpace ℝ (Fin 2))
      (isClosed_thresholdOrthant b).measurableSet
    refine hm.trans ?_
    exact @eventMass_predicate_congr _ _ _ _ _ _ _ (fun _ => Iff.rfl)
  · simpa only [partCCellSizeLoss, cellWeight, card_univ, Fintype.card_coe, one_div_div] using hsize

end
end DMMAC
