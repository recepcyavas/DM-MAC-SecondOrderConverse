import DMMACProof.SubmissionGenericRankBoundary
import DMMACProof.SubmissionBinaryRank

/-! The one-use rank in the sharp genericity remark of v9.0.4. -/
namespace DMMAC.Genericity
open MeasureTheory InfoTheory
noncomputable section
variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O] [Nonempty A] [Nonempty B]

/-- For each fixed weight one exceptional set suffices for all optimizing
product laws with two positive corner rates, including proper support faces.
The output alphabet has one omitted stochastic-row coordinate. -/
theorem ae_oneUse_rank (α : Set.Ioc (0:ℝ) 1)
    (hcard : Fintype.card A+Fintype.card B-1 ≤ Fintype.card (Option O)) :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x, ∀ p q, IsPMF p → IsPMF q →
      productObjective (channel x hx) α.1 p q = weightedCapacity (channel x hx) α →
      0 < (productCorner (channel x hx) p q).1 → 0 < (productCorner (channel x hx) p q).2 →
      outputRankCondition (channel x hx) p q := by
  have hbin : InteriorRankAE (Fin 2) (Fin 2) (Fin 2) α :=
    (BinaryPlane.ae_binary_rank α).mono fun x h hpos p q hp hq hpp hqp hopt =>
      h (fun r y => (hpos r y).le) p q hp hq hpp hqp hopt
  apply ae_rank_at_optimizers α _ hbin
  simp only [Fintype.card_option] at hcard
  omega

end
end DMMAC.Genericity

