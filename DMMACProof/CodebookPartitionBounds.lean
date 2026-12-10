import DMMACProof.PartitionLabels
import DMMACProof.LinearCellBounds
import DMMACProof.PartitionRates
import DMMACProof.QuadraticMoments

/-! The five bounds in Lemma 4 for a single partition of the message set. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
noncomputable section

/-- In (85)–(89), all conditional means, the two scalar scores, and the
linear and quadratic tests use the very same partition of the messages. -/
structure CodebookPartitionBounds {M X : Type*} [Fintype M] [DecidableEq M] [Fintype X]
    (n : ℕ) (word : M → Fin n → X) (p : Fin n → X → ℝ)
    (L : M → Fin 2 → ℝ) (KH KΦ : ℝ) (P : Finpartition (univ : Finset M)) : Prop where
  entropy_le : entropyRV (uniformPMF M) (cellLabel P) ≤ KH * partitionEntropyScale n
  mean_le : expect (uniformPMF M)
    (fun m => ‖conditionalCenteredStack (uniformPMF M) (cellLabel P) word p (cellLabel P m)‖^2)
    ≤ KΦ * rectDelta n
  score_bound : ∀ m i, |L m i - cellAvg (P.part m) (fun x => L x i)| ≤ 1
  mgf_bound : ∀ D ∈ P.parts, CellMGF (rectBeta n) D (centeredIndicatorStack word p)
  variance_bound : ∀ D ∈ P.parts, quadStable ((n:ℝ)^(3/4:ℝ)) D (centeredIndicatorStack word p)
  covariance_bound : ∀ D ∈ P.parts, CellCovBound (rectBeta n) D (centeredIndicatorStack word p)

theorem CodebookPartitionBounds.mono {M X : Type*} [Fintype M] [DecidableEq M] [Fintype X]
    {n : ℕ} {word : M → Fin n → X} {p : Fin n → X → ℝ} {L : M → Fin 2 → ℝ}
    {KH KΦ KH' KΦ' : ℝ} {P : Finpartition (univ : Finset M)}
    (h : CodebookPartitionBounds n word p L KH KΦ P) (hH : KH ≤ KH') (hΦ : KΦ ≤ KΦ')
    (hn : 0 < n) : CodebookPartitionBounds n word p L KH' KΦ' P := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hscale : 0 ≤ partitionEntropyScale n := div_nonneg (Real.sqrt_nonneg _)
    (pow_nonneg (Real.log_nonneg hn') _)
  have hdelta : 0 ≤ rectDelta n := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  exact ⟨h.entropy_le.trans (mul_le_mul_of_nonneg_right hH hscale),
    h.mean_le.trans (mul_le_mul_of_nonneg_right hΦ hdelta), h.score_bound, h.mgf_bound,
    h.variance_bound, h.covariance_bound⟩

end
end DMMAC
