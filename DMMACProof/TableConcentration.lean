import DMMACProof.TableVariance
import DMMACProof.PartitionProjectionVariance

/-! The mean absolute fluctuation in the bounded input-table averages. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section

private theorem mean_absolute_deviation_le {M : Type*} [Fintype M] {p : M → ℝ}
    (hp : IsPMF p) (f : M → ℝ) :
    expect p (fun m => |f m-expect p f|) ≤ Real.sqrt (variance p f) := by
  have h := variance_nonneg hp.nonneg (fun m => |f m-expect p f|)
  rw [variance_eq hp] at h
  simp only [sq_abs] at h
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp h)

variable {M N X Z : Type*} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]
  [Fintype X] [Fintype Z] {n : ℕ}

theorem codebook_table_concentration
    (P : Finpartition (univ : Finset M)) (S : Finpartition (univ : Finset N))
    (x : M → Fin n → X) (z : N → Fin n → Z) (p : Fin n → X → ℝ) (q : Fin n → Z → ℝ)
    (ψ : Fin n → X → Z → ℝ) (B : Fin n → ℝ) (hB : ∀ t a b, |ψ t a b| ≤ B t)
    {L₁ : M → Fin 2 → ℝ} {L₂ : N → Fin 2 → ℝ} {KH KΦ : ℝ}
    (h₁ : CodebookPartitionBounds n x p L₁ KH KΦ P)
    (h₂ : CodebookPartitionBounds n z q L₂ KH KΦ S)
    (hb : 0 ≤ 2*rectBeta n+KΦ*rectDelta n) :
    let μ := prodDist (uniformPMF M) (uniformPMF N)
    let F := fun m : M × N => ∑ t, ψ t (x m.1 t) (z m.2 t)
    let c := (Fintype.card X:ℝ)+Fintype.card Z
    expect μ (fun m => |F m-expect μ F|) ≤
      Real.sqrt ((c*(2*rectBeta n+KΦ*rectDelta n))*∑ t, (B t)^2) := by
  intro μ F c
  have hM : IsPMF (uniformPMF M) := uniformPMF_isPMF
  have hN : IsPMF (uniformPMF N) := uniformPMF_isPMF
  apply (mean_absolute_deviation_le (hM.prodDist hN) F).trans
  apply Real.sqrt_le_sqrt
  have h := product_table_variance hM hN x z p q ψ B hB hb hb
    (codebook_projection_variance P x p h₁) (codebook_projection_variance S z q h₂)
  change variance μ F ≤ _ at h
  convert h using 1
  dsimp [c]
  ring

end
end DMMAC
