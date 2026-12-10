import DMMACProof.IndependentOutputMGF
import DMMACProof.OutputChangeOfLaw
import DMMACProof.OutputCorrelation

/-! The product-law and success-conditioned evaluations (98) and (99). -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section
universe u
variable {X₁ X₂ : Type*} {Y : Type u} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- One pair of constants works for every length, code, retained rectangle, and pair of
partitions. The parameter may have either sign, within the stated operator-norm range. -/
theorem outputGamma_transfer (source : ScalarHansonWrightMGF.{u}) :
    ∃ c₂ c₃ : ℝ, 0 < c₂ ∧ 0 < c₃ ∧
    ∀ {n M₁ M₂ : ℕ} (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
      (A : Finset (Fin M₁)) (B : Finset (Fin M₂)), A.Nonempty → B.Nonempty →
      (∀ x y, 0 < W.transition x y) → 0 < rectSuccess W c A B →
    ∀ (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B)) (τ : ℝ),
      (∀ l, |τ| * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (outputOffCov W c A B P S l)‖ ≤ c₂) →
      let μ := retainedJoint W c A B
      let L := retainedPairTags P S (Y := Y) (n := n)
      let test := fun l y => τ * outputGamma W c A B P S l y -
        c₃ * τ^2 * quadFrobSq (outputOffCov W c A B P S l)
      expect (prodDist (InfoTheory.dist μ L) (rectOutputReference W c A B))
        (fun z => Real.exp (test z.1 z.2)) ≤ 1 ∧
      eventMean μ (retainedSuccess c A B) (fun z => test (L z) z.2) ≤
        rectOutputDivergence W c A B +
          (entropyRV μ (fun z => cellLabel P z.1.1) + entropyRV μ (fun z => cellLabel S z.1.2)) /
            rectSuccess W c A B := by
  obtain ⟨a,b,ha,hb,hm⟩ := independent_output_mgf Y source
  refine ⟨a,b,ha,hb,?_⟩
  intro n M₁ M₂ W c A B hA hB hW hp P S τ hτ μ L test
  let q := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
  have hq (t) : IsPMF (q t) :=
    outputLaw_isPMF W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)
  have hc (l) : expect (rectOutputReference W c A B)
        (fun y => Real.exp (τ * outputGamma W c A B P S l y)) ≤
      Real.exp (b * τ^2 * quadFrobSq (outputOffCov W c A B P S l)) := by
    have h := hm n q hq _ (outputOffCov_symm W c A B P S l)
      (fun t i j => offBlock_same _ t i j) τ (hτ l)
    unfold expect
    exact (sum_congr rfl (fun y _ => mul_comm _ _)).trans_le h
  have mgf := compensate_by_label ((retainedJoint_isPMF W c hA hB).dist L)
    (fun l y => τ * outputGamma W c A B P S l y)
    (fun l => b * τ^2 * quadFrobSq (outputOffCov W c A B P S l)) hc
  exact ⟨mgf,retained_label_exp_transfer W c hA hB hW hp (cellLabel P) (cellLabel S) test mgf⟩

end
end DMMAC
