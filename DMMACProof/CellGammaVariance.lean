import DMMACProof.CellGammaVarianceSplit
import DMMACProof.ChannelQuadraticPullback
import DMMACProof.OutputCovarianceBound
import DMMACProof.CodebookPartitionBounds

/-! The uniform within-cell variance estimate (96). -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
open Filter
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

set_option maxHeartbeats 1000000 in
theorem cellGamma_variance_bound (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ : ℝ}
    (h₁ : CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P)
    (h₂ : CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S)
    (l : P.parts × S.parts) (hβ : 0 ≤ rectBeta n) :
    let c₄ := 2*((Fintype.card X₁:ℝ)+Fintype.card X₂)
    let w := (n:ℝ)^(3/4:ℝ)
    let β := rectBeta n
    variance (pairCellLaw W c A B P S l) (fun z => outputGamma W c A B P S l z.2) ≤
      (16+32*((Fintype.card X₁:ℝ)+Fintype.card X₂)*β)*(n:ℝ)*(c₄*β)^2 +
        (16+2*w*((Fintype.card X₁:ℝ)^2+(Fintype.card X₂:ℝ)^2))*(2*c₄*β*n) := by
  intro c₄ w β
  let F := outputOffCov W c A B P S l
  let q := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
  let g := fun z : A × B => quadEval F
    (centeredChannelRows (fun t => W.transition (c.enc₁ z.1.val t,c.enc₂ z.2.val t)) q)
  let p := cellUniform l.1.val
  let r := cellUniform l.2.val
  let d₁ : ℝ := Fintype.card X₁
  let d₂ : ℝ := Fintype.card X₂
  let a := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) F‖^2
  let e := quadFrobSq F
  let t₁ := 2*w*d₁^2*e+32*d₁*β*n*a
  let t₂ := 2*w*d₂^2*e+32*d₂*β*n*a
  have hJ := P.nonempty_of_mem_parts l.1.property
  have hK := S.nonempty_of_mem_parts l.2.property
  have hF := outputOffCov_symm W c A B P S l
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hq (t : Fin n) : IsPMF (q t) :=
    outputLaw_isPMF W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)
  have hu (j : B) : variance p (fun i => g (i,j)) ≤ t₁ :=
    channelRow_quadratic_variance _ hJ (fun i => c.enc₁ i.val) (rectInput₁ c A) q
      (fun t x => W.transition (x,c.enc₂ j.val t)) (fun _ _ => W.stochastic _) hq F hF hβ hw
      (h₁.covariance_bound _ l.1.property) (h₁.variance_bound _ l.1.property)
  have hv (i : A) : variance r (fun j => g (i,j)) ≤ t₂ :=
    channelRow_quadratic_variance _ hK (fun j => c.enc₂ j.val) (rectInput₂ c B) q
      (fun t x => W.transition (c.enc₁ i.val t,x)) (fun _ _ => W.stochastic _) hq F hF hβ hw
      (h₂.covariance_bound _ l.2.property) (h₂.variance_bound _ l.2.property)
  have hs := cellGamma_variance_split W c A B hA hB P S l
  change _ ≤ (16*(n:ℝ)*a+16*e)+(expect p _+expect r _) at hs
  have hm := outputOffCov_norms W c A B hA hB P S l hβ
    (h₁.covariance_bound _ l.1.property) (h₂.covariance_bound _ l.2.property)
  have ha : a ≤ (c₄*β)^2 :=
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hm.1)).2 hm.1
  have he : e ≤ 2*c₄*β*n := hm.2
  have hp : IsPMF p := cellUniform_isPMF _ hJ
  have hr : IsPMF r := cellUniform_isPMF _ hK
  have hβ' : 0 ≤ β := hβ
  calc
    _ ≤ (16*(n:ℝ)*a+16*e)+(t₂+t₁) := hs.trans (add_le_add le_rfl
      (add_le_add ((expect_mono hp.nonneg hv).trans_eq (expect_const hp t₂))
        ((expect_mono hr.nonneg hu).trans_eq (expect_const hr t₁))))
    _ = (16+32*(d₁+d₂)*β)*(n:ℝ)*a+(16+2*w*(d₁^2+d₂^2))*e := by dsimp [t₁,t₂]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
      (mul_le_mul_of_nonneg_left he (by positivity))

end
end DMMAC
