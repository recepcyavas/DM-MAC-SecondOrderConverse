import DMMACProof.PartBConditionalGaussian
import DMMACProof.NoiseInteractionDispersion
import DMMACProof.PartCCellSelectionFinish
import DMMACProof.QuadraticNotation

/-! Combine the two scalar component limits into the exact assertion used by Part C. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory Filter Topology
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
  {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

private theorem projected_JN_eq (W : Channel X₁ X₂ Y) {n M₁ M₂ : ℕ}
    (c : Code X₁ X₂ Y n M₁ M₂) {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (z : RectangleObservation A B Y n) (u : ActiveDensitySpace) :
    ⟪partCCellJN W c P S l z,u⟫_ℝ =
      projectedCellInteraction W c l.1.val l.2.val (fun k => u k) z.1 +
        projectedRectNoise W c (fun k => u k) z := by
  unfold partCCellJN projectedCellInteraction projectedRectNoise
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,WithLp.ofLp_toLp,cellInteractionRaw]
  simp only [add_div, mul_add, sum_add_distrib, sum_div]
  congr 1 <;> apply sum_congr rfl <;> intro k _ <;> ring

/-- The Gaussian in the cell-selection theorem has the characteristic function
obtained by adding the noise and interaction dispersions in each direction. -/
theorem charFun_dispersion_split (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) (u : ActiveDensitySpace) :
    charFun (multivariateGaussian 0 (dispersion W p₁ p₂)) u =
      gaussianCF (quadEval (interactionDispersion W p₁ p₂ (infoDensity W p₁ p₂)) u +
        quadEval (noiseDispersion W p₁ p₂ (infoDensity W p₁ p₂)) u) := by
  rw [charFun_multivariateGaussian (dispersion_posSemidef W h₁ h₂)]
  unfold gaussianCF
  have hs : (dotProduct (fun k => u k) ((dispersion W p₁ p₂).mulVec (fun k => u k))) =
        quadEval (interactionDispersion W p₁ p₂ (infoDensity W p₁ p₂)) u +
        quadEval (noiseDispersion W p₁ p₂ (infoDensity W p₁ p₂)) u := by
    simp only [quadEval_eq_dotProduct_mulVec,dispersion]
    rw [ccDispersion_eq_noise_add_interaction W h₁ h₂]
    simp only [Matrix.add_mulVec,dotProduct_add]
    ring
  simp only [inner_zero_right,Complex.ofReal_zero,zero_mul,zero_sub]
  rw [hs]
  push_cast
  ring

/-- The final summation in Lemma 10. Each of the two scalar errors is averaged
under its proper finite retained law. -/
theorem lemmaTen_projection_of_component_limits
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂)
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    (u : ActiveDensitySpace) (δ : ℕ → ℝ) (hδ : ∀ k, 0 ≤ δ k)
    (hδlim : Tendsto δ atTop (𝓝 0)) :
    let μ := fun k => retainedJoint W (c.code k) (r k).first (r k).second
    let pL := fun k => InfoTheory.dist (μ k) (retainedPairTags (P k) (S k))
    let vJ := quadEval (interactionDispersion W p₁ p₂ (infoDensity W p₁ p₂)) u
    let vN := quadEval (noiseDispersion W p₁ p₂ (infoDensity W p₁ p₂)) u
    let J := fun k (l : (P k).parts × (S k).parts) => projectedCellInteraction W (c.code k) l.1.val l.2.val (fun j => u j)
    let v := fun k (l : (P k).parts × (S k).parts) =>
      expect (prodDist (cellUniform l.1.val) (cellUniform l.2.val)) (fun m => (J k l m)^2)
    let noiseError := fun k (z : RectangleObservation (r k).first (r k).second Y (k+1)) =>
      ‖expectComplex (W.blockLaw ((c.code k).enc₁ z.1.1.val) ((c.code k).enc₂ z.1.2.val))
        (fun y => cf (projectedRectNoise W (c.code k) (fun j => u j) (z.1,y))) - gaussianCF vN‖
    0 ≤ vJ → 0 ≤ vN →
    Tendsto (fun k => expect (μ k) (noiseError k)) atTop (𝓝 0) →
    Tendsto (fun k => expect (pL k) (fun l => |v k l-vJ|)) atTop (𝓝 0) →
    (∀ᶠ k in atTop, ∀ l : (P k).parts × (S k).parts, v k l ≤ vJ+1 →
      ‖expectComplex (prodDist (cellUniform l.1.val) (cellUniform l.2.val))
        (fun m => cf (J k l m)) - gaussianCF (v k l)‖ ≤ δ k) →
    Tendsto (fun k => expect (pL k) (fun l =>
      ‖expectComplex (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) l)
        (fun z => cf ⟪partCCellJN W (c.code k) (P k) (S k) l z,u⟫_ℝ) -
          charFun (multivariateGaussian 0 (dispersion W p₁ p₂)) u‖)) atTop (𝓝 0) := by
  intro μ pL vJ vN J v noiseError hJ hN hNoise hVar hcut
  have hμ (k : ℕ) := retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty
  have hL (k : ℕ) : IsPMF (pL k) := (hμ k).dist _
  have hLim := (hNoise.add hδlim).add (hVar.const_mul (5/2:ℝ))
  simp only [mul_zero,add_zero] at hLim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim ?_ ?_
  · exact Eventually.of_forall fun k => expect_nonneg (hL k).nonneg (fun _ => norm_nonneg _)
  · filter_upwards [hcut] with k hk
    have hv (l : (P k).parts × (S k).parts) : 0 ≤ v k l :=
      expect_nonneg ((cellUniform_isPMF _ ((P k).nonempty_of_mem_parts l.1.property)).prodDist
        (cellUniform_isPMF _ ((S k).nonempty_of_mem_parts l.2.property))).nonneg (fun _ => sq_nonneg _)
    have h := partB_average_characteristic W (c.code k) (r k).first_nonempty (r k).second_nonempty
      (P k) (S k) (fun j => u j) vJ vN (δ k) hJ hN (hδ k) (v k) hv hk
    rw [charFun_dispersion_split W h₁ h₂]
    simp_rw [projected_JN_eq]
    exact h

end
end DMMAC
