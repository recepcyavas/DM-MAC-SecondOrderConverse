import DMMACProof.AdderFixedInteraction
import DMMACProof.AdderFixedNoise
import DMMACProof.AdderGaussianAveraging
import DMMACProof.GaussianPartBCompletion

/-! Joint Gaussian approximation for the fixed-optimizer scores in Section V. -/
namespace DMMAC

open InfoTheory MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
  {W : Channel Bool Bool Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- One direction of the fixed interaction plus channel noise. -/
def adderFixedJointProjection (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (u : Fin 2 → ℝ) (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (z : RectangleObservation A B Y n) : ℝ :=
  adderFixedInteraction W p q u c J K z.1 +
    (∑ i, u i*fixedRectNoiseRaw W p q c z i)/Real.sqrt (n:ℝ)

private theorem fixed_charFun_split (W : Channel Bool Bool Y)
    {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) (u : Fin 2 → ℝ) :
    charFun (multivariateGaussian 0 (dispersion W p q)) (WithLp.toLp 2 u : ActiveDensitySpace) =
      gaussianCF (interactionDirectionalDispersion W p q u+noiseDirectionalDispersion W p q u) := by
  simpa only [quadEval_eq_dotProduct_mulVec,interactionDirectionalDispersion,noiseDirectionalDispersion,
    WithLp.ofLp_toLp] using charFun_dispersion_split W hp hq (WithLp.toLp 2 u)

set_option maxHeartbeats 850000 in
/-- The two fixed scores have the target Gaussian characteristic function
on average over the actual retained cell labels. -/
theorem adder_fixed_gaussian_cf
    (comp : VanHandelGaussianComparison.{0,0}) (hua : HuaGaussianDensityCoupling.{0,0})
    (tr : CaffarelliGaussianTransport.{0}) (conc : GaussianLipschitzConcentration.{0})
    (chen : ChenGaussianCumulantBound.{0})
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) (u : Fin 2 → ℝ)
    {KH KΦ : ℝ} (hKΦ : 0 ≤ KΦ) (hb : AdderPartitionsGood p q c r P S KH KΦ)
    (hbad : ∀ ρ > 0, (fun k => ((badPositions p q (rectInput₁ (c.code k) (r k).first)
      (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)) =O[atTop]
      (fun k => smoothedRectScale (k+1)))
    (hOff : Tendsto (fun k => expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
      (retainedPairTags (P k) (S k))) (fun l => ∑ i, ∑ j,
      |adderCellRows₁ (c.code k) l.1.val i j*adderCellRows₂ (c.code k) l.2.val i j|)/(k+1:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k => expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
      (retainedPairTags (P k) (S k))) (fun l =>
        ‖expectComplex (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) l)
          (fun z => cf (adderFixedJointProjection W p q u (c.code k) l.1.val l.2.val z)) -
          charFun (multivariateGaussian 0 (dispersion W p q)) (WithLp.toLp 2 u : ActiveDensitySpace)‖))
      atTop (𝓝 0) := by
  let vJ := interactionDirectionalDispersion W p q u
  let vN := noiseDirectionalDispersion W p q u
  let μ k := retainedJoint W (c.code k) (r k).first (r k).second
  let π k := InfoTheory.dist (μ k) (retainedPairTags (P k) (S k))
  let J (k : ℕ) (l : (P k).parts × (S k).parts) := adderFixedInteraction W p q u (c.code k) l.1.val l.2.val
  let N (k : ℕ) (z : RectangleObservation (r k).first (r k).second Y (k+1)) :=
    (∑ i, u i*fixedRectNoiseRaw W p q (c.code k) z i)/Real.sqrt ((k+1:ℕ):ℝ)
  let v (k : ℕ) (l : (P k).parts × (S k).parts) :=
    adderFixedInteractionVariance W p q u (c.code k) l.1.val l.2.val
  let noise (k : ℕ) (z : RectangleObservation (r k).first (r k).second Y (k+1)) :=
    ‖fixedRectNoiseCF W p q (c.code k) u z.1-gaussianCF vN‖
  have hvJ : 0 ≤ vJ := interactionDirectionalDispersion_nonneg W hp hq u
  have hvN : 0 ≤ vN := noiseDirectionalDispersion_nonneg W hp hq u
  have hv (k : ℕ) (l : (P k).parts × (S k).parts) : 0 ≤ v k l :=
    adderFixedInteractionVariance_nonneg W p q u (c.code k) l.1.val l.2.val
      ((P k).nonempty_of_mem_parts l.1.property) ((S k).nonempty_of_mem_parts l.2.property)
  have hπ (k : ℕ) : IsPMF (π k) :=
    (retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty).dist _
  have hNoise : Tendsto (fun k => expect (μ k) (noise k)) atTop (𝓝 0) := by
    apply (adder_fixed_noise_cf c r P S hp hq u hKΦ hb hbad).congr
    intro k
    exact (fixedRectNoiseCF_expect_retained W p q (c.code k) (r k).first (r k).second u vN).symm
  have hVariance : Tendsto (fun k => expect (π k) (fun l => |v k l-vJ|)) atTop (𝓝 0) :=
    adderFixedInteraction_variance_limit hp hq u c r P S hKΦ hb
      (fun ρ hρ => smoothed_badPositions_ratio p q c r ρ (hbad ρ hρ)) hOff
  obtain ⟨δ,hδ,hδlim,hcut⟩ := adderFixedInteraction_uniform_cf comp hua tr conc chen p q u c r P S
    (v₀ := vJ+1) (by positivity) hb
  have hlim := (hNoise.add hδlim).add (hVariance.const_mul (5/2:ℝ))
  simp only [mul_zero,add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun k => expect_nonneg (hπ k).nonneg (fun _ => norm_nonneg _)
  · filter_upwards [hcut] with k hk
    rw [fixed_charFun_split W hp hq u]
    exact retained_average_characteristic_of_JN W (c.code k) (r k).first_nonempty (r k).second_nonempty
      (P k) (S k) (J k) (N k) vJ vN (δ k) hvJ hvN (hδ k) (v k) (hv k) hk

end
end DMMAC

