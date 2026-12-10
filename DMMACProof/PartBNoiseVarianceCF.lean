import DMMACProof.PartBNoiseVarianceLimit
import DMMACProof.InteractionComparison

/-! The conditional characteristic function of the actual channel noise
approaches the directional Gaussian factor in mean. -/
namespace DMMAC

open InfoTheory Filter Topology
open Finset hiding expect
open scoped BigOperators
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
  {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}
  {n M₁ M₂ : ℕ} {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

/-- Characteristic function at argument one of the normalized scalar
projection of the channel noise at fixed retained messages. -/
def rectNoiseCF (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (u : Fin 2 → ℝ) (m : A × B) : ℂ :=
  expectComplex (W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val))
    (fun y => cf ((∑ k, u k*rectNoiseRaw W c (m,y) k)/Real.sqrt (n:ℝ)))

/-- The noise error depends only on the messages, even if it is averaged
under the joint retained law that also contains the output. -/
theorem rectNoiseCF_expect_retained (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (u : Fin 2 → ℝ) (v : ℝ) :
    expect (retainedJoint W c A B) (fun z => ‖rectNoiseCF W c u z.1-gaussianCF v‖) =
      expect (prodDist (uniformPMF A) (uniformPMF B)) (fun m =>
        ‖rectNoiseCF W c u m-gaussianCF v‖) := by
  rw [retainedJoint,finite_joint_expect]
  simp_rw [expect_const (W.blockLaw_isPMF _ _)]

private theorem gaussianCF_eq_exp (v : ℝ) :
    gaussianCF v = Complex.exp (-(v:ℂ)/2) := by
  simp [gaussianCF,Complex.ofReal_div,neg_div]

/-- The projected channel-noise part of Lemma 10. The conditional
characteristic function uses the channel at fixed messages. Its error is
averaged over the two independent retained message laws. -/
theorem cell_noise_characteristic_approximation (hW : ∀ a y, 0 < W.transition a y)
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    {p₀ : X₁ → ℝ} {q₀ : X₂ → ℝ} (hp₀ : IsPMF p₀) (hq₀ : IsPMF q₀)
    (u : Fin 2 → ℝ) {KH KΦ : ℝ} (hKΦ : 0 ≤ KΦ)
    (hb : ∀ᶠ k in atTop,
      CodebookPartitionBounds (k+1) (fun i : (r k).first => (c.code k).enc₁ i.val)
        (rectInput₁ (c.code k) (r k).first) (codeScore₁ W (c.code k) (r k).first (r k).second)
        KH KΦ (P k) ∧
      CodebookPartitionBounds (k+1) (fun i : (r k).second => (c.code k).enc₂ i.val)
        (rectInput₂ (c.code k) (r k).second) (codeScore₂ W (c.code k) (r k).first (r k).second)
        KH KΦ (S k))
    (hbad : ∀ ρ > 0, Tendsto (fun k => ((badPositions p₀ q₀
      (rectInput₁ (c.code k) (r k).first) (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)/(k+1))
      atTop (𝓝 0)) :
    Tendsto (fun k =>
      expect (prodDist (uniformPMF (r k).first) (uniformPMF (r k).second))
        (fun m => ‖rectNoiseCF W (c.code k) u m-gaussianCF (noiseDirectionalDispersion W p₀ q₀ u)‖))
      atTop (𝓝 0) := by
  let a := noiseDirectionalDispersion W p₀ q₀ u
  let C := projectedNoiseBound W u
  let μ (k : ℕ) := prodDist (uniformPMF (r k).first) (uniformPMF (r k).second)
  let V (k : ℕ) := rectNoiseVariance W (c.code k) (A := (r k).first) (B := (r k).second) u
  let φ (k : ℕ) := rectNoiseCF W (c.code k) (A := (r k).first) (B := (r k).second) u
  let δ (k : ℕ) := (2*Real.exp 1*C^3)/Real.sqrt (k+1:ℝ)
  have hLen : Tendsto (fun k : ℕ => (k+1:ℝ)) atTop atTop := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun k : ℕ => ((k+1:ℕ):ℝ)) atTop atTop at h
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have hSqrt := Real.tendsto_sqrt_atTop.comp hLen
  have hSize : ∀ᶠ k : ℕ in atTop, C ≤ Real.sqrt (k+1:ℝ) :=
    hSqrt.eventually (eventually_ge_atTop C)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,Function.comp_apply,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp hSqrt).const_mul (2*Real.exp 1*C^3)
  have hV := cell_noise_variance_limit hW c r P S hp₀ hq₀ u hKΦ hb hbad
  have hUpper := hδ.add (hV.const_mul (1/2:ℝ))
  simp only [mul_zero,add_zero] at hUpper
  have hμ (k : ℕ) : IsPMF (μ k) := by
    let : Nonempty (r k).first := (r k).first_nonempty.coe_sort
    let : Nonempty (r k).second := (r k).second_nonempty.coe_sort
    exact uniformPMF_isPMF.prodDist uniformPMF_isPMF
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
  · exact Eventually.of_forall (fun k => expect_nonneg (hμ k).nonneg (fun _ => norm_nonneg _))
  · filter_upwards [hSize] with k hk
    have h₁ (m : (r k).first × (r k).second) : ‖φ k m - gaussianCF (V k m)‖ ≤ δ k := by
      have hSize' : 2*densityLogBound W*(∑ i, |u i|) ≤ Real.sqrt ((k+1:ℕ):ℝ) := by
        simpa only [projectedNoiseBound,C,Nat.cast_add,Nat.cast_one] using hk
      have h := rect_noise_fixed_message_cf W (c.code k) hW (r k).first_nonempty
        (r k).second_nonempty (Nat.succ_pos k) u m hSize'
      simpa only [φ,V,rectNoiseCF,gaussianCF_eq_exp,δ,C,projectedNoiseBound,Nat.cast_add,Nat.cast_one]
        using h
    have ha : 0 ≤ a := noiseDirectionalDispersion_nonneg W hp₀ hq₀ u
    have h₂ (m : (r k).first × (r k).second) :
        ‖φ k m - gaussianCF a‖ ≤ δ k + (1/2:ℝ)*|V k m-a| := by
      rw [show φ k m - gaussianCF a = (φ k m - gaussianCF (V k m))+
        (gaussianCF (V k m)-gaussianCF a) by ring]
      refine (norm_add_le _ _).trans (add_le_add (h₁ m) ?_)
      exact (gaussianCF_nonexpansive (rectNoiseVariance_nonneg W (c.code k) u m) ha).trans_eq
        (by ring)
    change expect (μ k) (fun m => ‖φ k m-gaussianCF a‖) ≤
      δ k+(1/2:ℝ)*expect (μ k) (fun m => |V k m-a|)
    exact (expect_mono (hμ k).nonneg h₂).trans_eq (by rw [expect_add,expect_const (hμ k),expect_const_mul])

end
end DMMAC
