import DMMACProof.PartBNoiseVariance
import DMMACProof.OneUseDispersionContinuity
import DMMACProof.PositionAverages
import DMMACProof.RectangleSequence
import DMMACProof.OutputCorrelationRates

/-! The unconditional retained-message limit of the projected conditional noise variance. -/
namespace DMMAC

open InfoTheory Filter Topology Asymptotics
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

private theorem noise_direction_continuousOn (W : Channel X₁ X₂ Y)
    (hW : ∀ a y, 0 < W.transition a y) (u : Fin 2 → ℝ) :
    ContinuousOn (fun p : (X₁ → ℝ) × (X₂ → ℝ) => noiseDirectionalDispersion W p.1 p.2 u)
      {p | IsPMF p.1 ∧ IsPMF p.2} := by
  let D := (X₁ → ℝ) × (X₂ → ℝ)
  let S : Set D := {p | IsPMF p.1 ∧ IsPMF p.2}
  let f (i j : Fin 2) (p : D) := noiseDispersion W p.1 p.2 (infoDensity W p.1 p.2) i j
  change ContinuousOn (fun p : D => ∑ i : Fin 2, u i*(∑ j : Fin 2, f i j p*u j)) S
  have hj (i j : Fin 2) : ContinuousOn (fun p : D => f i j p*u j) S :=
    (noiseDispersion_continuousOn W hW i j).mul continuousOn_const
  have hi (i : Fin 2) : ContinuousOn (fun p : D => ∑ j : Fin 2, f i j p*u j) S :=
    continuousOn_finsetSum (f := fun j (p : D) => f i j p*u j) univ (fun j _ => hj i j)
  exact continuousOn_finsetSum (f := fun i (p : D) => u i*(∑ j : Fin 2, f i j p*u j))
    univ (fun i _ => continuousOn_const.mul (hi i))

private theorem coordinate_sup_le_marginal_distance {X : Type*} [Fintype X] (p q : X → ℝ) :
    Dist.dist p q ≤ pmfL2Distance p q := by
  apply (dist_pi_le_iff (Real.sqrt_nonneg _)).2
  intro x
  rw [Real.dist_eq]
  change |p x-q x| ≤ Real.sqrt (∑ j, (p j-q j)^2)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (fun j _ => sq_nonneg (p j-q j)) (mem_univ x)

private theorem retainedNoise_average_limit (W : Channel X₁ X₂ Y)
    (hW : ∀ a y, 0 < W.transition a y) (p₀ : X₁ → ℝ) (q₀ : X₂ → ℝ)
    (hp₀ : IsPMF p₀) (hq₀ : IsPMF q₀)
    (p : (k : ℕ) → Fin (k+1) → X₁ → ℝ) (q : (k : ℕ) → Fin (k+1) → X₂ → ℝ)
    (hp : ∀ k t, IsPMF (p k t)) (hq : ∀ k t, IsPMF (q k t))
    (hbad : ∀ ρ > 0, Tendsto (fun k => ((badPositions p₀ q₀ (p k) (q k) ρ).card:ℝ)/(k+1))
      atTop (𝓝 0))
    (u : Fin 2 → ℝ) :
    Tendsto (fun k => (∑ t, noiseDirectionalDispersion W (p k t) (q k t) u)/(k+1:ℝ))
      atTop (𝓝 (noiseDirectionalDispersion W p₀ q₀ u)) := by
  let g (a : (X₁ → ℝ) × (X₂ → ℝ)) := noiseDirectionalDispersion W a.1 a.2 u
  let a := noiseDirectionalDispersion W p₀ q₀ u
  let C := (projectedNoiseBound W u)^2
  let D := {z : (X₁ → ℝ) × (X₂ → ℝ) | IsPMF z.1 ∧ IsPMF z.2}
  have hc : ContinuousWithinAt g D (p₀,q₀) :=
    noise_direction_continuousOn W hW u (p₀,q₀) ⟨hp₀,hq₀⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ,hρ,hcρ⟩ := Metric.continuousWithinAt_iff.1 hc (ε/2) (half_pos hε)
  let bad (k : ℕ) := badPositions p₀ q₀ (p k) (q k) (ρ/2)
  have ht : Tendsto (fun k => 2*C*(((bad k).card:ℝ)/(k+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hbad (ρ/2) (half_pos hρ)).const_mul (2*C)
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with k hk
  let F (t : Fin (k+1)) := noiseDirectionalDispersion W (p k t) (q k t) u
  have hBound (t : Fin (k+1)) : |F t-a| ≤ 2*C := by
    have h₁ : |F t| ≤ C := noiseDirectionalDispersion_abs_le W hW (hp k t) (hq k t) u
    have h₂ : |a| ≤ C := noiseDirectionalDispersion_abs_le W hW hp₀ hq₀ u
    exact (abs_sub _ _).trans (by linarith only [h₁,h₂])
  have hGood (t : Fin (k+1)) (htb : t ∉ bad k) : |F t-a| ≤ ε/2 := by
    have hsum : pmfL2Distance (p k t) p₀ + pmfL2Distance (q k t) q₀ ≤ ρ/2 := by
      simpa only [bad,badPositions,mem_filter,mem_univ,true_and,not_lt] using htb
    have hnear : dist (p k t,q k t) (p₀,q₀) < ρ := by
      rw [Prod.dist_eq,max_lt_iff]
      have h₁ := coordinate_sup_le_marginal_distance (p k t) p₀
      have h₂ := coordinate_sup_le_marginal_distance (q k t) q₀
      have hd₁ : 0 ≤ pmfL2Distance (p k t) p₀ := Real.sqrt_nonneg _
      have hd₂ : 0 ≤ pmfL2Distance (q k t) q₀ := Real.sqrt_nonneg _
      exact ⟨by linarith only [h₁,hd₂,hsum,hρ],by linarith only [h₂,hd₁,hsum,hρ]⟩
    have h := hcρ (x := (p k t,q k t)) ⟨hp k t,hq k t⟩ hnear
    rw [Real.dist_eq] at h
    exact h.le
  have h := finite_average_error (Nat.succ_pos k) F a (2*C) (ε/2) (half_pos hε).le
    (bad k) hBound hGood
  simp only [Nat.cast_succ] at h
  rw [Real.dist_eq]
  exact h.trans_lt (by linarith only [hk])

private theorem noise_delta_ratio_tendsto :
    Tendsto (fun k : ℕ => rectDelta (k+1)/(k+1:ℝ)) atTop (𝓝 0) := by
  refine (rectEta_tendsto_zero.comp (tendsto_add_atTop_nat 1)).congr (fun k => ?_)
  change rectEta (k+1) = rectDelta (k+1)/(k+1:ℝ)
  rw [← n_mul_rectEta]
  push_cast
  field_simp

private theorem noise_beta_ratio_tendsto :
    Tendsto (fun k : ℕ => rectBeta (k+1)/(k+1:ℝ)) atTop (𝓝 0) := by
  have h := (log_pow_over_rpow_tendsto 5 (r := 1) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun k : ℕ => (Real.log ((k+1:ℕ):ℝ))^5 / (((k+1:ℕ):ℝ)^ (1:ℝ))) atTop (𝓝 0) at h
  simpa only [rectBeta,Nat.cast_add,Nat.cast_one,Real.rpow_one] using h

private theorem noise_concentration_scale_tendsto (d K B : ℝ) :
    Tendsto (fun k : ℕ => Real.sqrt ((d*(2*rectBeta (k+1)+K*rectDelta (k+1)))*B^4/(k+1:ℝ)))
      atTop (𝓝 0) := by
  have h := ((noise_beta_ratio_tendsto.const_mul 2).add
    (noise_delta_ratio_tendsto.const_mul K)).const_mul (d*B^4)
  simp only [mul_zero,add_zero] at h
  have h' : Tendsto (fun k : ℕ => (d*(2*rectBeta (k+1)+K*rectDelta (k+1)))*B^4/(k+1:ℝ))
      atTop (𝓝 0) := by
    refine h.congr fun k => ?_
    ring
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h'
  change Tendsto (fun k : ℕ => Real.sqrt ((d*(2*rectBeta (k+1)+K*rectDelta (k+1)))*B^4/(k+1:ℝ)))
    atTop (𝓝 (Real.sqrt 0)) at hs
  simpa only [Real.sqrt_zero] using hs

/-- The sublinear exception counts supplied by Part A, normalized by blocklength. -/
theorem badPositions_ratio_tendsto_of_isBigO
    (p₀ : X₁ → ℝ) (q₀ : X₂ → ℝ) (p : (k : ℕ) → Fin (k+1) → X₁ → ℝ)
    (q : (k : ℕ) → Fin (k+1) → X₂ → ℝ) (ρ : ℝ)
    (h : (fun k => ((badPositions p₀ q₀ (p k) (q k) ρ).card:ℝ)) =O[atTop]
      (fun k => rectDelta (k+1))) :
    Tendsto (fun k => ((badPositions p₀ q₀ (p k) (q k) ρ).card:ℝ)/(k+1)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := isBigO_iff.1 h
  have ht : Tendsto (fun k : ℕ => C*rectDelta (k+1)/(k+1:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using noise_delta_ratio_tendsto.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun k => by positivity
  · filter_upwards [hC] with k hk
    have hδ : 0 ≤ rectDelta (k+1) := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    simp only [Real.norm_eq_abs,abs_of_nonneg hδ,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _)] at hk
    exact div_le_div_of_nonneg_right hk (by positivity)

variable {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- The conditional noise variance converges in mean under the original
retained message law, in each fixed direction. -/
theorem cell_noise_variance_limit (hW : ∀ a y, 0 < W.transition a y)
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
        (fun m => |rectNoiseVariance W (c.code k) u m-noiseDirectionalDispersion W p₀ q₀ u|))
      atTop (𝓝 0) := by
  let a := noiseDirectionalDispersion W p₀ q₀ u
  let C := projectedNoiseBound W u
  let d := (Fintype.card X₁:ℝ)+Fintype.card X₂
  let μ (k : ℕ) := prodDist (uniformPMF (r k).first) (uniformPMF (r k).second)
  let V (k : ℕ) := rectNoiseVariance W (c.code k) (A := (r k).first) (B := (r k).second) u
  let R (k : ℕ) := (∑ t, noiseDirectionalDispersion W (rectInput₁ (c.code k) (r k).first t)
    (rectInput₂ (c.code k) (r k).second t) u)/(k+1:ℝ)
  have hR : Tendsto R atTop (𝓝 a) :=
    retainedNoise_average_limit W hW p₀ q₀ hp₀ hq₀
      (fun k => rectInput₁ (c.code k) (r k).first)
      (fun k => rectInput₂ (c.code k) (r k).second)
      (fun k => rectInput₁_isPMF (c.code k) (r k).first (r k).first_nonempty)
      (fun k => rectInput₂_isPMF (c.code k) (r k).second (r k).second_nonempty) hbad u
  have hR' : Tendsto (fun k => |R k-a|) atTop (𝓝 0) := by
    simpa only [sub_self,Real.norm_eq_abs,abs_zero] using (hR.sub_const a).norm
  have hs := noise_concentration_scale_tendsto d KΦ C
  have hlim := hs.add hR'
  simp only [add_zero] at hlim
  have hμ (k : ℕ) : IsPMF (μ k) := by
    let : Nonempty (r k).first := (r k).first_nonempty.coe_sort
    let : Nonempty (r k).second := (r k).second_nonempty.coe_sort
    exact uniformPMF_isPMF.prodDist uniformPMF_isPMF
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun k => expect_nonneg (hμ k).nonneg (fun _ => abs_nonneg _))
  · filter_upwards [hb] with k hk
    have hδ : 0 ≤ rectDelta (k+1) := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have hβ : 0 ≤ rectBeta (k+1) :=
      pow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k+1 by omega))) _
    have hv := rectNoiseVariance_concentration W (c.code k) hW (r k).first_nonempty
      (r k).second_nonempty (Nat.succ_pos k) (P k) (S k) u hk.1 hk.2
      (add_nonneg (mul_nonneg (by norm_num) hβ) (mul_nonneg hKΦ hδ))
    have hm : expect (μ k) (V k) = R k := by
      simpa only [μ,V,R,Nat.cast_add,Nat.cast_one] using
        rectNoiseVariance_mean W (c.code k) (r k).first (r k).second u
    change expect (μ k) (fun m => |V k m-a|) ≤ _
    calc
      _ ≤ expect (μ k) (fun m => |V k m-expect (μ k) (V k)|+|expect (μ k) (V k)-a|) :=
        expect_mono (hμ k).nonneg (fun m => by
          rw [show V k m-a = (V k m-expect (μ k) (V k))+(expect (μ k) (V k)-a) by ring]
          exact abs_add_le _ _)
      _ = expect (μ k) (fun m => |V k m-expect (μ k) (V k)|)+|R k-a| := by
        rw [expect_add,expect_const (hμ k),hm]
      _ ≤ _ := by
        simpa only [μ,V,d,C,Nat.cast_add,Nat.cast_one] using
          add_le_add hv (le_rfl : |R k-a| ≤ |R k-a|)

end
end DMMAC
