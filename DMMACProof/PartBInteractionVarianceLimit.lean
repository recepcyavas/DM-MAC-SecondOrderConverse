import DMMACProof.PartBInteractionVarianceAverage
import DMMACProof.PositionAverages
import DMMACProof.OneUseDispersionContinuity
import DMMACProof.RectangleSequence

/-! The normalized interaction variance converges on average as in (gauss_var). -/

namespace DMMAC
open InfoTheory Filter Topology
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

private theorem directional_dispersion_continuousOn (W : Channel X₁ X₂ Y)
    (hW : ∀ x y, 0 < W.transition x y) (u : Fin 2 → ℝ) :
      ContinuousOn (fun p : (X₁ → ℝ) × (X₂ → ℝ) =>
        interactionDirectionalDispersion W p.1 p.2 u)
        {p | IsPMF p.1 ∧ IsPMF p.2} := by
  let D := (X₁ → ℝ) × (X₂ → ℝ)
  let S : Set D := {p | IsPMF p.1 ∧ IsPMF p.2}
  let f (i j : Fin 2) (p : D) :=
    interactionDispersion W p.1 p.2 (infoDensity W p.1 p.2) i j
  change ContinuousOn (fun p : D => ∑ i : Fin 2, u i*(∑ j : Fin 2, f i j p*u j)) S
  have hj (i j : Fin 2) : ContinuousOn (fun p : D => f i j p*u j) S :=
    (interactionDispersion_continuousOn W hW i j).mul continuousOn_const
  have hi (i : Fin 2) : ContinuousOn (fun p : D => ∑ j : Fin 2, f i j p*u j) S :=
    continuousOn_finsetSum (f := fun j (p : D) => f i j p*u j) univ (fun j _ => hj i j)
  exact continuousOn_finsetSum (f := fun i (p : D) => u i*(∑ j : Fin 2, f i j p*u j))
    univ (fun i _ => continuousOn_const.mul (hi i))

private theorem marginal_sup_distance_le_l2 {X : Type*} [Fintype X] (p q : X → ℝ) :
    Dist.dist p q ≤ pmfL2Distance p q := by
  apply (dist_pi_le_iff (Real.sqrt_nonneg _)).2
  intro x
  rw [Real.dist_eq]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (fun j _ => sq_nonneg (p j-q j)) (mem_univ x)

/-- The positionwise retained interaction variance approaches its value at
the optimizer if only a sublinear number of positions lie outside each fixed radius. -/
theorem retainedInteraction_average_limit (W : Channel X₁ X₂ Y)
    (hW : ∀ x y, 0 < W.transition x y) (p₀ : X₁ → ℝ) (q₀ : X₂ → ℝ)
    (hp₀ : IsPMF p₀) (hq₀ : IsPMF q₀)
    (p : (k : ℕ) → Fin (k+1) → X₁ → ℝ) (q : (k : ℕ) → Fin (k+1) → X₂ → ℝ)
    (hp : ∀ k t, IsPMF (p k t)) (hq : ∀ k t, IsPMF (q k t))
    (hbad : ∀ ρ > 0, Tendsto (fun k => ((badPositions p₀ q₀ (p k) (q k) ρ).card:ℝ)/(k+1))
      atTop (𝓝 0))
    (u : Fin 2 → ℝ) :
    Tendsto (fun k => (∑ t, interactionDirectionalDispersion W (p k t) (q k t) u)/(k+1:ℝ))
      atTop (𝓝 (interactionDirectionalDispersion W p₀ q₀ u)) := by
  let g (x : (X₁ → ℝ) × (X₂ → ℝ)) := interactionDirectionalDispersion W x.1 x.2 u
  let a := interactionDirectionalDispersion W p₀ q₀ u
  let b := (interactionTableBound W u)^2*(Fintype.card (X₁ × X₁):ℝ)*(Fintype.card (X₂ × X₂):ℝ)
  let D := {x : (X₁ → ℝ) × (X₂ → ℝ) | IsPMF x.1 ∧ IsPMF x.2}
  have hc : ContinuousWithinAt g D (p₀,q₀) :=
    directional_dispersion_continuousOn W hW u (p₀,q₀) ⟨hp₀,hq₀⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ,hρ,hcρ⟩ := Metric.continuousWithinAt_iff.1 hc (ε/2) (by positivity)
  let bad (k : ℕ) := badPositions p₀ q₀ (p k) (q k) (ρ/2)
  have ht : Tendsto (fun k => 2*b*(((bad k).card:ℝ)/(k+1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hbad (ρ/2) (half_pos hρ)).const_mul (2*b)
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with k hk
  let F (t : Fin (k+1)) := interactionDirectionalDispersion W (p k t) (q k t) u
  have hBound (t : Fin (k+1)) : |F t-a| ≤ 2*b := by
    refine (abs_sub _ _).trans ?_
    have h₁ : |F t| ≤ b := interactionDirectionalDispersion_abs_le W hW (hp k t) (hq k t) u
    have h₂ : |a| ≤ b := interactionDirectionalDispersion_abs_le W hW hp₀ hq₀ u
    linarith only [h₁,h₂]
  have hGood (t : Fin (k+1)) (htb : t ∉ bad k) : |F t-a| ≤ ε/2 := by
    have hpos : pmfL2Distance (p k t) p₀ + pmfL2Distance (q k t) q₀ ≤ ρ/2 := by
      simpa only [bad,badPositions,mem_filter,mem_univ,true_and,not_lt] using htb
    have hnear : Dist.dist (p k t,q k t) (p₀,q₀) < ρ := by
      rw [Prod.dist_eq,max_lt_iff]
      have h₁ := marginal_sup_distance_le_l2 (p k t) p₀
      have h₂ := marginal_sup_distance_le_l2 (q k t) q₀
      have hd₁ : 0 ≤ pmfL2Distance (p k t) p₀ := Real.sqrt_nonneg _
      have hd₂ : 0 ≤ pmfL2Distance (q k t) q₀ := Real.sqrt_nonneg _
      exact ⟨by linarith only [h₁,hd₂,hpos,hρ],by linarith only [h₂,hd₁,hpos,hρ]⟩
    have h := hcρ (x := (p k t,q k t)) ⟨hp k t,hq k t⟩ hnear
    rw [Real.dist_eq] at h
    exact h.le
  have h := finite_average_error (Nat.succ_pos k) F a (2*b) (ε/2) (half_pos hε).le
    (bad k) hBound hGood
  rw [Real.dist_eq]
  have h' : |(∑ t, F t)/(k+1:ℝ)-a| ≤ ε/2+2*b*(((bad k).card:ℝ)/(k+1:ℝ)) := by
    simpa only [Nat.cast_succ] using h
  exact h'.trans_lt (by linarith only [hk])

theorem rectDelta_ratio_tendsto :
    Tendsto (fun k : ℕ => rectDelta (k+1)/(k+1:ℝ)) atTop (𝓝 0) := by
  refine (rectEta_tendsto_zero.comp (tendsto_add_atTop_nat 1)).congr (fun k => ?_)
  change rectEta (k+1) = rectDelta (k+1)/(k+1:ℝ)
  rw [← n_mul_rectEta]
  push_cast
  field_simp

variable {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- The averaged variance conclusion of Lemma 10. The negligible input energy
is the conclusion of Lemma 8; the position and partition bounds are from Part A. -/
theorem cell_interaction_variance_limit (hW : ∀ x y, 0 < W.transition x y)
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
          atTop (𝓝 0))
    (henergy : Tendsto (fun k => (
      expect (retainedJoint W (c.code k) (r k).first (r k).second)
        (fun z => cellInputEnergy ((P k).part z.1.1) (fun i => (c.code k).enc₁ i.val)
          (rectInput₁ (c.code k) (r k).first)) +
      expect (retainedJoint W (c.code k) (r k).first (r k).second)
        (fun z => cellInputEnergy ((S k).part z.1.2) (fun i => (c.code k).enc₂ i.val)
          (rectInput₂ (c.code k) (r k).second)))/(k+1:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k => expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
      (retainedPairTags (P k) (S k))) (fun l =>
      |interactionCellVariance W (c.code k) l.1.val l.2.val u -
        interactionDirectionalDispersion W p₀ q₀ u|)) atTop (𝓝 0) := by
  let a := interactionDirectionalDispersion W p₀ q₀ u
  let C := (interactionTableBound W u)^2 *
    Real.sqrt ((Fintype.card (X₁ × X₁):ℝ)*Fintype.card (X₂ × X₂))
  let D := 3*(interactionTableBound W u)^2*(Fintype.card (X₁ × X₁):ℝ)*(Fintype.card (X₂ × X₂):ℝ)
  let d := (Fintype.card X₁:ℝ)+Fintype.card X₂
  let R (k : ℕ) := interactionRetainedDiagonal W (c.code k) (r k).first (r k).second u
  have hR : Tendsto R atTop (𝓝 a) := by
    simpa only [R,interactionRetainedDiagonal,Nat.cast_add,Nat.cast_one] using
      retainedInteraction_average_limit W hW p₀ q₀ hp₀ hq₀
        (fun k => rectInput₁ (c.code k) (r k).first)
        (fun k => rectInput₂ (c.code k) (r k).second)
        (fun k => rectInput₁_isPMF (c.code k) (r k).first (r k).first_nonempty)
        (fun k => rectInput₂_isPMF (c.code k) (r k).second (r k).second_nonempty) hbad u
  have hR' : Tendsto (fun k => |R k-a|) atTop (𝓝 0) := by
    simpa only [sub_self,Real.norm_eq_abs,abs_zero] using (hR.sub_const a).norm
  have hscale : Tendsto (fun k => D*Real.sqrt (d*(2*KΦ*rectDelta (k+1))/(k+1:ℝ))) atTop (𝓝 0) := by
    have h := rectDelta_ratio_tendsto.const_mul (d*(2*KΦ))
    have hs := (Real.continuous_sqrt.continuousAt.tendsto.comp h).const_mul D
    simpa only [Function.comp_apply,mul_zero,Real.sqrt_zero,mul_div_assoc,mul_assoc] using hs
  have hfinal := ((henergy.const_mul C).add hscale).add hR'
  simp only [mul_zero,add_zero] at hfinal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfinal
  · exact Eventually.of_forall fun k => expect_nonneg
      ((retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty).dist _).nonneg
      (fun _ => abs_nonneg _)
  · filter_upwards [hb] with k hk
    let p := InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
      (retainedPairTags (P k) (S k))
    have hp : IsPMF p := (retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty).dist _
    let V (l : (P k).parts × (S k).parts) := interactionCellVariance W (c.code k) l.1.val l.2.val u
    let Q (l : (P k).parts × (S k).parts) := interactionCellDiagonal W (c.code k) l.1.val l.2.val u
    have h₁ := interactionCellVariance_offdiag_bound W hW (c.code k)
      (r k).first_nonempty (r k).second_nonempty (P k) (S k) u
    have h₂ := interactionCellDiagonal_mean_error W hW (c.code k) (Nat.succ_pos k)
      (r k).first_nonempty (r k).second_nonempty (P k) (S k) u hKΦ hk.1 hk.2
    change expect p (fun l => |V l-a|) ≤ _
    calc
      _ ≤ expect p (fun l => |V l-Q l|+|Q l-R k|+|R k-a|) := expect_mono hp.nonneg fun l => by
        rw [show V l-a = ((V l-Q l)+(Q l-R k))+(R k-a) by ring]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = expect p (fun l => |V l-Q l|)+expect p (fun l => |Q l-R k|)+|R k-a| := by
        rw [expect_add,expect_add,expect_const hp]
      _ ≤ _ := by
        simpa only [Nat.cast_add,Nat.cast_one,mul_div_assoc] using
          add_le_add (add_le_add h₁ h₂) (le_rfl : |R k-a| ≤ |R k-a|)

end
end DMMAC
