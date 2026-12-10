import DMMACProof.AdderConverseReduction
import DMMACProof.PartBNoiseVarianceCF
import DMMACProof.SmoothedDensityComparison

/-! Part B noise with the information density fixed at the optimizer. -/
namespace DMMAC
open InfoTheory Filter Topology Asymptotics
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y]
variable {W : Channel Bool Bool Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}
variable {n M₁ M₂ : ℕ} {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def fixedNoiseLetter (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (u : Fin 2 → ℝ) (a : Bool × Bool) (y : Y) : ℝ :=
  ∑ i, u i*(infoDensity W p q (a,y) i-expect (W.transition a) (fun z => infoDensity W p q (a,z) i))

def fixedRectNoiseRaw (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (z : RectangleObservation A B Y n) (i : Fin 2) : ℝ :=
  ∑ t, let a := (c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t)
    infoDensity W p q (a,z.2 t) i-expect (W.transition a) (fun y => infoDensity W p q (a,y) i)

def fixedRectNoiseCF (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (u : Fin 2 → ℝ) (m : A × B) : ℂ :=
  expectComplex (W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val))
    (fun y => cf ((∑ i, u i*fixedRectNoiseRaw W p q c (m,y) i)/Real.sqrt (n:ℝ)))

def fixedRectNoiseVariance (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (u : Fin 2 → ℝ) (m : A × B) : ℝ :=
  (∑ t, projectedNoiseRow W p q u (c.enc₁ m.1.val t,c.enc₂ m.2.val t))/(n:ℝ)

private def fixedNoiseBound (W : Channel Bool Bool Y) (p q : Bool → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  ∑ z : (Bool × Bool) × Y, |fixedNoiseLetter W p q u z.1 z.2|

private theorem fixedNoiseBound_nonneg (W : Channel Bool Bool Y) (p q : Bool → ℝ) (u : Fin 2 → ℝ) :
    0 ≤ fixedNoiseBound W p q u :=
  sum_nonneg (fun _ _ => abs_nonneg _)

private theorem fixedNoiseLetter_abs_le (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (u : Fin 2 → ℝ) (a : Bool × Bool) (y : Y) :
    |fixedNoiseLetter W p q u a y| ≤ fixedNoiseBound W p q u :=
  single_le_sum (fun z _ => abs_nonneg (fixedNoiseLetter W p q u z.1 z.2)) (mem_univ (a,y))

private theorem fixedNoiseLetter_mean (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (u : Fin 2 → ℝ) (a : Bool × Bool) :
    expect (W.transition a) (fixedNoiseLetter W p q u a) = 0 := by
  unfold fixedNoiseLetter
  rw [expect_sum]
  apply sum_eq_zero
  intro i _
  rw [expect_const_mul,expect_sub,expect_const (W.stochastic a),sub_self,mul_zero]

private theorem fixedNoiseRow_nonneg (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (u : Fin 2 → ℝ) (a : Bool × Bool) : 0 ≤ projectedNoiseRow W p q u a :=
  expect_nonneg (W.stochastic a).nonneg (fun _ => sq_nonneg _)

private theorem fixedNoiseRow_abs_le (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (u : Fin 2 → ℝ) (a : Bool × Bool) : |projectedNoiseRow W p q u a| ≤ (fixedNoiseBound W p q u)^2 := by
  rw [abs_of_nonneg (fixedNoiseRow_nonneg W p q u a)]
  change expect (W.transition a) (fun y => (fixedNoiseLetter W p q u a y)^2) ≤ _
  rw [← expect_const (W.stochastic a) ((fixedNoiseBound W p q u)^2)]
  exact expect_mono (W.stochastic a).nonneg (fun y => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (fixedNoiseLetter_abs_le W p q u a y) 2)

private theorem fixedRectNoiseVariance_nonneg (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (u : Fin 2 → ℝ) (m : A × B) :
    0 ≤ fixedRectNoiseVariance W p q c u m :=
  div_nonneg (sum_nonneg (fun _ _ => fixedNoiseRow_nonneg W p q u _)) (Nat.cast_nonneg _)

theorem fixedRectNoiseCF_expect_retained (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (u : Fin 2 → ℝ) (v : ℝ) :
    expect (retainedJoint W c A B) (fun z => ‖fixedRectNoiseCF W p q c u z.1-gaussianCF v‖) =
      expect (prodDist (uniformPMF A) (uniformPMF B)) (fun m =>
        ‖fixedRectNoiseCF W p q c u m-gaussianCF v‖) := by
  rw [retainedJoint,finite_joint_expect]
  simp_rw [expect_const (W.blockLaw_isPMF _ _)]

private theorem fixedRectNoiseCF_approx (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (hn : 0 < n)
    (u : Fin 2 → ℝ) (m : A × B) (hsize : fixedNoiseBound W p q u ≤ Real.sqrt (n:ℝ)) :
    ‖fixedRectNoiseCF W p q c u m - gaussianCF (fixedRectNoiseVariance W p q c u m)‖ ≤
      (2*Real.exp 1*(fixedNoiseBound W p q u)^3)/Real.sqrt (n:ℝ) := by
  let a (t : Fin n) := (c.enc₁ m.1.val t,c.enc₂ m.2.val t)
  have he (y : Fin n → Y) : (∑ i, u i*fixedRectNoiseRaw W p q c (m,y) i) =
      ∑ t, fixedNoiseLetter W p q u (a t) (y t) := by
    simp only [fixedRectNoiseRaw,fixedNoiseLetter,mul_sum]
    rw [sum_comm]
  unfold fixedRectNoiseCF
  simp_rw [he]
  have hproduct : W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val) =
      prodPMF (fun t => W.transition (a t)) := by
    funext y
    exact W.blockLaw_eq_prod _ _ y
  rw [hproduct]
  have h := normalized_noise_char hn (fun t => W.transition (a t)) (fun _ => W.stochastic _)
    (fun t => fixedNoiseLetter W p q u (a t)) (fun t => fixedNoiseLetter_mean W p q u (a t))
    (fixedNoiseBound_nonneg W p q u) hsize (fun t y => fixedNoiseLetter_abs_le W p q u (a t) y)
  simpa only [fixedRectNoiseVariance,projectedNoiseRow,fixedNoiseLetter,a,
    gaussianCF,Complex.ofReal_div,Complex.ofReal_ofNat,neg_div] using h

private theorem fixedRectNoiseVariance_mean (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (u : Fin 2 → ℝ) :
    expect (prodDist (uniformPMF A) (uniformPMF B)) (fixedRectNoiseVariance W p q c u) =
      (∑ t, expect (prodDist (rectInput₁ c A t) (rectInput₂ c B t)) (projectedNoiseRow W p q u))/(n:ℝ) := by
  let μ := prodDist (uniformPMF A) (uniformPMF B)
  have he (t : Fin n) : expect μ (fun z : A × B =>
      projectedNoiseRow W p q u (c.enc₁ z.1.val t,c.enc₂ z.2.val t)) =
      expect (prodDist (rectInput₁ c A t) (rectInput₂ c B t)) (projectedNoiseRow W p q u) := by
    let f := projectedNoiseRow W p q u
    let k := fun z : A × B => (c.enc₁ z.1.val t,c.enc₂ z.2.val t)
    have hd : InfoTheory.dist μ k = prodDist (rectInput₁ c A t) (rectInput₂ c B t) := by
      funext a
      rcases a with ⟨i,j⟩
      exact dist_prodDist_pair (uniformPMF A) (uniformPMF B)
        (fun m : A => c.enc₁ m.val t) (fun m : B => c.enc₂ m.val t) i j
    change expect μ (fun z => f (k z)) = expect (prodDist (rectInput₁ c A t) (rectInput₂ c B t)) f
    rw [← hd]
    simpa only [expect,mul_comm] using (sum_dist_mul μ k f).symm
  change expect μ (fun z => (∑ t, projectedNoiseRow W p q u
    (c.enc₁ z.1.val t,c.enc₂ z.2.val t))/(n:ℝ)) = _
  simp only [div_eq_inv_mul,expect_const_mul,expect_sum]
  exact congrArg (fun x => (n:ℝ)⁻¹*x) (sum_congr rfl (fun t _ => he t))

private theorem expect_div_fixed {T : Type*} [Fintype T] (p f : T → ℝ) (a : ℝ) :
    expect p (fun z => f z/a) = expect p f/a := by
  simp only [div_eq_inv_mul,expect_const_mul]

private theorem fixedRectNoiseVariance_concentration (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty) (hn : 0 < n)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B)) (u : Fin 2 → ℝ)
    {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ : ℝ}
    (hb₁ : CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P)
    (hb₂ : CodebookPartitionBounds n (fun i : B => c.enc₂ i.val) (rectInput₂ c B) L₂ KH KΦ S)
    (hs : 0 ≤ 2*rectBeta n+KΦ*rectDelta n) :
    let μ := prodDist (uniformPMF A) (uniformPMF B)
    let V := fixedRectNoiseVariance W p q c (A := A) (B := B) u
    expect μ (fun m => |V m-expect μ V|) ≤
      Real.sqrt ((4*(2*rectBeta n+KΦ*rectDelta n))*(fixedNoiseBound W p q u)^4/(n:ℝ)) := by
  intro μ V
  let : Nonempty A := hA.coe_sort
  let : Nonempty B := hB.coe_sort
  let ψ (_t : Fin n) (a b : Bool) := projectedNoiseRow W p q u (a,b)
  let C := fixedNoiseBound W p q u
  let F (m : A × B) := ∑ t, ψ t (c.enc₁ m.1.val t) (c.enc₂ m.2.val t)
  have hf (m : A × B) : V m = F m/(n:ℝ) := rfl
  have htable (dA : DecidableEq A) (dB : DecidableEq B) :
      letI : DecidableEq A := dA
      letI : DecidableEq B := dB
      ∀ (P' : Finpartition (univ : Finset A)) (S' : Finpartition (univ : Finset B)),
        CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P' →
        CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S' →
        expect μ (fun m => |F m-expect μ F|) ≤
          Real.sqrt ((4*(2*rectBeta n+KΦ*rectDelta n))*∑ _t : Fin n, (C^2)^2) := by
    have hdA : dA = Classical.decEq A := Subsingleton.elim _ _
    have hdB : dB = Classical.decEq B := Subsingleton.elim _ _
    subst dA
    subst dB
    intro P' S' hP hS
    have h := codebook_table_concentration P' S' (fun i : A => c.enc₁ i.val) (fun j : B => c.enc₂ j.val)
      (rectInput₁ c A) (rectInput₂ c B) ψ (fun _ => C^2)
      (fun _ a b => fixedNoiseRow_abs_le W p q u (a,b)) hP hS hs
    simpa only [Fintype.card_bool,Nat.cast_ofNat,show (2:ℝ)+2=4 by norm_num] using h
  have h := htable (inferInstance : DecidableEq A) (inferInstance : DecidableEq B) P S hb₁ hb₂
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  change expect μ (fun m => |F m-expect μ F|) ≤ _ at h
  simp only [← pow_mul,show (2:ℕ)*2=4 by decide,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hfluct : expect μ (fun m => |V m-expect μ V|) =
      expect μ (fun m => |F m-expect μ F|)/(n:ℝ) := by
    rw [show V = (fun m => F m/(n:ℝ)) from funext hf,expect_div_fixed]
    simp only [← sub_div,abs_div,abs_of_pos hN,expect_div_fixed]
  rw [hfluct]
  refine (div_le_div_of_nonneg_right h hN.le).trans_eq ?_
  let D := 4*(2*rectBeta n+KΦ*rectDelta n)*C^4
  have hD : 0 ≤ D := by dsimp [D]; positivity
  change Real.sqrt ((4*(2*rectBeta n+KΦ*rectDelta n))*((n:ℝ)*C^4))/(n:ℝ) = Real.sqrt (D/(n:ℝ))
  rw [show (4*(2*rectBeta n+KΦ*rectDelta n))*((n:ℝ)*C^4) = (n:ℝ)*D by dsimp [D]; ring,
    Real.sqrt_mul hN.le,Real.sqrt_div hD (n:ℝ)]
  have hsqrt : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hN
  apply (div_eq_div_iff hN.ne' hsqrt.ne').2
  calc
    _ = Real.sqrt D * (Real.sqrt (n:ℝ))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hN.le]

theorem smoothedRectScale_ratio_tendsto :
    Tendsto (fun k : ℕ => smoothedRectScale (k+1)/(k+1:ℝ)) atTop (𝓝 0) := by
  have h := (log_pow_over_rpow_tendsto 3 (r := 1/2) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun k : ℕ => (Real.log ((k+1:ℕ):ℝ))^3/(((k+1:ℕ):ℝ)^(1/2:ℝ))) atTop (𝓝 0) at h
  simp only [← Real.sqrt_eq_rpow] at h
  refine h.congr (fun k => ?_)
  let N : ℝ := (k+1:ℕ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hcast : (k+1:ℝ) = N := by simp [N]
  rw [hcast]
  change (Real.log N)^3/Real.sqrt N = (Real.sqrt N*(Real.log N)^2*Real.log N)/N
  apply (div_eq_div_iff hs.ne' hN.ne').2
  calc
    _ = (Real.log N)^3*(Real.sqrt N)^2 := by rw [Real.sq_sqrt hN.le]
    _ = _ := by ring

theorem smoothed_badPositions_ratio
    (p q : Bool → ℝ) (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (ρ : ℝ)
    (h : (fun k => ((badPositions p q (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)) =O[atTop]
          (fun k => smoothedRectScale (k+1))) :
    Tendsto (fun k => ((badPositions p q (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)/(k+1:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := isBigO_iff.1 h
  have ht : Tendsto (fun k : ℕ => C*smoothedRectScale (k+1)/(k+1:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,mul_div_assoc] using smoothedRectScale_ratio_tendsto.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun k => by positivity
  · filter_upwards [hC] with k hk
    simp only [Real.norm_eq_abs,abs_of_nonneg (smoothedRectScale_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _)] at hk
    exact div_le_div_of_nonneg_right hk (by positivity)

private theorem fixedNoise_coord_distance_le (p q : Bool → ℝ) :
    Dist.dist p q ≤ pmfL2Distance p q := by
  apply (dist_pi_le_iff (Real.sqrt_nonneg _)).2
  intro a
  rw [Real.dist_eq]
  exact pmfL2Distance_abs_le p q a

private theorem fixed_noise_average_limit (W : Channel Bool Bool Y) {p q : Bool → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (u : Fin 2 → ℝ)
    (p' q' : (k : ℕ) → Fin (k+1) → Bool → ℝ)
    (hp' : ∀ k t, IsPMF (p' k t)) (hq' : ∀ k t, IsPMF (q' k t))
    (hbad : ∀ ρ > 0,
      Tendsto (fun k => ((badPositions p q (p' k) (q' k) ρ).card:ℝ)/(k+1:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k => (∑ t, expect (prodDist (p' k t) (q' k t)) (projectedNoiseRow W p q u))/(k+1:ℝ))
      atTop (𝓝 (noiseDirectionalDispersion W p q u)) := by
  let C := (fixedNoiseBound W p q u)^2
  let f (x : (Bool → ℝ) × (Bool → ℝ)) := expect (prodDist x.1 x.2) (projectedNoiseRow W p q u)
  let a := noiseDirectionalDispersion W p q u
  have ha : a = f (p,q) := noiseDirectionalDispersion_eq_rows W p q u
  have hf : Continuous f := by
    dsimp [f,expect,prodDist]
    fun_prop
  have hbound {p₀ q₀ : Bool → ℝ} (hp₀ : IsPMF p₀) (hq₀ : IsPMF q₀) : |f (p₀,q₀)| ≤ C := by
    have hμ := hp₀.prodDist hq₀
    have hf₀ : 0 ≤ f (p₀,q₀) := expect_nonneg hμ.nonneg (fixedNoiseRow_nonneg W p q u)
    rw [abs_of_nonneg hf₀]
    change expect (prodDist p₀ q₀) (projectedNoiseRow W p q u) ≤ C
    rw [← expect_const hμ C]
    exact expect_mono hμ.nonneg (fun x => (le_abs_self _).trans (fixedNoiseRow_abs_le W p q u x))
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨ρ,hρ,hloc⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := (p,q))) (e/2) (half_pos he)
  let bad (k : ℕ) := badPositions p q (p' k) (q' k) (ρ/2)
  have ht : Tendsto (fun k => 2*C*(((bad k).card:ℝ)/(k+1:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hbad (ρ/2) (half_pos hρ)).const_mul (2*C)
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos he))] with k hk
  let F (t : Fin (k+1)) := f (p' k t,q' k t)
  have hB (t : Fin (k+1)) : |F t-a| ≤ 2*C := by
    rw [ha]
    exact (abs_sub _ _).trans ((add_le_add (hbound (hp' k t) (hq' k t)) (hbound hp hq)).trans_eq (by ring))
  have hgood (t : Fin (k+1)) (htb : t ∉ bad k) : |F t-a| ≤ e/2 := by
    have hs : pmfL2Distance (p' k t) p+pmfL2Distance (q' k t) q ≤ ρ/2 := by
      simpa only [bad,badPositions,mem_filter,mem_univ,true_and,not_lt] using htb
    have hdist : dist (p' k t,q' k t) (p,q) < ρ := by
      rw [Prod.dist_eq,max_lt_iff]
      change Dist.dist (p' k t) p < ρ ∧ Dist.dist (q' k t) q < ρ
      have h₁ := fixedNoise_coord_distance_le (p' k t) p
      have h₂ := fixedNoise_coord_distance_le (q' k t) q
      have hd₁ : 0 ≤ pmfL2Distance (p' k t) p := Real.sqrt_nonneg _
      have hd₂ : 0 ≤ pmfL2Distance (q' k t) q := Real.sqrt_nonneg _
      exact ⟨by linarith only [h₁,hd₂,hs,hρ],by linarith only [h₂,hd₁,hs,hρ]⟩
    rw [ha,← Real.dist_eq]
    exact (hloc hdist).le
  have h := finite_average_error (Nat.succ_pos k) F a (2*C) (e/2) (half_pos he).le
    (bad k) hB hgood
  simp only [Nat.cast_succ] at h
  rw [Real.dist_eq]
  exact h.trans_lt (by linarith only [hk])

private theorem smoothed_noise_concentration_tendsto (K C : ℝ) :
    Tendsto (fun k : ℕ => Real.sqrt ((4*(2*rectBeta (k+1)+K*smoothedRectScale (k+1)))*C^4/(k+1:ℝ)))
      atTop (𝓝 0) := by
  have hβ := (log_pow_over_rpow_tendsto 5 (r := 1) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun k : ℕ => (Real.log ((k+1:ℕ):ℝ))^5/(((k+1:ℕ):ℝ)^(1:ℝ))) atTop (𝓝 0) at hβ
  have hβ' : Tendsto (fun k : ℕ => rectBeta (k+1)/(k+1:ℝ)) atTop (𝓝 0) := by
    simpa only [rectBeta,Real.rpow_one,Nat.cast_add,Nat.cast_one] using hβ
  have h := ((hβ'.const_mul 2).add (smoothedRectScale_ratio_tendsto.const_mul K)).const_mul (4*C^4)
  simp only [mul_zero,add_zero] at h
  have ht : Tendsto (fun k : ℕ => (4*(2*rectBeta (k+1)+K*smoothedRectScale (k+1)))*C^4/(k+1:ℝ))
      atTop (𝓝 0) := h.congr fun k => by ring
  simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp ht

private theorem adder_fixed_noise_variance
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) (u : Fin 2 → ℝ)
    {KH KΦ : ℝ} (hKΦ : 0 ≤ KΦ) (hb : AdderPartitionsGood p q c r P S KH KΦ)
    (hbad : ∀ ρ > 0,
      Tendsto (fun k => ((badPositions p q (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)/(k+1:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun k =>
      expect (prodDist (uniformPMF (r k).first) (uniformPMF (r k).second))
        (fun m => |fixedRectNoiseVariance W p q (c.code k) u m-noiseDirectionalDispersion W p q u|))
      atTop (𝓝 0) := by
  let a := noiseDirectionalDispersion W p q u
  let C := fixedNoiseBound W p q u
  let μ (k : ℕ) := prodDist (uniformPMF (r k).first) (uniformPMF (r k).second)
  let V (k : ℕ) := fixedRectNoiseVariance W p q (c.code k) (A := (r k).first) (B := (r k).second) u
  let R (k : ℕ) := (∑ t, expect (prodDist (rectInput₁ (c.code k) (r k).first t)
    (rectInput₂ (c.code k) (r k).second t)) (projectedNoiseRow W p q u))/(k+1:ℝ)
  have hR : Tendsto R atTop (𝓝 a) :=
    fixed_noise_average_limit W hp hq u
      (fun k => rectInput₁ (c.code k) (r k).first) (fun k => rectInput₂ (c.code k) (r k).second)
      (fun k => rectInput₁_isPMF (c.code k) (r k).first (r k).first_nonempty)
      (fun k => rectInput₂_isPMF (c.code k) (r k).second (r k).second_nonempty) hbad
  have hR' : Tendsto (fun k => |R k-a|) atTop (𝓝 0) := by
    simpa only [sub_self,Real.norm_eq_abs,abs_zero] using (hR.sub_const a).norm
  have hlim := (smoothed_noise_concentration_tendsto KΦ C).add hR'
  simp only [add_zero] at hlim
  have hμ (k : ℕ) : IsPMF (μ k) := by
    let : Nonempty (r k).first := (r k).first_nonempty.coe_sort
    let : Nonempty (r k).second := (r k).second_nonempty.coe_sort
    exact uniformPMF_isPMF.prodDist uniformPMF_isPMF
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun k => expect_nonneg (hμ k).nonneg (fun _ => abs_nonneg _))
  · filter_upwards [hb] with k hk
    have hδ : 0 ≤ rectDelta (k+1) := mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    have hβ : 0 ≤ rectBeta (k+1) := pow_nonneg (Real.log_natCast_nonneg (k+1)) _
    have hlog := Real.log_natCast_nonneg (k+1)
    have hv := fixedRectNoiseVariance_concentration W p q (c.code k) (r k).first_nonempty
      (r k).second_nonempty (Nat.succ_pos k) (P k) (S k) u hk.1 hk.2
      (add_nonneg (mul_nonneg (by norm_num) hβ) (mul_nonneg (mul_nonneg hKΦ hlog) hδ))
    have hm : expect (μ k) (V k) = R k := by
      simpa only [μ,V,R,Nat.cast_add,Nat.cast_one] using
        fixedRectNoiseVariance_mean W p q (c.code k) (r k).first (r k).second u
    change expect (μ k) (fun m => |V k m-a|) ≤ _
    calc
      _ ≤ expect (μ k) (fun m => |V k m-expect (μ k) (V k)|+|expect (μ k) (V k)-a|) :=
        expect_mono (hμ k).nonneg (fun m => by
          rw [show V k m-a = (V k m-expect (μ k) (V k))+(expect (μ k) (V k)-a) by ring]
          exact abs_add_le _ _)
      _ = expect (μ k) (fun m => |V k m-expect (μ k) (V k)|)+|R k-a| := by
        rw [expect_add,expect_const (hμ k),hm]
      _ ≤ _ := by
        have he : (KΦ*Real.log (k+1:ℕ))*rectDelta (k+1) = KΦ*smoothedRectScale (k+1) := by
          unfold smoothedRectScale
          ring
        rw [he] at hv
        simpa only [μ,V,C,Nat.cast_add,Nat.cast_one] using
          add_le_add hv (le_rfl : |R k-a| ≤ |R k-a|)

/-- The fixed optimizer's projected channel noise has the limiting scalar
Gaussian factor in mean under the actual retained message law. -/
theorem adder_fixed_noise_cf
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) (u : Fin 2 → ℝ)
    {KH KΦ : ℝ} (hKΦ : 0 ≤ KΦ) (hb : AdderPartitionsGood p q c r P S KH KΦ)
    (hbad : ∀ ρ > 0, (fun k => ((badPositions p q (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)) =O[atTop]
          (fun k => smoothedRectScale (k+1))) :
    Tendsto (fun k =>
      expect (prodDist (uniformPMF (r k).first) (uniformPMF (r k).second))
        (fun m => ‖fixedRectNoiseCF W p q (c.code k) u m-gaussianCF (noiseDirectionalDispersion W p q u)‖))
      atTop (𝓝 0) := by
  let a := noiseDirectionalDispersion W p q u
  let C := fixedNoiseBound W p q u
  let μ (k : ℕ) := prodDist (uniformPMF (r k).first) (uniformPMF (r k).second)
  let V (k : ℕ) := fixedRectNoiseVariance W p q (c.code k) (A := (r k).first) (B := (r k).second) u
  let φ (k : ℕ) := fixedRectNoiseCF W p q (c.code k) (A := (r k).first) (B := (r k).second) u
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
  have hV := adder_fixed_noise_variance c r P S hp hq u hKΦ hb
    (fun ρ hρ => smoothed_badPositions_ratio p q c r ρ (hbad ρ hρ))
  have hUpper := hδ.add (hV.const_mul (1/2:ℝ))
  simp only [mul_zero,add_zero] at hUpper
  have hμ (k : ℕ) : IsPMF (μ k) := by
    let : Nonempty (r k).first := (r k).first_nonempty.coe_sort
    let : Nonempty (r k).second := (r k).second_nonempty.coe_sort
    exact uniformPMF_isPMF.prodDist uniformPMF_isPMF
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
  · exact Eventually.of_forall (fun k => expect_nonneg (hμ k).nonneg (fun _ => norm_nonneg _))
  · filter_upwards [hSize] with k hk
    have h₁ (m : (r k).first × (r k).second) : ‖φ k m-gaussianCF (V k m)‖ ≤ δ k := by
      have h := fixedRectNoiseCF_approx W p q (c.code k) (Nat.succ_pos k) u m
        (by simpa only [C,Nat.cast_add,Nat.cast_one] using hk)
      simpa only [φ,V,δ,C,Nat.cast_add,Nat.cast_one] using h
    have ha : 0 ≤ a := noiseDirectionalDispersion_nonneg W hp hq u
    have h₂ (m : (r k).first × (r k).second) :
        ‖φ k m-gaussianCF a‖ ≤ δ k+(1/2:ℝ)*|V k m-a| := by
      rw [show φ k m-gaussianCF a = (φ k m-gaussianCF (V k m))+
        (gaussianCF (V k m)-gaussianCF a) by ring]
      refine (norm_add_le _ _).trans (add_le_add (h₁ m) ?_)
      exact (gaussianCF_nonexpansive (fixedRectNoiseVariance_nonneg W p q (c.code k) u m) ha).trans_eq (by ring)
    change expect (μ k) (fun m => ‖φ k m-gaussianCF a‖) ≤
      δ k+(1/2:ℝ)*expect (μ k) (fun m => |V k m-a|)
    exact (expect_mono (hμ k).nonneg h₂).trans_eq (by rw [expect_add,expect_const (hμ k),expect_const_mul])

end
end DMMAC

