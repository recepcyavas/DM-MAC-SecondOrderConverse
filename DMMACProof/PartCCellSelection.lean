import DMMACProof.PartCCellSelectionFinite

/-! Selection of a cell pair with a good probability of success and a Gaussian weak limit. -/

namespace DMMAC
open Finset hiding expect
open InfoTheory Filter MeasureTheory BoundedContinuousFunction
open scoped BigOperators Topology ENNReal RealInnerProductSpace InnerProductSpace
open Classical
noncomputable section

theorem norm_cf_sub_le (a b : ℝ) : ‖cf a - cf b‖ ≤ |a-b| := by
  have h : cf a - cf b = cf b * (cf (a-b)-1) := by
    unfold cf
    rw [mul_sub,mul_one,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h,norm_mul,norm_cf,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

section WeakLimit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- On a bounded observation set the character has a uniform modulus. Outside
that set its difference is bounded by two. -/
private theorem charFun_dist_bound (μ : ProbabilityMeasure E) (u v : E) {R : ℝ}
    (hR : 0 ≤ R) :
    ‖charFun (μ : Measure E) u - charFun (μ : Measure E) v‖ ≤
      R * ‖u-v‖ + 2 * (μ : Measure E).real (Metric.closedBall 0 R)ᶜ := by
  let T : Set E := (Metric.closedBall 0 R)ᶜ
  have hT : MeasurableSet T := Metric.isClosed_closedBall.measurableSet.compl
  let f (x : E) : ℂ := innerProbChar u x - innerProbChar v x
  let K := R * ‖u-v‖
  have hK : 0 ≤ K := mul_nonneg hR (norm_nonneg _)
  have hf : Integrable f (μ : Measure E) :=
    ((innerProbChar u).integrable (μ := (μ : Measure E))).sub ((innerProbChar v).integrable (μ := (μ : Measure E)))
  have ht : Integrable (T.indicator (fun _ : E => (2:ℝ))) (μ : Measure E) :=
    (integrable_const 2).indicator hT
  have hbound (x : E) : ‖f x‖ ≤ K + T.indicator (fun _ : E => (2:ℝ)) x := by
    by_cases hx : x ∈ T
    · have h := norm_sub_le (innerProbChar u x) (innerProbChar v x)
      have hn (t : E) : ‖innerProbChar t x‖ = 1 := by
        simp [innerProbChar_apply,Complex.norm_exp_ofReal_mul_I]
      rw [hn,hn] at h
      rw [Set.indicator_of_mem hx]
      linarith only [h,hK]
    · have hxR : ‖x‖ ≤ R := by
        simpa [T,Metric.mem_closedBall,dist_zero_right] using hx
      rw [Set.indicator_of_notMem hx]
      change ‖f x‖ ≤ K + 0
      rw [add_zero]
      have he : f x = cf ⟪x,u⟫_ℝ - cf ⟪x,v⟫_ℝ := by simp [f,innerProbChar_apply,cf,mul_comm]
      rw [he]
      have hd := norm_cf_sub_le ⟪x,u⟫_ℝ ⟪x,v⟫_ℝ
      rw [← inner_sub_right] at hd
      exact hd.trans ((abs_real_inner_le_norm x (u-v)).trans
        (mul_le_mul_of_nonneg_right hxR (norm_nonneg _)))
  have hi : charFun (μ : Measure E) u - charFun (μ : Measure E) v =
      ∫ x, f x ∂(μ : Measure E) := by
    rw [charFun_eq_integral_innerProbChar,charFun_eq_integral_innerProbChar]
    exact (integral_sub ((innerProbChar u).integrable (μ := (μ : Measure E))) ((innerProbChar v).integrable (μ := (μ : Measure E)))).symm
  rw [hi]
  calc
    _ ≤ ∫ x, ‖f x‖ ∂(μ : Measure E) := norm_integral_le_integral_norm f
    _ ≤ ∫ x, K+T.indicator (fun _ : E => (2:ℝ)) x ∂(μ : Measure E) :=
      integral_mono hf.norm ((integrable_const K).add ht) hbound
    _ = _ := by
      rw [integral_add (integrable_const K) ht,integral_const,integral_indicator_const 2 hT]
      simp [T,K,smul_eq_mul,mul_comm]

variable {L : ℕ → Type*} [∀ n, Fintype (L n)]

private theorem mixture_charFun_tendsto (p : (n : ℕ) → L n → ℝ)
    (hp : ∀ n, IsPMF (p n)) (K : (n : ℕ) → L n → ProbabilityMeasure E)
    (ν : ProbabilityMeasure E)
    (h : ∀ u, Tendsto (fun n => expect (p n) (fun i =>
      ‖charFun (K n i : Measure E) u-charFun (ν : Measure E) u‖)) atTop (𝓝 0)) :
    ∀ u, Tendsto (fun n => charFun (finiteMixtureLaw (p n) (hp n) (K n) : Measure E) u)
      atTop (𝓝 (charFun (ν : Measure E) u)) := by
  intro u
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [(h u).eventually (gt_mem_nhds hε)] with n hn
  rw [dist_eq_norm,finiteMixtureLaw_charFun]
  let a := charFun (ν : Measure E) u
  have hs : ∑ i, (p n i : ℂ) = 1 := by exact_mod_cast (hp n).sum_eq_one
  have he : expectComplex (p n) (fun i => charFun (K n i : Measure E) u) - a =
      expectComplex (p n) (fun i => charFun (K n i : Measure E) u - a) := by
    simp only [expectComplex,mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]
  rw [he]
  exact (norm_expectComplex_le (hp n) _).trans_lt hn

private theorem choose_cell_at_level (p : (n : ℕ) → L n → ℝ)
    (hp : ∀ n, IsPMF (p n)) (K : (n : ℕ) → L n → ProbabilityMeasure E)
    (ν : ProbabilityMeasure E) (loss err : (n : ℕ) → L n → ℝ)
    (hloss : ∀ n i, 0 ≤ loss n i) (herr : ∀ n i, 0 ≤ err n i)
    {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (havge : ∀ n, expect (p n) (err n) ≤ ε)
    (hl : Tendsto (fun n => expect (p n) (loss n)) atTop (𝓝 0))
    (hc : ∀ u, Tendsto (fun n => expect (p n) (fun i =>
      ‖charFun (K n i : Measure E) u-charFun (ν : Measure E) u‖)) atTop (𝓝 0))
    (r η : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∀ᶠ n in atTop, ∃ i : L n, 0 < p n i ∧ err n i ≤ ε+η ∧
      loss n i ≤ η ∧ ∀ u ∈ Metric.closedBall (0 : E) r,
        ‖charFun (K n i : Measure E) u-charFun (ν : Measure E) u‖ ≤ η := by
  let δ := η/2
  let b := η/3
  have hδ : δ < 1 := by dsimp [δ]; linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hδ₀ : 0 < δ := by dsimp [δ]; positivity
  let M (n : ℕ) := (finiteMixtureLaw (p n) (hp n) (K n) : Measure E)
  let : ∀ n, IsProbabilityMeasure (M n) := fun n => inferInstanceAs
    (IsProbabilityMeasure (finiteMixtureLaw (p n) (hp n) (K n) : Measure E))
  have htight : IsTightMeasureSet (Set.range M) :=
    isTightMeasureSet_of_tendsto_charFun (continuous_charFun (μ := (ν : Measure E))).continuousAt
      (mixture_charFun_tendsto p hp K ν hc)
  have ht := tendsto_measure_compl_closedBall_of_isTightMeasureSet htight (0 : E)
  have ht₀ : 0 < ENNReal.ofReal (δ*b/4) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨R,hR,hRbound⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually (gt_mem_nhds ht₀))).exists
  let T : Set E := (Metric.closedBall 0 R)ᶜ
  have hT : MeasurableSet T := Metric.isClosed_closedBall.measurableSet.compl
  have htail (n : ℕ) : expect (p n) (fun i => (K n i : Measure E).real T) ≤ δ*b/4 := by
    rw [← finiteMixtureLaw_real _ (hp n) _ hT]
    have himage : M n ∈ Set.range M := ⟨n,rfl⟩
    have hle : M n T ≤ ⨆ μ ∈ Set.range M, μ T :=
      le_iSup_of_le (M n) (le_iSup (fun _ : M n ∈ Set.range M => M n T) himage)
    have hn : M n T ≤ ENNReal.ofReal (δ*b/4) := hle.trans hRbound.le
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
    simpa [Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ δ*b/4)] using hreal
  let U := Metric.closedBall (0 : E) r
  have hcν := (isCompact_closedBall (0 : E) r).uniformContinuousOn_of_continuous
    (continuous_charFun (μ := (ν : Measure E))).continuousOn
  obtain ⟨d,hd,hδν⟩ := Metric.uniformContinuousOn_iff.1 hcν b hb
  let a := min d (b/R)
  have ha : 0 < a := lt_min hd (div_pos hb (by linarith))
  obtain ⟨G,hsub,hfin,hcover⟩ := (isCompact_closedBall (0 : E) r).finite_cover_balls ha
  let F := hfin.toFinset
  have hcover' (u : E) (hu : u ∈ U) : ∃ z ∈ F, dist u z < a := by
    have hh : ∃ (z : E), ∃ (_ : z ∈ G), dist u z < a := by
      simpa only [Set.mem_iUnion,Metric.mem_ball] using hcover hu
    obtain ⟨z,hz,hzu⟩ := hh
    exact ⟨z,hfin.mem_toFinset.2 hz,hzu⟩
  let D (n : ℕ) (i : L n) (u : E) := ‖charFun (K n i : Measure E) u-charFun (ν : Measure E) u‖
  let s (n : ℕ) (i : L n) := loss n i + ∑ u ∈ F, D n i u
  have hs : Tendsto (fun n => expect (p n) (s n)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n => ∑ u ∈ F, expect (p n) (fun i => D n i u)) atTop (𝓝 0) := by
      simpa only [sum_const_zero] using
        (tendsto_finsetSum (s := F) (fun u _ => hc u))
    have hsend := hl.add hsum
    simpa only [s,expect_add,expect_sum,add_zero] using hsend
  filter_upwards [hs.eventually (gt_mem_nhds (show 0 < δ*b/2 by positivity))] with n hn
  let cost (i : L n) := s n i + 2*(K n i : Measure E).real T
  have hc₀ (i) : 0 ≤ cost i := by
    exact add_nonneg (add_nonneg (hloss n i) (sum_nonneg (fun _ _ => norm_nonneg _)))
      (mul_nonneg (by norm_num) measureReal_nonneg)
  have hcmean : expect (p n) cost ≤ δ*b := by
    have ht' := htail n
    change expect (p n) (fun i => s n i + 2*(K n i : Measure E).real T) ≤ _
    rw [expect_add,expect_const_mul]
    linarith only [hn,ht']
  have hg := cellCost_good_mass (hp n) cost hc₀ hb hcmean
  obtain ⟨i,hi,hgood,he⟩ := select_cell_of_mass (hp n) (fun i => cost i ≤ b)
    (err n) (herr n) hδ hg (havge n)
  have he' : ε/(1-δ) ≤ ε+η := by
    rw [div_le_iff₀ (sub_pos.mpr hδ)]
    dsimp [δ]
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη₁),
      mul_nonneg hη.le (sub_nonneg.mpr hε₁)]
  refine ⟨i,hi,he.trans he',?_,?_⟩
  · have ht₁ : 0 ≤ ∑ u ∈ F, D n i u := sum_nonneg (fun _ _ => norm_nonneg _)
    have ht₂ : 0 ≤ (K n i : Measure E).real T := measureReal_nonneg
    change loss n i+(∑ u ∈ F, D n i u)+2*(K n i : Measure E).real T ≤ b at hgood
    dsimp [b] at hgood
    linarith
  · intro u hu
    obtain ⟨v,hv,hav⟩ := hcover' u hu
    have hv' : v ∈ U := hsub (hfin.mem_toFinset.1 hv)
    have hdist : ‖u-v‖ < a := by simpa only [dist_eq_norm] using hav
    have hvν := hδν u hu v hv' (hav.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hvν
    have hfirst := charFun_dist_bound (K n i) u v (show 0 ≤ R by linarith)
    have hm : R * ‖u-v‖ ≤ b := by
      have hn' : ‖u-v‖ ≤ b/R := hdist.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (show 0 < R by linarith)] at hn'
      simpa only [mul_comm] using hn'
    have hlast : D n i v + 2*(K n i : Measure E).real T ≤ b := by
      have hsmall : D n i v ≤ ∑ t ∈ F, D n i t :=
        single_le_sum (fun t _ => norm_nonneg _) hv
      change loss n i+(∑ u ∈ F, D n i u)+2*(K n i : Measure E).real T ≤ b at hgood
      linarith only [hsmall,hgood,hloss n i]
    rw [show charFun (K n i : Measure E) u - charFun (ν : Measure E) u =
      (charFun (K n i : Measure E) u - charFun (K n i : Measure E) v) +
       ((charFun (K n i : Measure E) v - charFun (ν : Measure E) v) +
        (charFun (ν : Measure E) v - charFun (ν : Measure E) u)) by ring]
    apply (norm_add_le _ _).trans
    apply (add_le_add le_rfl (norm_add_le _ _)).trans
    rw [norm_sub_rev (charFun (ν : Measure E) v)]
    change ‖charFun (K n i : Measure E) u-charFun (K n i : Measure E) v‖ +
      (D n i v+‖charFun (ν : Measure E) u-charFun (ν : Measure E) v‖) ≤ η
    dsimp [b] at hlast hm hvν
    change _ ≤ R*‖u-v‖+2*(K n i : Measure E).real T at hfirst
    linarith only [hfirst,hm,hlast,hvν]

/-- Select cells with asymptotically no loss in the allowed probability of success
and a vanishing normalized size loss. The selected laws converge to the target
law even when that law is singular. -/
theorem select_cells_weak_limit (p : (n : ℕ) → L n → ℝ)
    (hp : ∀ n, IsPMF (p n)) (K : (n : ℕ) → L n → ProbabilityMeasure E)
    (ν : ProbabilityMeasure E) (loss err : (n : ℕ) → L n → ℝ)
    (hloss : ∀ n i, 0 ≤ loss n i) (herr : ∀ n i, 0 ≤ err n i)
    {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (havge : ∀ n, expect (p n) (err n) ≤ ε)
    (hl : Tendsto (fun n => expect (p n) (loss n)) atTop (𝓝 0))
    (hc : ∀ u, Tendsto (fun n => expect (p n) (fun i =>
      ‖charFun (K n i : Measure E) u-charFun (ν : Measure E) u‖)) atTop (𝓝 0)) :
    ∃ i : (n : ℕ) → L n,
      (∀ᶠ n in atTop, 0 < p n (i n)) ∧
      (∀ η > 0, ∀ᶠ n in atTop, err n (i n) ≤ ε+η) ∧
      Tendsto (fun n => loss n (i n)) atTop (𝓝 0) ∧
      Tendsto (fun n => K n (i n)) atTop (𝓝 ν) := by
  let tol (j : ℕ) := 1/((j:ℝ)+1)
  have htol : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let P (a n : ℕ) (i : L n) := 0 < p n i ∧ err n i ≤ ε + tol a ∧ loss n i ≤ tol a ∧
    ∀ u ∈ Metric.closedBall (0 : E) (a:ℝ),
      ‖charFun (K n i : Measure E) u-charFun (ν : Measure E) u‖ ≤ tol a
  have hm : ∀ ⦃a b n⦄, a ≤ b → ∀ ⦃i : L n⦄, P b n i → P a n i := by
    intro a b n hab i hi
    have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
    have ht : tol b ≤ tol a := one_div_le_one_div_of_le (by positivity) (add_le_add hab' le_rfl)
    exact ⟨hi.1,hi.2.1.trans (add_le_add le_rfl ht),hi.2.2.1.trans ht,
      fun u hu => (hi.2.2.2 u (Metric.closedBall_subset_closedBall hab' hu)).trans ht⟩
  have hne (n : ℕ) : Nonempty (L n) := by
    by_contra H
    have : IsEmpty (L n) := not_nonempty_iff.mp H
    have hc := (hp n).sum_eq_one
    simp at hc
  have hP (a : ℕ) : ∀ᶠ n in atTop, ∃ i, P a n i :=
    choose_cell_at_level p hp K ν loss err hloss herr hε hε₁ havge hl hc (a:ℝ) (tol a)
      (by dsimp [tol]; positivity) (by dsimp [tol]; apply (div_le_one (by positivity)).2; linarith only [Nat.cast_nonneg (α := ℝ) a])
  obtain ⟨i,hi⟩ := diagonal_cell_selection hne P hm hP
  refine ⟨i,(hi 0).mono (fun _ h => h.1),?_,?_,?_⟩
  · intro η hη
    obtain ⟨a,ha⟩ := (htol.eventually (gt_mem_nhds hη)).exists
    exact (hi a).mono (fun _ h => h.2.1.trans (add_le_add le_rfl ha.le))
  · apply Metric.tendsto_nhds.2
    intro η hη
    obtain ⟨a,ha⟩ := (htol.eventually (gt_mem_nhds hη)).exists
    filter_upwards [hi a] with n h
    simpa [Real.dist_eq,abs_of_nonneg (hloss n (i n))] using h.2.2.1.trans_lt ha
  · apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro u
    apply Metric.tendsto_nhds.2
    intro η hη
    obtain ⟨a,ha,hu⟩ := ((htol.eventually (gt_mem_nhds hη)).and
      (eventually_ge_atTop ⌈‖u‖⌉₊)).exists
    have hu' : u ∈ Metric.closedBall (0 : E) (a:ℝ) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hu)
    filter_upwards [hi a] with n h
    rw [dist_eq_norm]
    exact (h.2.2.2 u hu').trans_lt ha

end WeakLimit
end
end DMMAC
