import DMMACProof.ConversePartsABC
import DMMACProof.CubicNoiseVariance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! The Gaussian integral used in Lemma 12 of v9.0.4. Finite averaging over
cell labels commutes with this integral. A uniform first-moment bound gives
the local disk estimate that recovers every fixed characteristic function. -/
namespace DMMAC.Submission.CellIntegral
open _root_.Finset hiding expect
open InfoTheory MeasureTheory ProbabilityTheory Metric Filter Set BoundedContinuousFunction
open scoped Topology BigOperators NNReal ENNReal InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def error (μ ν : ProbabilityMeasure E) (u : E) : ℝ := ‖charFun (μ : Measure E) u-charFun (ν : Measure E) u‖

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem error_nonneg (μ ν : ProbabilityMeasure E) (u : E) : 0 ≤ error μ ν u := norm_nonneg _

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem error_le_two (μ ν : ProbabilityMeasure E) (u : E) : error μ ν u ≤ 2 := by
  apply (norm_sub_le _ _).trans
  linarith only [norm_charFun_le_one (μ := (μ : Measure E)) u,
    norm_charFun_le_one (μ := (ν : Measure E)) u]

private theorem error_measurable (μ ν : ProbabilityMeasure E) : Measurable (error μ ν) :=
  ((measurable_charFun (μ := (μ : Measure E))).sub (measurable_charFun (μ := (ν : Measure E)))).norm

private theorem error_integrable (γ : Measure E) [IsProbabilityMeasure γ] (μ ν : ProbabilityMeasure E) :
    Integrable (error μ ν) γ := by
  exact (integrable_const (2:ℝ)).mono' (error_measurable μ ν).aestronglyMeasurable
    (ae_of_all _ fun u => by simpa [Real.norm_eq_abs,abs_of_nonneg (error_nonneg μ ν u)] using error_le_two μ ν u)

def integrated (γ : Measure E) (μ ν : ProbabilityMeasure E) := ∫ u,error μ ν u ∂γ

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integrated_nonneg (γ : Measure E) (μ ν : ProbabilityMeasure E) : 0 ≤ integrated γ μ ν :=
  integral_nonneg (fun u => error_nonneg μ ν u)

/-- Pointwise convergence of the label-averaged error implies convergence
of its Gaussian-weighted integral. The dominating constant is two. -/
theorem mean_integrated_tendsto {L : ℕ → Type*} [∀ n, Fintype (L n)]
    (γ : Measure E) [IsProbabilityMeasure γ] (p : (n : ℕ) → L n → ℝ) (hp : ∀ n, IsPMF (p n))
    (K : (n : ℕ) → L n → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (hc : ∀ u, Tendsto (fun n => expect (p n) (fun l => error (K n l) ν u)) atTop (𝓝 0)) :
    Tendsto (fun n => expect (p n) (fun l => integrated γ (K n l) ν)) atTop (𝓝 0) := by
  let F (n : ℕ) (u : E) := expect (p n) (fun l => error (K n l) ν u)
  have measurable_F (n : ℕ) : Measurable (F n) := by
    exact Finset.measurable_fun_sum _ (fun l _ => (error_measurable (K n l) ν).mul measurable_const)
  have bound (n : ℕ) (u : E) : ‖F n u‖ ≤ 2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (expect_nonneg (hp n).nonneg (fun l => error_nonneg _ _ _))]
    exact (expect_mono (hp n).nonneg (fun l => error_le_two (K n l) ν u)).trans_eq (expect_const (hp n) 2)
  have hd := tendsto_integral_of_dominated_convergence (μ := γ) (F := F) (f := fun _ => (0:ℝ))
    (fun _ => (2:ℝ)) (fun n => (measurable_F n).aestronglyMeasurable) (integrable_const 2)
    (fun n => ae_of_all _ (bound n)) (ae_of_all _ hc)
  simp only [integral_zero] at hd
  refine hd.congr fun n => ?_
  simp only [F,InfoTheory.expect,integrated]
  rw [integral_finsetSum _ (fun l _ => (error_integrable γ (K n l) ν).mul_const _)]
  simp only [integral_mul_const]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The disk bound before passing to the limit. -/
theorem disk_bound (γ : Measure E) [IsProbabilityMeasure γ] (f : E → ℝ) (hf : Integrable f γ)
    (h₀ : ∀ u,0 ≤ f u) {C r : ℝ} (hC : 0 ≤ C) (u : E)
    (hlip : ∀ v ∈ ball u r, f u-f v ≤ C*dist u v) :
    (f u-C*r)*γ.real (ball u r) ≤ ∫ v,f v ∂γ := by
  let U := ball u r
  have hpt v : U.indicator (fun _ => f u-C*r) v ≤ f v := by
    by_cases hv : v ∈ U
    · rw [indicator_of_mem hv]
      have hdist : dist u v ≤ r := by simpa only [dist_comm] using (mem_ball.mp hv).le
      linarith only [hlip v hv,mul_le_mul_of_nonneg_left hdist hC]
    · rw [indicator_of_notMem hv]
      exact h₀ v
  have h := integral_mono ((integrable_const _).indicator isOpen_ball.measurableSet) hf hpt
  simpa [U,integral_indicator_const _ isOpen_ball.measurableSet,smul_eq_mul,mul_comm] using h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A single sequence of cell-specific functions with uniformly bounded
Lipschitz constant converges pointwise when its mean absolute error does. -/
theorem pointwise_of_integral {γ : Measure E} [IsProbabilityMeasure γ] [γ.IsOpenPosMeasure]
    (f : ℕ → E → ℝ) (hf : ∀ n, Integrable (f n) γ) (h₀ : ∀ n u,0≤f n u)
    {C : ℝ} (hC : 0≤C) (hlip : ∀ᶠ n in atTop, ∀ u v, f n u-f n v ≤ C*dist u v)
    (hmean : Tendsto (fun n => ∫ u,f n u ∂γ) atTop (𝓝 0)) (u : E) :
    Tendsto (fun n => f n u) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let r := ε/(2*(C+1))
  have hr : 0<r := by dsimp [r]; positivity
  have hsmall : C*r < ε/2 := by
    dsimp [r]
    have h : 0<2*(C+1) := by positivity
    field_simp
    nlinarith
  have hball : 0 < γ.real (ball u r) := by
    apply ENNReal.toReal_pos (isOpen_ball.measure_pos γ ⟨u,mem_ball_self hr⟩).ne' (measure_ne_top _ _)
  have hlim := hmean.eventually (gt_mem_nhds (mul_pos (half_pos hε) hball))
  filter_upwards [hlip,hlim] with n hn hi
  have hz := disk_bound (r := r) γ (f n) (hf n) (h₀ n) hC u (fun v _ => hn u v)
  have hd := lt_of_mul_lt_mul_right (hz.trans_lt hi) hball.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (h₀ n u)]
  linarith

omit [FiniteDimensional ℝ E] in
/-- The exact uniform bound on a finite law's characteristic function
obtained by applying the character inequality and Cauchy--Schwarz. -/
theorem finite_cf_lipschitz {S : Type*} [Fintype S] {q : S → ℝ} (hq : IsPMF q) (x : S → E)
    (u v : E) :
    ‖charFun (finiteVectorLaw q hq x : Measure E) u-charFun (finiteVectorLaw q hq x : Measure E) v‖ ≤
      Real.sqrt (expect q (fun i => ‖x i‖^2))*dist u v := by
  rw [finiteVectorLaw_charFun,finiteVectorLaw_charFun]
  rw [show expectComplex q (fun z => cf ⟪x z,u⟫_ℝ) - expectComplex q (fun z => cf ⟪x z,v⟫_ℝ) =
      expectComplex q (fun z => cf ⟪x z,u⟫_ℝ - cf ⟪x z,v⟫_ℝ) by simp [expectComplex,mul_sub,sum_sub_distrib]]
  apply (norm_expectComplex_le hq _).trans
  have hb (z) : ‖cf ⟪x z,u⟫_ℝ - cf ⟪x z,v⟫_ℝ‖ ≤ dist u v * ‖x z‖ := by
    have h := norm_cf_sub_le ⟪x z,u⟫_ℝ ⟪x z,v⟫_ℝ
    rw [← inner_sub_right] at h
    exact h.trans ((abs_real_inner_le_norm _ _).trans_eq (by rw [dist_eq_norm,mul_comm]))
  refine (expect_mono hq.nonneg hb).trans ?_
  rw [expect_const_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  have hs := variance_nonneg hq.nonneg (fun i => ‖x i‖)
  rw [variance_eq hq] at hs
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp hs)

theorem gaussian_directions_full_support : (stdGaussian ActiveDensitySpace).IsOpenPosMeasure := by
  let hreal : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1:ℝ≥0) ≠ 0)).isOpenPosMeasure
  rw [← map_pi_eq_stdGaussian]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).isOpenPosMeasure_map (WithLp.toLp_surjective 2)

omit [FiniteDimensional ℝ E] in
/-- The target term in the Lipschitz estimate is controlled by its first
absolute moment. This includes every centered Gaussian, even a singular one. -/
theorem target_lipschitz (ν : ProbabilityMeasure E)
    (hν : Integrable (fun x : E => ‖x‖) (ν : Measure E)) (u v : E) :
    ‖charFun (ν : Measure E) u-charFun (ν : Measure E) v‖ ≤
      (∫ x, ‖x‖ ∂(ν : Measure E))*dist u v := by
  let f := fun x : E => innerProbChar u x-innerProbChar v x
  have hf : Integrable f (ν : Measure E) :=
    ((innerProbChar u).integrable (μ := (ν : Measure E))).sub ((innerProbChar v).integrable (μ := (ν : Measure E)))
  have he (x : E) : ‖f x‖ ≤ ‖x‖*dist u v := by
    change ‖innerProbChar u x-innerProbChar v x‖ ≤ _
    have h := norm_cf_sub_le ⟪x,u⟫_ℝ ⟪x,v⟫_ℝ
    rw [← inner_sub_right] at h
    have h' : innerProbChar u x-innerProbChar v x = cf ⟪x,u⟫_ℝ-cf ⟪x,v⟫_ℝ := by
      simp [innerProbChar_apply,cf,mul_comm]
    rw [h',dist_eq_norm]
    exact h.trans (abs_real_inner_le_norm _ _)
  rw [charFun_eq_integral_innerProbChar,charFun_eq_integral_innerProbChar,
    ← integral_sub ((innerProbChar u).integrable (μ := (ν : Measure E))) ((innerProbChar v).integrable (μ := (ν : Measure E)))]
  exact (norm_integral_le_integral_norm f).trans ((integral_mono hf.norm (hν.mul_const _) he).trans_eq
    (integral_mul_const _ _))

/-- Exact finite Markov selection, including the case of mean cost zero. -/
theorem markov_select {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsPMF p)
    (w err : S → ℝ) (hn : ∀ s,0≤w s) (he : ∀ s,0≤err s) {ε : ℝ}
    (herr : expect p err ≤ ε) (hsmall : Real.sqrt (expect p w)<1) :
    ∃ s, 0<p s ∧ w s ≤ Real.sqrt (expect p w) ∧ err s ≤ ε/(1-Real.sqrt (expect p w)) := by
  classical
  let d := Real.sqrt (expect p w)
  have hmean := expect_nonneg hp.nonneg hn
  by_cases hz : expect p w=0
  · obtain ⟨s,hs,_,he'⟩ := select_cell_of_mass hp (fun _ => True) err he (δ := 0) (by norm_num)
      (by simp [eventMass,expect_const hp]) herr
    have hprod := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hn i) (hp.nonneg i))).mp hz s (mem_univ s)
    rw [hz,Real.sqrt_zero]
    exact ⟨s,hs,((mul_eq_zero.mp hprod).resolve_right hs.ne').le,he'⟩
  · have hd : 0<d := Real.sqrt_pos.mpr (lt_of_le_of_ne hmean (Ne.symm hz))
    have hm : expect p w ≤ d*d := by dsimp [d]; rw [← sq,Real.sq_sqrt hmean]
    exact select_cell_of_mass hp (fun s => w s ≤ d) err he hsmall (cellCost_good_mass hp w hn hd hm) herr

private theorem positive_label {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsPMF p) : ∃ i,0<p i := by
  obtain ⟨s,_,hs⟩ := (sum_pos_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => hp.nonneg i)).mp
    (show 0<∑ i, p i by rw [hp.sum_eq_one]; norm_num)
  exact ⟨s,hs⟩

/-- Apply the pointwise Markov construction to obtain the same labels for
success, size loss, the Gaussian integral and the moment discrepancy. -/
theorem select_cost {L : ℕ → Type*} [∀ n, Fintype (L n)] (p : (n : ℕ) → L n → ℝ)
    (hp : ∀ n, IsPMF (p n)) (w err : (n : ℕ) → L n → ℝ) (hw : ∀ n i,0≤w n i)
    (he : ∀ n i,0≤err n i) {ε : ℝ} (herr : ∀ n, expect (p n) (err n) ≤ ε)
    (hmean : Tendsto (fun n => expect (p n) (w n)) atTop (𝓝 0)) :
    ∃ l : (n : ℕ) → L n, (∀ n,0 < p n (l n)) ∧
      (∀ᶠ n in atTop, w n (l n) ≤ Real.sqrt (expect (p n) (w n))) ∧
      (∀ η > 0, ∀ᶠ n in atTop, err n (l n) ≤ ε+η) ∧
      Tendsto (fun n => w n (l n)) atTop (𝓝 0) := by
  classical
  let d n := Real.sqrt (expect (p n) (w n))
  have hd : Tendsto d atTop (𝓝 0) := by simpa [d,Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hmean
  have hx n : ∃ i, 0 < p n i ∧ (d n < 1 → w n i ≤ d n ∧ err n i ≤ ε/(1-d n)) := by
    by_cases h : d n<1
    · obtain ⟨i,hi,hw',he'⟩ := markov_select (hp n) (w n) (err n) (hw n) (he n) (herr n) h
      exact ⟨i,hi,fun _ => ⟨hw',he'⟩⟩
    · obtain ⟨i,hi⟩ := positive_label (hp n)
      exact ⟨i,hi,fun hn => (h hn).elim⟩
  choose l hpos h using hx
  have hsmall := hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have hsel := hsmall.mono (fun n hn => h n hn)
  have he' : Tendsto (fun n => ε/(1-d n)) atTop (𝓝 ε) := by
    simpa [Pi.div_def,Pi.sub_def] using (tendsto_const_nhds (x := ε)).div (tendsto_const_nhds.sub hd) (by norm_num : (1:ℝ)-0 ≠ 0)
  refine ⟨l,hpos,hsel.mono (fun n hn => hn.1),?_,?_⟩
  · intro η hη
    exact (hsel.and (he'.eventually (gt_mem_nhds (by linarith : ε<ε+η)))).mono
      (fun n hn => hn.1.2.trans hn.2.le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
      (Eventually.of_forall (fun n => hw n (l n))) (hsel.mono (fun _ h => h.1))

/-- Paper's integrated selection procedure. The moment discrepancy may
contain several nonnegative diagnostics. Its only uses are its vanishing
mean and the displayed control on each cell's conditional second moment. -/
theorem select_integrated {L X : ℕ → Type*} [∀ n,Fintype (L n)] [∀ n,Fintype (X n)]
    (p : (n : ℕ) → L n → ℝ) (hp : ∀ n, IsPMF (p n))
    (q : (n : ℕ) → L n → X n → ℝ) (hq : ∀ n i, IsPMF (q n i))
    (x : (n : ℕ) → L n → X n → E) (ν : ProbabilityMeasure E)
    (γ : Measure E) [IsProbabilityMeasure γ] [γ.IsOpenPosMeasure]
    (hν : Integrable (fun t : E => ‖t‖) (ν : Measure E))
    (loss err momentGap : (n : ℕ) → L n → ℝ)
    (hl : ∀ n i,0≤loss n i) (he : ∀ n i,0≤err n i) (hm : ∀ n i,0 ≤ momentGap n i)
    {ε : ℝ} (herr : ∀ n, expect (p n) (err n) ≤ ε)
    (hL : Tendsto (fun n => expect (p n) (loss n)) atTop (𝓝 0))
    (hM : Tendsto (fun n => expect (p n) (momentGap n)) atTop (𝓝 0))
    (hC : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ i, momentGap n i ≤ 1 → expect (q n i) (fun s => ‖x n i s‖^2) ≤ C)
    (hcf : ∀ u, Tendsto (fun n => expect (p n) (fun i =>
      error (finiteVectorLaw (q n i) (hq n i) (x n i)) ν u)) atTop (𝓝 0)) :
    ∃ l : (n : ℕ) → L n, (∀ n, 0 < p n (l n)) ∧
      (∀ η>0, ∀ᶠ n in atTop, err n (l n) ≤ ε+η) ∧
      Tendsto (fun n => loss n (l n)) atTop (𝓝 0) ∧
      Tendsto (fun n => finiteVectorLaw (q n (l n)) (hq n (l n)) (x n (l n))) atTop (𝓝 ν) := by
  let K n i := finiteVectorLaw (q n i) (hq n i) (x n i)
  let g n i := integrated γ (K n i) ν
  let ω n i := loss n i + momentGap n i + g n i
  have hg n i : 0 ≤ g n i := integrated_nonneg γ _ _
  have hw n i : 0 ≤ ω n i := add_nonneg (add_nonneg (hl _ _) (hm _ _)) (hg _ _)
  have hwmean : Tendsto (fun n => expect (p n) (ω n)) atTop (𝓝 0) := by
    have h := (hL.add hM).add (mean_integrated_tendsto γ p hp K ν hcf)
    simpa only [ω,g,expect_add,add_zero] using h
  obtain ⟨l,hp',_,herr',hcost⟩ := select_cost p hp ω err hw he herr hwmean
  have bounded (a : ℕ → ℝ) (hn : ∀ n,0≤a n) (ha : ∀ n,a n ≤ ω n (l n)) : Tendsto a atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcost hn ha
  have ll := bounded (fun n => loss n (l n)) (fun n => hl _ _) (fun n => by dsimp [ω]; linarith [hm n (l n),hg n (l n)])
  have mm := bounded (fun n => momentGap n (l n)) (fun n => hm _ _) (fun n => by dsimp [ω]; linarith [hl n (l n),hg n (l n)])
  have gg := bounded (fun n => g n (l n)) (fun n => hg _ _) (fun n => by dsimp [ω]; linarith [hl n (l n),hm n (l n)])
  obtain ⟨C,hC'⟩ := hC
  let cν := ∫ t, ‖t‖ ∂(ν : Measure E)
  have hν₀ : 0 ≤ cν := integral_nonneg (fun _ => norm_nonneg _)
  have hlip : ∀ᶠ n in atTop, ∀ u v, error (K n (l n)) ν u-error (K n (l n)) ν v ≤
      (Real.sqrt C+cν)*dist u v := by
    filter_upwards [hC',mm.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hc hm'
    intro u v
    have h₁ := (finite_cf_lipschitz (hq n (l n)) (x n (l n)) u v).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hc (l n) hm'.le)) dist_nonneg)
    have h₂ := target_lipschitz ν hν v u
    rw [dist_comm v u] at h₂
    let a := charFun (K n (l n) : Measure E)
    let b := charFun (ν : Measure E)
    have ht : ‖a u-b u‖ ≤ ‖a u-a v‖+‖a v-b v‖+‖b v-b u‖ := by
      rw [show a u-b u=(a u-a v)+(a v-b v)+(b v-b u) by ring]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    change ‖a u-a v‖ ≤ _ at h₁
    change ‖b v-b u‖ ≤ cν*_ at h₂
    change ‖a u-b u‖ - ‖a v-b v‖ ≤ _
    linarith only [h₁,h₂,ht]
  refine ⟨l,hp',herr',ll,?_⟩
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro u
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact pointwise_of_integral (γ := γ) (fun n => error (K n (l n)) ν)
    (fun n => error_integrable γ _ _) (fun n u => error_nonneg _ _ _)
    (add_nonneg (Real.sqrt_nonneg _) hν₀) hlip gg u

section ActualCell
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

/-- Conditional on fixed messages, the unnormalized coordinate noise is the
centered sum of n independent bounded one-letter information densities. -/
theorem noise_coordinate_bound (W : Channel X₁ X₂ Y) (hW : ∀ x y,0<W.transition x y)
    (c : Code X₁ X₂ Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty) (hn : 0<n)
    (m : A × B) (j : Fin 2) :
    expect (W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val))
      (fun y => (rectNoiseRaw W c (m,y) j / Real.sqrt (n:ℝ))^2) ≤ (densityLogBound W)^2 := by
  let P (t : Fin n) := W.transition (c.enc₁ m.1.val t,c.enc₂ m.2.val t)
  let f (t : Fin n) (y : Y) := infoDensity W (rectInput₁ c A t) (rectInput₂ c B t)
    ((c.enc₁ m.1.val t,c.enc₂ m.2.val t),y) j
  let T (y : Fin n → Y) := ∑ t, f t (y t)
  have hp t : IsPMF (P t) := W.stochastic _
  have hmean (t : Fin n) : expect (prodPMF P) (fun y => f t (y t)) = expect (P t) (f t) := by
    simpa only [InfoTheory.expect,mul_comm] using sum_prodPMF_mul_eval hp t (f t)
  have he (y : Fin n → Y) : rectNoiseRaw W c (m,y) j = T y-expect (prodPMF P) T := by
    change (∑ t, (f t (y t) - expect (P t) (f t))) = _
    simp only [T,expect_sum,hmean,sum_sub_distrib]
  have hu t : variance (P t) (f t) ≤ (densityLogBound W)^2 :=
    variance_bounded_readout (hp t) _ (densityLogBound_nonneg W hW)
      (fun y => infoDensity_abs_le W hW (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t) _ j)
  have hv : variance (prodPMF P) T ≤ (n:ℝ)*(densityLogBound W)^2 := by
    rw [show variance (prodPMF P) T = ∑ t,variance (P t) (f t) from product_linear_variance hp f]
    simpa using sum_le_sum (fun t (_ : t ∈ Finset.univ) => hu t)
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  change expect (prodPMF P) _ ≤ _
  simp_rw [he,div_pow,Real.sq_sqrt hn'.le]
  rw [show expect (prodPMF P) (fun y => (T y-expect (prodPMF P) T)^2/(n:ℝ)) =
      variance (prodPMF P) T/(n:ℝ) by
    simp only [InfoTheory.variance,InfoTheory.expect,Finset.sum_div]
    apply sum_congr rfl
    intro y _
    ring]
  exact (div_le_iff₀ hn').2 (by linarith only [hv])

/-- Noise moments can now be averaged over the two uniform message subsets
without enlarging the bound. -/
theorem cell_noise_coordinate (W : Channel X₁ X₂ Y) (hW : ∀ x y,0<W.transition x y)
    (c : Code X₁ X₂ Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty) (hn : 0<n)
    (P : Finpartition (Finset.univ : Finset A)) (S : Finpartition (Finset.univ : Finset B))
    (l : P.parts × S.parts) (j : Fin 2) :
    expect (pairCellLaw W c A B P S l) (fun z => (rectNoiseRaw W c z j/Real.sqrt (n:ℝ))^2) ≤
      (densityLogBound W)^2 := by
  rw [pairCellLaw_eq_joint W c A B hA hB,finite_joint_expect]
  have hp := (cellUniform_isPMF _ (P.nonempty_of_mem_parts l.1.property)).prodDist
    (cellUniform_isPMF _ (S.nonempty_of_mem_parts l.2.property))
  exact (expect_mono hp.nonneg (fun m => noise_coordinate_bound W hW c hA hB hn m j)).trans_eq
    (expect_const hp _)

private theorem cell_interaction_coordinate (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (Finset.univ : Finset A)) (S : Finpartition (Finset.univ : Finset B))
    (l : P.parts × S.parts) (j : Fin 2) :
    expect (pairCellLaw W c A B P S l)
      (fun z => (cellInteractionRaw W c l.1.val l.2.val z j/Real.sqrt (n:ℝ))^2) =
    interactionCellVariance W c l.1.val l.2.val (Pi.single j 1) := by
  rw [pairCellLaw_eq_joint W c A B hA hB,finite_joint_expect]
  simp only [cellInteractionRaw,expect_const (W.blockLaw_isPMF _ _),interactionCellVariance,
    Pi.single_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',Finset.mem_univ,ite_true]

def refGap (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (P : Finpartition (Finset.univ : Finset A)) (S : Finpartition (Finset.univ : Finset B))
    (l : P.parts × S.parts) :=
  expect (pairCellLaw W c A B P S l) (fun z => ∑ j : Fin 2,(cellReferenceError W c P S l z j)^2)

def momentGap (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (P : Finpartition (Finset.univ : Finset A)) (S : Finpartition (Finset.univ : Finset B))
    (v : Fin 2 → ℝ) (l : P.parts × S.parts) :=
  (∑ j : Fin 2, |interactionCellVariance W c l.1.val l.2.val (Pi.single j 1)-v j|) + refGap W c P S l

/-- The three conditional moment terms of v9.0.4 bound the moment of the
actual two-dimensional cell statistic, uniformly in the cell and length. -/
theorem cell_zeta_moment_bound (W : Channel X₁ X₂ Y) (hW : ∀ x y,0<W.transition x y)
    (c : Code X₁ X₂ Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty) (hn : 0<n)
    (P : Finpartition (Finset.univ : Finset A)) (S : Finpartition (Finset.univ : Finset B))
    (v : Fin 2 → ℝ) (l : P.parts × S.parts) :
    expect (pairCellLaw W c A B P S l)
      (fun z => ‖(WithLp.toLp 2 (cellZeta W c P S l z) : ActiveDensitySpace)‖^2) ≤
      3*((∑ j,v j)+2*(densityLogBound W)^2+momentGap W c P S v l) := by
  let μ := pairCellLaw W c A B P S l
  let X (z) := cellZeta W c P S l z
  let J (z) j := cellInteractionRaw W c l.1.val l.2.val z j/Real.sqrt (n:ℝ)
  let N (z : RectangleObservation A B Y n) j := rectNoiseRaw W c z j/Real.sqrt (n:ℝ)
  let R (z) := cellReferenceError W c P S l z
  have hpt (z j) : X z j = J z j + N z j + R z j := by
    dsimp [X,J,N,R,cellReferenceError]
    ring
  have hsq z j : (X z j)^2 ≤ 3*((J z j)^2+(N z j)^2+(R z j)^2) := by
    rw [hpt]
    nlinarith only [sq_nonneg (J z j-N z j),sq_nonneg (J z j-R z j),sq_nonneg (N z j-R z j)]
  have hq := pairCellLaw_isPMF W c A B hA hB P S l
  have h (j : Fin 2) : expect μ (fun z => (X z j)^2) ≤
      3*(v j+(densityLogBound W)^2+
        |interactionCellVariance W c l.1.val l.2.val (Pi.single j 1)-v j|+expect μ (fun z => (R z j)^2)) := by
    have h₀ := expect_mono hq.nonneg (fun z => hsq z j)
    rw [expect_const_mul,expect_add,expect_add] at h₀
    have hj : expect μ (fun z => (J z j)^2) = interactionCellVariance W c l.1.val l.2.val (Pi.single j 1) :=
      cell_interaction_coordinate W c hA hB P S l j
    have hn' : expect μ (fun z => (N z j)^2) ≤ (densityLogBound W)^2 :=
      cell_noise_coordinate W hW c hA hB hn P S l j
    have hv := le_abs_self (interactionCellVariance W c l.1.val l.2.val (Pi.single j 1)-v j)
    linarith only [h₀,hn',hv,hj]
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,expect_add,momentGap,refGap]
  linarith only [h 0,h 1]

end ActualCell

open Asymptotics
universe u v
variable {X₁ X₂ : Type u} {Y : Type v} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    {W : Channel X₁ X₂ Y} {ε : Ioo (0:ℝ) 1} {α : Ioc (0:ℝ) 1}
    {p₀ : X₁ → ℝ} {q₀ : X₂ → ℝ}

/-- Lemma 12 along the integrated route in v9.0.4. The first half of
Lemma 10 supplies pointwise characteristic functions and the interaction
variance part supplies the two coordinate tests. Lemma 11 supplies the
remaining squared reference error. -/
theorem exists_cell_pair_with_weak_limit (source : ScalarHansonWrightMGF.{v}) (hW : ∀ a y,0<W.transition a y)
    (hp₀ : IsPMF p₀) (hq₀ : IsPMF q₀) (hRank : outputRankCondition W p₀ q₀)
    (hTwo : twoUseCondition W p₀ q₀) (hB : PartBCharacteristicLimit W ε α p₀ q₀)
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (Finset.univ : Finset (r k).first))
    (S : ∀ k, Finpartition (Finset.univ : Finset (r k).second))
    (KH KΦ : ℝ) (hKH : 0≤KH) (hKΦ : 0≤KΦ)
    (hb : ∀ᶠ k in atTop,
      CodebookPartitionBounds (k+1) (fun i : (r k).first => (c.code k).enc₁ i.val)
        (rectInput₁ (c.code k) (r k).first) (codeScore₁ W (c.code k) (r k).first (r k).second)
        KH KΦ (P k) ∧
      CodebookPartitionBounds (k+1) (fun i : (r k).second => (c.code k).enc₂ i.val)
        (rectInput₂ (c.code k) (r k).second) (codeScore₂ W (c.code k) (r k).first (r k).second)
        KH KΦ (S k))
    (hbad : ∀ ρ>0, (fun k => ((badPositions p₀ q₀
        (rectInput₁ (c.code k) (r k).first) (rectInput₂ (c.code k) (r k).second) ρ).card : ℝ))
        =O[atTop] (fun k => rectDelta (k+1)))
    (hD : (fun k => rectOutputDivergence W (c.code k) (r k).first (r k).second)
        =O[atTop] (fun k => rectDelta (k+1))) :
    ∃ l : ∀ k, (P k).parts × (S k).parts,
      (∀ η>0, ∀ᶠ k in atTop, 1-ε.1-η ≤ eventMass
        (pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k) (l k))
        (retainedSuccess (c.code k) (r k).first (r k).second)) ∧
      Tendsto (fun k => partCCellSizeLoss (P k) (S k) (l k)/sqrtBlock k) atTop (𝓝 0) ∧
      Tendsto (fun k => partCCellZetaLaw W (c.code k) (r k).first_nonempty (r k).second_nonempty
        (P k) (S k) (l k)) atTop (𝓝 (partCCenteredGaussian (dispersion W p₀ q₀))) := by
  classical
  let p k := InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
    (retainedPairTags (P k) (S k))
  let q k := pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k)
  let x (k : ℕ) (l : (P k).parts × (S k).parts)
      (z : RectangleObservation (r k).first (r k).second Y (k+1)) : ActiveDensitySpace :=
    WithLp.toLp 2 (cellZeta W (c.code k) (P k) (S k) l z)
  let v j := interactionDirectionalDispersion W p₀ q₀ (Pi.single j 1)
  let G k := momentGap W (c.code k) (P k) (S k) v
  let R k := refGap W (c.code k) (P k) (S k)
  let V k (l : (P k).parts × (S k).parts) j :=
    interactionCellVariance W (c.code k) l.1.val l.2.val (Pi.single j 1)
  let ν := partCCenteredGaussian (dispersion W p₀ q₀)
  let err k l := 1-eventMass (q k l) (retainedSuccess (c.code k) (r k).first (r k).second)
  let loss k l := partCCellSizeLoss (P k) (S k) l/sqrtBlock k
  have hp k : IsPMF (p k) :=
    (retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty).dist _
  have hq k l : IsPMF (q k l) := pairCellLaw_isPMF W (c.code k) (r k).first (r k).second
    (r k).first_nonempty (r k).second_nonempty (P k) (S k) l
  have hR₀ k l : 0≤R k l := expect_nonneg (hq _ _).nonneg
    (fun z => sum_nonneg (fun j _ => sq_nonneg _))
  have hG₀ k l : 0≤G k l := add_nonneg (sum_nonneg (fun j _ => abs_nonneg _)) (hR₀ k l)
  have hR : Tendsto (fun k => expect (p k) (R k)) atTop (𝓝 0) := by
    obtain ⟨f,hf,hlarge⟩ := DMMAC.cell_reference_error_mean_square_vanishes W hW KH KΦ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hf.comp (tendsto_add_atTop_nat 1))
    · exact Eventually.of_forall fun k => expect_nonneg (hp k).nonneg (hR₀ k)
    · filter_upwards [hb,(tendsto_add_atTop_nat 1).eventually hlarge] with k hk hbig
      let tag : RectangleObservation (r k).first (r k).second Y (k+1) →
          (P k).parts × (S k).parts := retainedPairTags (P k) (S k)
      let μ := retainedJoint W (c.code k) (r k).first (r k).second
      have hμ : IsPMF μ := retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty
      let F := fun l z => ∑ j : Fin 2, (cellReferenceError W (c.code k) (P k) (S k) l z j)^2
      have h := expect_label_rows hμ tag id F
      have he : expect (p k) (R k) = expect μ (fun z => F (tag z) z) := by
        simpa only [p,R,refGap,μ,tag,id_eq,InfoTheory.expect,mul_comm,pairCellLaw] using h.symm
      rw [he]
      exact hbig (c.code k) (r k).first_nonempty (r k).second_nonempty (P k) (S k) hk.1 hk.2
  have hV (j : Fin 2) : Tendsto (fun k => expect (p k) (fun l => |V k l j-v j|)) atTop (𝓝 0) :=
    cell_interaction_variance_limit_of_components source hW c r P S hp₀ hq₀ hRank hTwo (Pi.single j 1)
      hKH hKΦ hb hbad hD
  have hG : Tendsto (fun k => expect (p k) (G k)) atTop (𝓝 0) := by
    have he k : expect (p k) (G k) = (expect (p k) (fun l => |V k l 0-v 0|) +
        expect (p k) (fun l => |V k l 1-v 1|)) + expect (p k) (R k) := by
      change expect (p k) (fun l => (∑ j, |V k l j - v j|) + R k l) = _
      simp only [Fin.sum_univ_two,expect_add]
    simp_rw [he]
    simpa only [add_zero] using ((hV 0).add (hV 1)).add hR
  have hL2 : Tendsto (fun k => expect (p k) (fun l => expect (q k l) (fun z =>
      ‖x k l z-partCCellJN W (c.code k) (P k) (S k) l z‖^2))) atTop (𝓝 0) := by
    refine hR.congr fun k => ?_
    apply congrArg (expect (p k)); funext l
    apply congrArg (expect (q k l)); funext z
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hc := averaged_charFun_limit_of_L2 p hp q hq x
    (fun k => partCCellJN W (c.code k) (P k) (S k)) ν hL2 (by
      intro u
      simp only [finiteVectorLaw_charFun]
      exact hB KH KΦ hKH hKΦ c r P S hb u)
  have hent : Tendsto (fun k => (partEntropy (P k)+partEntropy (S k))/sqrtBlock k) atTop (𝓝 0) := by
    apply normalized_partition_entropy_tendsto _ (2*KH)
    · intro k
      let _ : Nonempty (r k).first := (r k).first_nonempty.coe_sort
      let _ : Nonempty (r k).second := (r k).second_nonempty.coe_sort
      rw [← partition_entropy_uniform,← partition_entropy_uniform]
      exact add_nonneg (entropyRV_nonneg uniformPMF_isPMF _) (entropyRV_nonneg uniformPMF_isPMF _)
    · filter_upwards [hb] with k hk
      rw [← partition_entropy_uniform,← partition_entropy_uniform]
      linarith only [hk.1.entropy_le,hk.2.entropy_le]
  have hl : Tendsto (fun k => expect (p k) (loss k)) atTop (𝓝 0) := by
    refine hent.congr fun k => ?_
    have h := partCCellSizeLoss_expect W (c.code k) (r k).first_nonempty (r k).second_nonempty (P k) (S k)
    change expect (p k) (partCCellSizeLoss (P k) (S k)) = _ at h
    simp [loss,div_eq_inv_mul,expect_const_mul,h]
  have herr k : expect (p k) (err k) ≤ ε.1 := by
    let μ := retainedJoint W (c.code k) (r k).first (r k).second
    let tag : RectangleObservation (r k).first (r k).second Y (k+1) → (P k).parts × (S k).parts :=
      retainedPairTags (P k) (S k)
    have hμ := retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty
    have h := expect_label_rows hμ tag id (fun _ z =>
      if retainedSuccess (c.code k) (r k).first (r k).second z then (1:ℝ) else 0)
    have he : expect (p k) (fun l => eventMass (q k l)
        (retainedSuccess (c.code k) (r k).first (r k).second)) =
        rectSuccess W (c.code k) (r k).first (r k).second := by
      rw [← retainedJoint_eventMass W (c.code k) (r k).first (r k).second]
      simpa only [p,q,tag,id_eq,eventMass,InfoTheory.expect,mul_comm,pairCellLaw] using h.symm
    change expect (p k) (fun l => 1 - eventMass (q k l) _) ≤ _
    rw [expect_sub,expect_const (hp k) 1,he]
    linarith only [(r k).success_ge]
  let _ := gaussian_directions_full_support
  have hν : Integrable (fun t : ActiveDensitySpace => ‖t‖) (ν : Measure ActiveDensitySpace) := by
    exact (IsGaussian.integrable_id (μ := multivariateGaussian 0 (dispersion W p₀ q₀))).norm
  obtain ⟨l,_,he,hloss,hw⟩ := select_integrated p hp q hq x ν (stdGaussian _) hν loss err G
    (fun k l => div_nonneg (partCCellSizeLoss_nonneg _ _ _) (sqrtBlock_pos k).le)
    (fun k l => sub_nonneg.mpr ((expect_mono (g := fun _ => 1) (hq k l).nonneg
      (fun _ => by change (if _ then (1:ℝ) else 0) ≤ 1; split_ifs <;> norm_num)).trans_eq
      (expect_const (hq k l) 1))) hG₀ herr hl hG (by
        refine ⟨3*((∑ j, v j)+2*(densityLogBound W)^2+1),Eventually.of_forall (fun k l h => ?_)⟩
        exact (cell_zeta_moment_bound W hW (c.code k) (r k).first_nonempty (r k).second_nonempty
          (Nat.succ_pos k) (P k) (S k) v l).trans (by linarith only [h])) hc
  refine ⟨l,fun η hη => ?_,hloss,hw⟩
  filter_upwards [he η hη] with k hk
  dsimp [err] at hk
  linarith only [hk]

/-- Compose the integrated selector with Part A and the retained-cell
hypothesis test. This is the upper bound of Theorem 2 at every admissible
weight and error, using the Gaussian characteristic-function conclusion of
Part B and its coordinate variance estimates. -/
theorem converse (source : ScalarHansonWrightMGF.{v}) (hW : ∀ a y, 0<W.transition a y)
    (hOpt : IsUniqueProductMaximizer W α p₀ q₀) (hGap : positiveGap W p₀ q₀)
    (hRank : outputRankCondition W p₀ q₀) (hTwo : twoUseCondition W p₀ q₀)
    (inner : ScarlettLocalInnerBound W ε) (tan : TanDiscrepancySelection)
    (subGauss : VershyninSubgaussian.{0}) (hB : PartBCharacteristicLimit W ε α p₀ q₀) :
    converseUpper W ε α p₀ q₀ := by
  classical
  obtain ⟨KH,KΦ,hKH,hKΦ,c,r,_,_,hTot,hbad,hex⟩ := partA W α ε hW hOpt hGap hRank inner tan subGauss
  let P (k : ℕ) : Finpartition (Finset.univ : Finset (r k).first) :=
    if h : RetainedPartitionPair W (c.code k) (r k).first (r k).second KH KΦ then h.choose else
      Finpartition.indiscrete (by let _ := (r k).first_nonempty.coe_sort; exact Finset.univ_nonempty.ne_empty)
  let S (k : ℕ) : Finpartition (Finset.univ : Finset (r k).second) :=
    if h : RetainedPartitionPair W (c.code k) (r k).first (r k).second KH KΦ then h.choose_spec.choose else
      Finpartition.indiscrete (by let _ := (r k).second_nonempty.coe_sort; exact Finset.univ_nonempty.ne_empty)
  have hb : ∀ᶠ k in atTop,
      CodebookPartitionBounds (k+1) (fun i : (r k).first => (c.code k).enc₁ i.val)
        (rectInput₁ (c.code k) (r k).first) (codeScore₁ W (c.code k) (r k).first (r k).second)
        KH KΦ (P k) ∧
      CodebookPartitionBounds (k+1) (fun i : (r k).second => (c.code k).enc₂ i.val)
        (rectInput₂ (c.code k) (r k).second) (codeScore₂ W (c.code k) (r k).first (r k).second)
        KH KΦ (S k) := by
    filter_upwards [hex] with k hk
    simp only [P,S,dite_eq_left hk]
    exact ⟨hk.choose_spec.choose_spec.1,hk.choose_spec.choose_spec.2.1⟩
  have hD : (fun k => rectOutputDivergence W (c.code k) (r k).first (r k).second) =O[atTop]
      (fun k => rectDelta (k+1)) := by
    obtain ⟨C,hC⟩ := isBigO_iff.mp hTot
    apply isBigO_iff.mpr
    refine ⟨C,hC.mono ?_⟩
    intro k hk
    have hD₀ := rectOutputDivergence_nonneg W (c.code k) (r k).first (r k).second
      (r k).first_nonempty (r k).second_nonempty hW ((sub_pos.mpr ε.2.2).trans_le (r k).success_ge)
    have hdef := rectDeficit_nonneg (W := W) (α := α) (c.code k) (r k).first_nonempty (r k).second_nonempty
    rw [Real.norm_eq_abs,abs_of_nonneg hD₀]
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg hD₀ hdef)] at hk
    exact (le_add_of_nonneg_right hdef).trans hk
  exact converseUpper_of_selected_cells hW p₀ q₀ c r P S
    (exists_cell_pair_with_weak_limit source hW hOpt.first_pmf hOpt.second_pmf hRank hTwo hB c r P S KH KΦ hKH hKΦ hb hbad hD)

/-- Same parameter and conclusion types as the previous Theorem 2 entry
point, with Lemma 12's integrated characteristic-function selector. -/
theorem weightedSumRate_secondOrder_converse (W : Channel X₁ X₂ Y) (α : Ioc (0:ℝ) 1)
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ)
    (inner : ∀ ε, ScarlettLocalInnerBound W ε) (tan : TanDiscrepancySelection)
    (subGauss : VershyninSubgaussian.{0}) (source : ScalarHansonWrightMGF.{v})
    (comp : VanHandelGaussianComparison.{u,0}) (hua : HuaGaussianDensityCoupling.{u,0})
    (tr : CaffarelliGaussianTransport.{u}) (conc : GaussianLipschitzConcentration.{u})
    (chen : ChenGaussianCumulantBound.{u}) : weightedSumConverseStatement W α p₁ p₂ := by
  intro hW hOpt hGap hRank hTwo ε
  exact converse source hW hOpt hGap hRank hTwo (inner ε) tan subGauss
    (DMMAC.cell_characteristic_gaussian_limit source comp hua tr conc chen hW hOpt hGap hRank hTwo (inner ε))

end
end DMMAC.Submission.CellIntegral