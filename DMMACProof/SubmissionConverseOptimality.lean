import DMMACProof.Achievability
import InfoTheoryLib.Network.MACBounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Conditional means at a maximizing product distribution

We differentiate on the face of the two probability simplices that contains
the given input law. A zero-probability output of any marginal stays zero on
this face, so the argument also applies to channels with zero entries.
-/

namespace DMMAC.Submission

open InfoTheory Filter Topology
open Finset hiding expect
open Classical
noncomputable section

variable {Ω A : Type*} [Fintype Ω] [Fintype A]

private def line (p q : Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  fun z => p z + t * (q z - p z)

omit [Fintype Ω] in
private theorem line_zero (p q : Ω → ℝ) : line p q 0 = p := by
  funext z
  simp [line]

private theorem line_pmf_near {p q : Ω → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (hac : AbsCont q p) : ∀ᶠ t : ℝ in 𝓝 0, IsPMF (line p q t) := by
  have hnear (z : Ω) : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ line p q t z := by
    by_cases hz : p z = 0
    · simp [line, hz, hac z hz]
    · have h : ContinuousAt (fun t => line p q t z) 0 := by unfold line; fun_prop
      exact (h.eventually (lt_mem_nhds (show 0 < line p q 0 z by
        simpa [line] using lt_of_le_of_ne (hp.nonneg z) (Ne.symm hz)))).mono fun _ ht => ht.le
  filter_upwards [eventually_all.mpr hnear] with t ht
  refine ⟨ht, ?_⟩
  simp [line, sum_add_distrib, ← mul_sum, sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one]

omit [Fintype A] in
private theorem dist_line (p q : Ω → ℝ) (g : Ω → A) (t : ℝ) :
    InfoTheory.dist (line p q t) g = line (InfoTheory.dist p g) (InfoTheory.dist q g) t := by
  funext a
  simp only [InfoTheory.dist, line, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split_ifs <;> ring

omit [Fintype A] in
private theorem dist_ac {p q : Ω → ℝ} (hp : IsPMF p) (hac : AbsCont q p) (g : Ω → A) :
    AbsCont (InfoTheory.dist q g) (InfoTheory.dist p g) := by
  intro a ha
  apply sum_eq_zero
  intro x _
  by_cases hx : g x = a
  · exact ite_eq_left hx |>.trans (hac _ (eq_zero_of_dist_eq_zero hp g (hx ▸ ha)))
  · exact ite_eq_right hx

private def meanLogMass (p : Ω → ℝ) (g : Ω → A) : ℝ :=
  ∑ a, InfoTheory.dist p g a * Real.log (InfoTheory.dist p g a)

private theorem xlogx_affine (a b : ℝ) (hz : a = 0 → b = 0) :
    HasDerivAt (fun t : ℝ => (a+t*(b-a)) * Real.log (a+t*(b-a)))
      ((Real.log a+1)*(b-a)) 0 := by
  by_cases ha : a = 0
  · simpa [ha, hz ha] using (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  · let f (t : ℝ) := a+t*(b-a)
    have hd : HasDerivAt f (b-a) 0 := by
      simpa only [f, id_eq, one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (b-a)).const_add a
    have hf : f 0 = a := by simp [f]
    have h := hd.mul (hd.log (hf.trans_ne ha))
    rw [hf] at h
    convert h using 1
    field_simp

private theorem hasDerivAt_meanLogMass {p q : Ω → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (hac : AbsCont q p) (g : Ω → A) :
    HasDerivAt (fun t => meanLogMass (line p q t) g)
      (expect q (fun z => Real.log (InfoTheory.dist p g (g z))) -
       expect p (fun z => Real.log (InfoTheory.dist p g (g z)))) 0 := by
  let P := InfoTheory.dist p g
  let Q := InfoTheory.dist q g
  have hterm (a : A) :
      HasDerivAt (fun t => line P Q t a * Real.log (line P Q t a))
        ((Real.log (P a) + 1) * (Q a - P a)) 0 := by
    exact xlogx_affine (P a) (Q a) (dist_ac hp hac g a)
  have hd := HasDerivAt.fun_sum (u := univ) (fun a _ => hterm a)
  have hval : (∑ a, (Real.log (P a) + 1) * (Q a - P a)) =
      expect q (fun z => Real.log (P (g z))) - expect p (fun z => Real.log (P (g z))) := by
    have e (r : Ω → ℝ) : expect r (fun z => Real.log (P (g z))) =
        ∑ a, InfoTheory.dist r g a * Real.log (P a) := by
      simpa only [expect, mul_comm (Real.log _)] using (sum_dist_mul r g (fun a => Real.log (P a))).symm
    rw [e, e]
    have hP := (hp.dist g).sum_eq_one
    have hQ := (hq.dist g).sum_eq_one
    change ∑ a, P a = 1 at hP
    change ∑ a, Q a = 1 at hQ
    simp only [add_mul, mul_sub, one_mul, sum_add_distrib, sum_sub_distrib, hP, hQ,
      mul_comm (Real.log _)]
    dsimp only [P, Q]
    ring
  rw [← hval]
  simpa only [meanLogMass, dist_line, P, Q] using hd

private theorem line_expect (p q : Ω → ℝ) (f : Ω → ℝ) (t : ℝ) :
    expect (line p q t) f = expect p f + t * (expect q f - expect p f) := by
  simp only [expect, line, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

local notation "Observation" => MACObservation X₁ X₂ Y
private abbrev secondInput (z : Observation) := z.1.2
private abbrev secondOutput (z : Observation) := (z.1.2, z.2)

private def derivativeDensity (W : Channel X₁ X₂ Y) (α : ℝ) (μ : Observation → ℝ) (z : Observation) : ℝ :=
  Real.log (W.transition z.1 z.2) + (1-α) *
    (Real.log (InfoTheory.dist μ secondInput (secondInput z)) -
      Real.log (InfoTheory.dist μ secondOutput (secondOutput z))) -
    α * Real.log (InfoTheory.dist μ Prod.snd z.2)

private def entropyObjective (W : Channel X₁ X₂ Y) (α : ℝ) (μ : Observation → ℝ) : ℝ :=
  expect μ (fun z => Real.log (W.transition z.1 z.2)) +
    (1-α) * (meanLogMass μ secondInput - meanLogMass μ secondOutput) -
    α * meanLogMass μ Prod.snd

private theorem meanLogMass_eq (μ : Ω → ℝ) (g : Ω → A) : meanLogMass μ g =
    expect μ (fun z => Real.log (InfoTheory.dist μ g (g z))) := by
  simpa only [expect, meanLogMass, mul_comm (Real.log _)] using
    sum_dist_mul μ g (fun a => Real.log (InfoTheory.dist μ g a))

private theorem expect_derivativeDensity (W : Channel X₁ X₂ Y) (α : ℝ) (μ ν : Observation → ℝ) :
    expect ν (derivativeDensity W α μ) =
      expect ν (fun z => Real.log (W.transition z.1 z.2)) +
      (1-α) * (expect ν (fun z => Real.log (InfoTheory.dist μ secondInput (secondInput z))) -
        expect ν (fun z => Real.log (InfoTheory.dist μ secondOutput (secondOutput z)))) -
      α * expect ν (fun z => Real.log (InfoTheory.dist μ Prod.snd z.2)) := by
  change expect ν (fun z => _ + (1-α) * (_-_) - α * _) = _
  rw [expect_sub, expect_add, expect_const_mul, expect_const_mul, expect_sub]

private theorem entropyObjective_eq (W : Channel X₁ X₂ Y) (α : ℝ) (μ : Observation → ℝ) :
    entropyObjective W α μ = expect μ (derivativeDensity W α μ) := by
  rw [expect_derivativeDensity]
  simp only [entropyObjective, meanLogMass_eq]

/-- The information density denoted by `imath^(alpha)` in Section II. -/
def weightedInformationDensity (W : Channel X₁ X₂ Y) (α : ℝ) (p : X₁ → ℝ) (q : X₂ → ℝ)
    (z : Observation) : ℝ :=
  (1-α) * infoDensity W p q z 0 + α * infoDensity W p q z 1

private theorem derivativeDensity_eq (W : Channel X₁ X₂ Y) (α : ℝ)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hp : IsPMF p) (hq : IsPMF q) (z : Observation)
    (hz : 0 < macJoint p q W.transition z) :
    derivativeDensity W α (macJoint p q W.transition) z = weightedInformationDensity W α p q z := by
  obtain ⟨hw, hy, hy'⟩ := infoDensity_support W hp hq z hz
  have hqz : 0 < q z.1.2 := by
    have hd := dist_pos (macJoint_isPMF hp hq W.stochastic) secondInput hz
    simpa only [secondInput, dist_macJoint_snd hp W.stochastic] using hd
  unfold derivativeDensity weightedInformationDensity
  have hby : InfoTheory.dist (macJoint p q W.transition) secondOutput (secondOutput z) =
      q z.1.2 * outputGivenSecond W p z.1.2 z.2 := by
    rw [show secondOutput (X₁ := X₁) (X₂ := X₂) (Y := Y) = pair secondInput Prod.snd from rfl,
      dist_macJoint_snd_out hp W.stochastic, dist_macJoint_snd hp W.stochastic]
    rfl
  rw [hby, Real.log_mul hqz.ne' hy.ne', ← outputLaw_eq_marginal]
  simp only [secondInput, dist_macJoint_snd hp W.stochastic, infoDensity, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.log_div hw.ne' hy.ne', Real.log_div hw.ne' hy'.ne']
  ring

private theorem weighted_expect (W : Channel X₁ X₂ Y) (α : ℝ)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    expect (macJoint p q W.transition) (weightedInformationDensity W α p q) =
      productObjective W α p q := by
  change expect _ (fun z => (1-α) * infoDensity W p q z 0 + α * infoDensity W p q z 1) = _
  rw [expect_add, expect_const_mul, expect_const_mul]
  simp only [expect, productObjective, mul_comm (infoDensity _ _ _ _ _),
    mean_infoDensity_zero W hp hq, mean_infoDensity_one W hp hq]

private theorem expect_eq_on_support (μ : Ω → ℝ) (hμ : IsPMF μ) (f g : Ω → ℝ)
    (h : ∀ z, 0 < μ z → f z = g z) : expect μ f = expect μ g := by
  apply sum_congr rfl
  intro z _
  rcases (hμ.nonneg z).eq_or_lt with hz | hz
  · simp [← hz]
  · rw [h z hz]

private theorem entropyObjective_product (W : Channel X₁ X₂ Y) (α : ℝ)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    entropyObjective W α (macJoint p q W.transition) = productObjective W α p q := by
  rw [entropyObjective_eq, ← weighted_expect W α hp hq]
  exact expect_eq_on_support _ (macJoint_isPMF hp hq W.stochastic) _ _
    (derivativeDensity_eq W α hp hq)

private theorem hasDerivAt_entropyObjective (W : Channel X₁ X₂ Y) (α : ℝ)
    {μ ν : Observation → ℝ} (hμ : IsPMF μ) (hν : IsPMF ν) (hac : AbsCont ν μ) :
    HasDerivAt (fun t => entropyObjective W α (line μ ν t))
      (expect ν (derivativeDensity W α μ) - expect μ (derivativeDensity W α μ)) 0 := by
  let f := fun (z : Observation) => Real.log (W.transition z.1 z.2)
  have hl : HasDerivAt (fun t => expect (line μ ν t) f) (expect ν f-expect μ f) 0 := by
    simpa only [line_expect, id_eq, one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const
      (expect ν f-expect μ f)).const_add (expect μ f)
  have h := (hl.add (((hasDerivAt_meanLogMass hμ hν hac secondInput).sub
    (hasDerivAt_meanLogMass hμ hν hac secondOutput)).const_mul (1-α))).sub
    ((hasDerivAt_meanLogMass hμ hν hac Prod.snd).const_mul α)
  convert h using 1 <;> first | rfl | (simp only [expect_derivativeDensity, f]; ring)

private theorem expectation_at_face (W : Channel X₁ X₂ Y) (α : Set.Ioc (0:ℝ) 1)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hcap : productObjective W α p q = weightedCapacity W α)
    {ν : Observation → ℝ} (hν : IsPMF ν) (hac : AbsCont ν (macJoint p q W.transition))
    (hprod : ∀ᶠ t : ℝ in 𝓝 0, ∃ p' q', IsPMF p' ∧ IsPMF q' ∧
      line (macJoint p q W.transition) ν t = macJoint p' q' W.transition) :
    expect ν (weightedInformationDensity W α p q) = weightedCapacity W α := by
  let μ := macJoint p q W.transition
  have hμ : IsPMF μ := macJoint_isPMF hp hq W.stochastic
  have hmax : IsLocalMax (fun t => entropyObjective W α (line μ ν t)) 0 := by
    filter_upwards [hprod] with t ht
    obtain ⟨p',q',hp',hq',ht⟩ := ht
    change entropyObjective W α (line _ _ t) ≤ entropyObjective W α (line _ _ 0)
    rw [ht, line_zero, entropyObjective_product W _ hp' hq',
      entropyObjective_product W _ hp hq, hcap]
    exact productObjective_le_weightedCapacity W α hp' hq'
  have h := hmax.hasDerivAt_eq_zero (hasDerivAt_entropyObjective W α hμ hν hac)
  have eqν : expect ν (derivativeDensity W α μ) = expect ν (weightedInformationDensity W α p q) := by
    apply expect_eq_on_support _ hν
    intro z hz
    apply derivativeDensity_eq W α hp hq
    exact lt_of_le_of_ne (hμ.nonneg z) fun he => hz.ne' (hac _ he.symm)
  rw [eqν, ← entropyObjective_eq, entropyObjective_product W _ hp hq,
    hcap] at h
  exact sub_eq_zero.mp h

private def atSymbol (i : A) (j : A) : ℝ := if j = i then 1 else 0

private theorem atSymbol_isPMF (i : A) : IsPMF (atSymbol i) :=
  ⟨fun j => by unfold atSymbol; split_ifs <;> norm_num, by simp [atSymbol]⟩

omit [Fintype A] in
private theorem atSymbol_ac {p : A → ℝ} {i : A} (hi : 0 < p i) : AbsCont (atSymbol i) p := by
  intro j hj
  have hji : j ≠ i := fun e => hi.ne' (e ▸ hj)
  simp [atSymbol, hji]

/-- Equation (optimality) in Section II. Constancy is asserted exactly on each
marginal's positive support. This includes channels with zero entries. -/
theorem optimalityConditionalMeansOfAttains (W : Channel X₁ X₂ Y) (α : Set.Ioc (0:ℝ) 1)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hcap : productObjective W α p q = weightedCapacity W α) :
    (∀ a, 0 < p a → meanGivenFirst W q (weightedInformationDensity W α p q) a =
      weightedCapacity W α) ∧
    (∀ b, 0 < q b → meanGivenSecond W p (weightedInformationDensity W α p q) b =
      weightedCapacity W α) := by
  constructor
  · intro a ha
    let ν := macJoint (atSymbol a) q W.transition
    have hac : AbsCont ν (macJoint p q W.transition) := by
      intro z hz
      change (p z.1.1 * q z.1.2) * W.transition z.1 z.2 = 0 at hz
      change (atSymbol a z.1.1 * q z.1.2) * W.transition z.1 z.2 = 0
      rcases mul_eq_zero.mp hz with h | h
      · rcases mul_eq_zero.mp h with h | h
        · simp [(atSymbol_ac ha) _ h]
        · simp [h]
      · simp [h]
    have h := expectation_at_face W α hp hq hcap
      (macJoint_isPMF (atSymbol_isPMF a) hq W.stochastic) hac (by
        filter_upwards [line_pmf_near hp (atSymbol_isPMF a) (atSymbol_ac ha)] with t ht
        refine ⟨_,q,ht,hq,?_⟩
        funext z
        dsimp [line, macJoint, jointOf, prodDist, ν]
        ring)
    have e (f : Observation → ℝ) : expect ν f = meanGivenFirst W q f a := by
      simp only [ν, expect, meanGivenFirst, macJoint, jointOf, prodDist, Fintype.sum_prod_type,
        atSymbol, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
      simp [sum_ite_irrel, mul_sum, mul_comm, mul_left_comm]
    exact (e _).symm.trans h
  · intro b hb
    let ν := macJoint p (atSymbol b) W.transition
    have hac : AbsCont ν (macJoint p q W.transition) := by
      intro z hz
      change (p z.1.1 * q z.1.2) * W.transition z.1 z.2 = 0 at hz
      change (p z.1.1 * atSymbol b z.1.2) * W.transition z.1 z.2 = 0
      rcases mul_eq_zero.mp hz with h | h
      · rcases mul_eq_zero.mp h with h | h
        · simp [h]
        · simp [(atSymbol_ac hb) _ h]
      · simp [h]
    have h := expectation_at_face W α hp hq hcap
      (macJoint_isPMF hp (atSymbol_isPMF b) W.stochastic) hac (by
        filter_upwards [line_pmf_near hq (atSymbol_isPMF b) (atSymbol_ac hb)] with t ht
        refine ⟨p,_,hp,ht,?_⟩
        funext z
        dsimp [line, macJoint, jointOf, prodDist, ν]
        ring)
    have e (f : Observation → ℝ) : expect ν f = meanGivenSecond W p f b := by
      simp only [ν, expect, meanGivenSecond, macJoint, jointOf, prodDist, Fintype.sum_prod_type,
        atSymbol, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      simp [sum_ite_irrel, mul_sum, mul_comm, mul_left_comm]
    exact (e _).symm.trans h

/-- Specialization of the stationarity identity to the manuscript's unique optimizer. -/
theorem optimalityConditionalMeans (W : Channel X₁ X₂ Y) (α : Set.Ioc (0:ℝ) 1)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hOpt : IsUniqueProductMaximizer W α p q) :
    (∀ a, 0 < p a → meanGivenFirst W q (weightedInformationDensity W α p q) a =
      weightedCapacity W α) ∧
    (∀ b, 0 < q b → meanGivenSecond W p (weightedInformationDensity W α p q) b =
      weightedCapacity W α) :=
  optimalityConditionalMeansOfAttains W α hOpt.first_pmf hOpt.second_pmf hOpt.attains

private theorem variance_eq_zero_of_support_const {p : Ω → ℝ} (hp : IsPMF p) (f : Ω → ℝ)
    (c : ℝ) (h : ∀ z, 0 < p z → f z = c) : variance p f = 0 := by
  have he := expect_eq_on_support p hp f (fun _ => c) h
  rw [expect_const hp] at he
  rw [variance, he]
  calc
    _ = expect p (fun _ => 0) := expect_eq_on_support p hp _ _ fun z hz => by simp [h z hz]
    _ = 0 := expect_const hp _

/-- At the sum rate, the lower-right entry of the constant-composition
dispersion is the ordinary variance of the sum-rate information density. -/
theorem sumDispersionAtOptimizer (W : Channel X₁ X₂ Y) (α : Set.Ioc (0:ℝ) 1)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hOpt : IsUniqueProductMaximizer W α p q)
    (hα : α.1 = 1) :
    dispersion W p q 1 1 = variance (macJoint p q W.transition)
      (fun z => infoDensity W p q z 1) := by
  obtain ⟨hp,hq⟩ := optimalityConditionalMeans W α hOpt
  have hs : weightedInformationDensity W α p q = (fun z => infoDensity W p q z 1) := by
    funext z
    simp [weightedInformationDensity, hα]
  rw [hs] at hp hq
  have h₁ := variance_eq_zero_of_support_const hOpt.first_pmf _ _ hp
  have h₂ := variance_eq_zero_of_support_const hOpt.second_pmf _ _ hq
  rw [variance_eq hOpt.first_pmf] at h₁
  rw [variance_eq hOpt.second_pmf] at h₂
  rw [variance_eq (macJoint_isPMF hOpt.first_pmf hOpt.second_pmf W.stochastic)]
  simp only [dispersion, ccDispersion, Matrix.sub_apply, finiteCovariance, Matrix.of_apply, ← sq]
  linarith

end
end DMMAC.Submission

