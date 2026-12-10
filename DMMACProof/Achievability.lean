import DMMACProof.LocalRates
import DMMACProof.GaussianReflection
import DMMACProof.InformationDensity
import DMMACProof.Dispersion

/-! Section II-C. The local constant-composition inner bound is the only outside
input to the weighted achievability theorem. -/
namespace DMMAC

open InfoTheory Set Filter Topology Asymptotics
open scoped BigOperators

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- In (16) the law and the two information densities use the same marginals. -/
noncomputable def dispersion (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := ccDispersion W p₁ p₂ (infoDensity W p₁ p₂)

theorem dispersion_posSemidef (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) : (dispersion W p₁ p₂).PosSemidef :=
  ccDispersion_posSemidef W h₁ h₂ _

/-- Equation (17): the second user's separate constraint is slack at the corner. -/
def positiveGap (W : Channel X₁ X₂ Y) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : Prop :=
  0 < condMutualInfo (macJoint p₁ p₂ W.transition) (fun z => z.1.1) (fun z => z.1.2) Prod.snd

theorem positiveGap_iff_inactive (W : Channel X₁ X₂ Y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    positiveGap W p₁ p₂ ↔ (productCorner W p₁ p₂).2 < macInfo₂ p₁ p₂ W.transition := by
  unfold positiveGap
  rw [← productCorner_verticalGap W h₁ h₂]
  exact sub_pos

/-- A positive-weight support point lies on the boundary in the ambient rate plane. -/
private theorem frontier_of_optimal (W : Channel X₁ X₂ Y) (α : Set.Ioc (0:ℝ) 1)
    {R : ℝ × ℝ} (hr : R ∈ capacityRegion W) (hopt : weightedRate α.1 R = weightedCapacity W α) :
    R ∈ frontier (macCapacityRegion W.transition) := by
  refine ⟨subset_closure hr.2, ?_⟩
  intro h
  obtain ⟨r, hpos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  let R' : ℝ × ℝ := (R.1 + r/2, R.2)
  have hinside : R' ∈ Metric.ball R r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    change dist (R.1 + r/2) R.1 < r ∧ dist R.2 R.2 < r
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity), dist_self]
    exact ⟨by linarith, hpos⟩
  have hR' : R' ∈ capacityRegion W :=
    ⟨⟨add_nonneg hr.1.1 (by positivity), hr.1.2⟩, hball hinside⟩
  have hup := (weightedCapacity_isGreatest W α).2 ⟨R', hR', rfl⟩
  change R.1 + r/2 + α.1*R.2 ≤ _ at hup
  change R.1 + α.1*R.2 = _ at hopt
  linarith

/-- The beta=0, no-time-sharing, two-active-coordinate instance of Theorem 1
of Scarlett, Martinez and Guillén i Fàbregas, (20). The local offsets are in
the *individual-user* coordinates of that source. No weighted objective occurs. -/
def ScarlettLocalInnerBound (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1) : Prop :=
  ∀ (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ), IsPMF p₁ → IsPMF p₂ →
    ∀ R : ℝ × ℝ, R ∈ frontier (macCapacityRegion W.transition) → R ∈ productPentagon W p₁ p₂ →
      (0 < R.1 ∨ 0 < R.2) →
      R.1 = macInfo₁ p₁ p₂ W.transition → R.2 < macInfo₂ p₁ p₂ W.transition →
      R.1 + R.2 = macInfo₁₂ p₁ p₂ W.transition →
      ∀ L : ℝ × ℝ, reflectedFeasible (dispersion W p₁ p₂) ε ![L.1, L.1+L.2] →
        L ∈ localRateRegion W ε R

private theorem corner_local_offsets (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    (α : Set.Ioc (0:ℝ) 1) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hp : IsUniqueProductMaximizer W α p₁ p₂) (hgap : positiveGap W p₁ p₂)
    (source : ScarlettLocalInnerBound W ε) {b : Fin 2 → ℝ}
    (hb : gaussianFeasible (dispersion W p₁ p₂) ε b) :
    (b 0, b 1 - b 0) ∈ localRateRegion W ε (productCorner W p₁ p₂) := by
  let R := productCorner W p₁ p₂
  have hR : R ∈ productPentagon W p₁ p₂ := productCorner_mem W hp.first_pmf hp.second_pmf
  have hs : R.1 + R.2 = macInfo₁₂ p₁ p₂ W.transition := by dsimp [R, productCorner]; ring
  have hin := (positiveGap_iff_inactive W hp.first_pmf hp.second_pmf).mp hgap
  have hpos : 0 < R.1 ∨ 0 < R.2 := by
    have hlt : R.2 < R.1 + R.2 := hin.trans_le
      ((macInfo₂_le_macInfo₁₂ hp.first_pmf hp.second_pmf W.stochastic).trans hs.ge)
    exact Or.inl (by linarith)
  have hfront := frontier_of_optimal W α
    (productPentagon_subset_capacityRegion W hp.first_pmf hp.second_pmf hR)
    ((weightedRate_productCorner W α.1 p₁ p₂).trans hp.attains)
  apply source p₁ p₂ hp.first_pmf hp.second_pmf R hfront hR hpos rfl hin hs
  have he : (![b 0, b 0 + (b 1 - b 0)] : Fin 2 → ℝ) = b := by
    funext i
    fin_cases i <;> simp
  change reflectedFeasible (dispersion W p₁ p₂) ε ![b 0, b 0 + (b 1 - b 0)]
  rw [he]
  exact (reflectedFeasible_iff _ (dispersion_posSemidef W hp.first_pmf hp.second_pmf) ε b).2 hb

/-- Equations (19) and (20) with one admissible code for both inequalities. -/
theorem scarlett_active_logSizes (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    (α : Set.Ioc (0:ℝ) 1) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hp : IsUniqueProductMaximizer W α p₁ p₂) (hgap : positiveGap W p₁ p₂)
    (source : ScarlettLocalInnerBound W ε) {b : Fin 2 → ℝ}
    (hb : gaussianFeasible (dispersion W p₁ p₂) ε b) :
    ∃ r : ℕ → ℝ, r =o[atTop] sqrtBlock ∧ ∀ᶠ k in atTop,
      ∃ (M₁ M₂ : ℕ) (c : Code X₁ X₂ Y (k+1) M₁ M₂), IsCode W ε.1 c ∧
        blockLengthReal k * macInfo₁ p₁ p₂ W.transition + sqrtBlock k * b 0 + r k ≤ Real.log M₁ ∧
        blockLengthReal k * macInfo₁₂ p₁ p₂ W.transition + sqrtBlock k * b 1 + r k ≤ Real.log (M₁*M₂ : ℝ) := by
  have h := localRateRegion_active_bounds W ε (corner_local_offsets W ε α hp hgap source hb)
  simpa [productCorner, add_sub_cancel] using h

/-- Equation (21), still for each fixed feasible pair. -/
theorem scarlett_weighted_code (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    (α : Set.Ioc (0:ℝ) 1) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hp : IsUniqueProductMaximizer W α p₁ p₂) (hgap : positiveGap W p₁ p₂)
    (source : ScarlettLocalInnerBound W ε) {b : Fin 2 → ℝ}
    (hb : gaussianFeasible (dispersion W p₁ p₂) ε b) :
    ∃ r : ℕ → ℝ, r =o[atTop] sqrtBlock ∧ ∀ᶠ k in atTop,
      ∃ (M₁ M₂ : ℕ) (c : Code X₁ X₂ Y (k+1) M₁ M₂), IsCode W ε.1 c ∧
        blockLengthReal k * weightedCapacity W α + sqrtBlock k * thresholdObjective α.1 b + r k
          ≤ weightedLogSize α.1 M₁ M₂ := by
  obtain ⟨r,hr,hev⟩ := scarlett_active_logSizes W ε α hp hgap source hb
  refine ⟨r,hr,?_⟩
  filter_upwards [hev] with k hk
  obtain ⟨M₁,M₂,c,hc,hx,hy⟩ := hk
  refine ⟨M₁,M₂,c,hc,?_⟩
  rw [Real.log_mul (by exact_mod_cast hc.first_size_pos.ne') (by exact_mod_cast hc.second_size_pos.ne')] at hy
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr α.2.2))
    (mul_le_mul_of_nonneg_left hy α.2.1.le)
  rw [← hp.attains]
  unfold productObjective thresholdObjective weightedLogSize
  linarith only [hcomb]

/-- Theorem 1, equation (23). The remainder is one-sided in the asserted
inequality and is little-o of the square root of blocklength. -/
theorem secondOrder_achievability (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    (α : Set.Ioc (0:ℝ) 1) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hp : IsUniqueProductMaximizer W α p₁ p₂) (hgap : positiveGap W p₁ p₂)
    (source : ScarlettLocalInnerBound W ε) :
    ∃ r : ℕ → ℝ, r =o[atTop] sqrtBlock ∧ ∀ᶠ k in atTop,
      blockLengthReal k * weightedCapacity W α +
        sqrtBlock k * gaussianCoefficient (dispersion W p₁ p₂) ε α + r k
          ≤ cStar W ⟨k+1,Nat.succ_pos k⟩ ε α := by
  apply lowerExpansion_of_eventually
  intro t ht
  obtain ⟨_,⟨b,hb,rfl⟩,hlt,_⟩ := (gaussianCoefficient_isLUB (dispersion W p₁ p₂) ε α).exists_between ht
  obtain ⟨r,hr,hev⟩ := scarlett_weighted_code W ε α hp hgap source hb
  have hlim := (isLittleO_iff_tendsto (fun k h => ((sqrtBlock_pos k).ne' h).elim)).1 hr
  have htol := hlim.eventually (lt_mem_nhds (show t - thresholdObjective α.1 b < 0 by linarith))
  filter_upwards [hev,htol] with k hk hsmall
  obtain ⟨M₁,M₂,c,hc,hcode⟩ := hk
  have ht' := (lt_div_iff₀ (sqrtBlock_pos k)).1 hsmall
  apply le_trans _ ((cStar_isGreatest W ⟨k+1,Nat.succ_pos k⟩ ε α).2 ⟨M₁,M₂,c,hc,rfl⟩)
  linarith only [ht',hcode]

end DMMAC
