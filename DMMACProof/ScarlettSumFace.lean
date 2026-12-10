import DMMACProof.Achievability
import DMMACProof.MaximalErrorComparison

/-! The constant-composition inner bound on the open sum-rate face. -/
namespace DMMAC

open InfoTheory Set Filter Topology Asymptotics

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The no-time-sharing, single-active-sum instance of Scarlett, Martinez and
Guillén i Fàbregas, Theorem 1 and (21). -/
def ScarlettSumFaceInnerBound (W : Channel X₁ X₂ Y) (ε : Ioo (0:ℝ) 1) : Prop :=
  ∀ (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ), IsPMF p₁ → IsPMF p₂ →
    ∀ R : ℝ × ℝ, R ∈ frontier (macCapacityRegion W.transition) → R ∈ productPentagon W p₁ p₂ →
      0 < R.1 → 0 < R.2 →
      R.1 < macInfo₁ p₁ p₂ W.transition → R.2 < macInfo₂ p₁ p₂ W.transition →
      R.1 + R.2 = macInfo₁₂ p₁ p₂ W.transition →
      ∀ L : ℝ × ℝ, L.1 + L.2 ≤ -Real.sqrt (dispersion W p₁ p₂ 1 1) * normalTailInv ε →
        L ∈ localRateRegion W ε R

private theorem sumFace_frontier (W : Channel X₁ X₂ Y) (α : Ioc (0:ℝ) 1)
    {R : ℝ × ℝ} (hR : R ∈ capacityRegion W) (hopt : weightedRate α.1 R = weightedCapacity W α) :
    R ∈ frontier (macCapacityRegion W.transition) := by
  refine ⟨subset_closure hR.2, ?_⟩
  intro hi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let R' : ℝ × ℝ := (R.1 + r/2,R.2)
  have hinside : R' ∈ Metric.ball R r := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    change dist (R.1+r/2) R.1 < r ∧ dist R.2 R.2 < r
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity),dist_self]
    exact ⟨by linarith,hr⟩
  have hR' : R' ∈ capacityRegion W :=
    ⟨⟨add_nonneg hR.1.1 (by positivity),hR.1.2⟩,hball hinside⟩
  have hle := (weightedCapacity_isGreatest W α).2 ⟨R',hR',rfl⟩
  change R.1+r/2+α.1*R.2 ≤ weightedCapacity W α at hle
  change R.1+α.1*R.2 = weightedCapacity W α at hopt
  linarith

/-- The midpoint of the maximizing sum-rate segment lies strictly within both
individual constraints when the conditional-dependence gap is positive. -/
private theorem exists_strict_sum_face (W : Channel X₁ X₂ Y) (α : Ioc (0:ℝ) 1)
    (hα : α.1 = 1) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (hp : IsPMF p₁) (hq : IsPMF p₂)
    (hmax : macInfo₁₂ p₁ p₂ W.transition = weightedCapacity W α) (hgap : positiveGap W p₁ p₂) :
    ∃ R : ℝ × ℝ, R ∈ frontier (macCapacityRegion W.transition) ∧ R ∈ productPentagon W p₁ p₂ ∧
      0 < R.1 ∧ 0 < R.2 ∧
      R.1 < macInfo₁ p₁ p₂ W.transition ∧ R.2 < macInfo₂ p₁ p₂ W.transition ∧
      R.1 + R.2 = macInfo₁₂ p₁ p₂ W.transition := by
  let I₁ := macInfo₁ p₁ p₂ W.transition
  let I₂ := macInfo₂ p₁ p₂ W.transition
  let Isum := macInfo₁₂ p₁ p₂ W.transition
  have h₁ : I₁ ≤ Isum := macInfo₁_le_macInfo₁₂ hp hq W.stochastic
  have h₂ : I₂ ≤ Isum := macInfo₂_le_macInfo₁₂ hp hq W.stochastic
  have hs : Isum < I₁+I₂ := by
    have h := (positiveGap_iff_inactive W hp hq).mp hgap
    change Isum-I₁ < I₂ at h
    linarith
  let R : ℝ × ℝ := ((Isum+I₁-I₂)/2,(Isum+I₂-I₁)/2)
  have hR₁ : 0 < R.1 := by dsimp [R]; linarith
  have hR₂ : 0 < R.2 := by dsimp [R]; linarith
  have hl : R.1 < I₁ := by dsimp [R]; linarith
  have hr : R.2 < I₂ := by dsimp [R]; linarith
  have hsum : R.1+R.2 = Isum := by dsimp [R]; ring
  have hR : R ∈ productPentagon W p₁ p₂ := ⟨hR₁.le,hR₂.le,hl.le,hr.le,hsum.le⟩
  have hopt : weightedRate α.1 R = weightedCapacity W α := by
    simpa only [weightedRate,hα,one_mul] using hsum.trans hmax
  exact ⟨R,sumFace_frontier W α (productPentagon_subset_capacityRegion W hp hq hR) hopt,
    hR,hR₁,hR₂,hl,hr,hsum⟩

/-- The paired-channel log-size lower expansion obtained from the scalar
constant-composition bound at an interior point of the sum-rate face. -/
theorem scarlett_sum_logSizes (W : Channel X₁ X₂ Y) (ε : Ioo (0:ℝ) 1)
    (α : Ioc (0:ℝ) 1) (hα : α.1 = 1) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hp : IsPMF p₁) (hq : IsPMF p₂)
    (hmax : macInfo₁₂ p₁ p₂ W.transition = weightedCapacity W α) (hgap : positiveGap W p₁ p₂)
    (source : ScarlettSumFaceInnerBound W ε) :
    ∃ r : ℕ → ℝ, r =o[atTop] sqrtBlock ∧ ∀ᶠ k in atTop,
      ∃ (M₁ M₂ : ℕ) (c : Code X₁ X₂ Y (k+1) M₁ M₂), IsCode W ε.1 c ∧
        blockLengthReal k * macInfo₁₂ p₁ p₂ W.transition +
          sqrtBlock k * (-Real.sqrt (dispersion W p₁ p₂ 1 1) * normalTailInv ε) + r k ≤
          Real.log (M₁*M₂ : ℝ) := by
  obtain ⟨R,hfront,hR,hR₁,hR₂,h₁,h₂,hsum⟩ := exists_strict_sum_face W α hα hp hq hmax hgap
  let B := -Real.sqrt (dispersion W p₁ p₂ 1 1) * normalTailInv ε
  have hL : (0,B) ∈ localRateRegion W ε R :=
    source p₁ p₂ hp hq R hfront hR hR₁ hR₂ h₁ h₂ hsum (0,B) (by simp [B])
  obtain ⟨r,hr,hcode⟩ := localRateRegion_active_bounds W ε hL
  refine ⟨r,hr,?_⟩
  filter_upwards [hcode] with k hk
  obtain ⟨M₁,M₂,c,hc,_,hs⟩ := hk
  exact ⟨M₁,M₂,c,hc,by simpa only [hsum,zero_add] using hs⟩

end DMMAC

