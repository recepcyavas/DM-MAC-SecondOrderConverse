import DMMACProof.SecondOrderOrder
import DMMACProof.ConverseChannel

/-! Statement of Theorem 2 and the opening reduction in Section III.
`weightedSumConverseStatement` is a proof target. The reductions below do not assert it. -/
namespace DMMAC
open InfoTheory Asymptotics Filter Topology

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

def converseUpper (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    (α : Set.Ioc (0:ℝ) 1) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : Prop :=
  ∃ r : ℕ → ℝ, r =o[atTop] sqrtBlock ∧ ∀ᶠ k : ℕ in atTop,
    cStar W ⟨k+1,Nat.succ_pos k⟩ ε α ≤ blockLengthReal k * weightedCapacity W α +
      sqrtBlock k * gaussianCoefficient (dispersion W p₁ p₂) ε α + r k

/-- Equations (26)–(29), with the paper's error probability quantified after
the fixed channel and weight. No proof of this target is imported. -/
def weightedSumConverseStatement (W : Channel X₁ X₂ Y) (α : Set.Ioc (0:ℝ) 1)
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : Prop :=
  (∀ x y, 0 < W.transition x y) → IsUniqueProductMaximizer W α p₁ p₂ →
  positiveGap W p₁ p₂ → outputRankCondition W p₁ p₂ → twoUseCondition W p₁ p₂ →
  ∀ ε : Set.Ioo (0:ℝ) 1, converseUpper W ε α p₁ p₂

/-- Corollary 1 as a deduction from the one-sided converse and the local
achievability theorem. -/
theorem expansion_of_upper (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    (α : Set.Ioc (0:ℝ) 1) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hp : IsUniqueProductMaximizer W α p₁ p₂) (hg : positiveGap W p₁ p₂)
    (inner : ScarlettLocalInnerBound W ε) (upper : converseUpper W ε α p₁ p₂) :
    (fun k : ℕ => cStar W ⟨k+1,Nat.succ_pos k⟩ ε α - blockLengthReal k * weightedCapacity W α -
      sqrtBlock k * gaussianCoefficient (dispersion W p₁ p₂) ε α) =o[atTop] sqrtBlock := by
  obtain ⟨l, hl, hlo⟩ := secondOrder_achievability W ε α hp hg inner
  obtain ⟨u, hu, hup⟩ := upper
  apply isLittleO_iff.2
  intro δ hδ
  filter_upwards [hl.bound hδ, hu.bound hδ, hlo, hup] with k h₁ h₂ h₃ h₄
  simp only [Real.norm_eq_abs] at h₁ h₂ ⊢
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1], by linarith [(abs_le.mp h₂).2]⟩

structure OptimalCodeSequence (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    (α : Set.Ioc (0:ℝ) 1) where
  m₁ : ℕ → ℕ
  m₂ : ℕ → ℕ
  code : (k : ℕ) → Code X₁ X₂ Y (k+1) (m₁ k) (m₂ k)
  admissible : ∀ k, IsCode W ε.1 (code k)
  attains : ∀ k, weightedLogSize α.1 (m₁ k) (m₂ k) = cStar W ⟨k+1,Nat.succ_pos k⟩ ε α

theorem exists_optimalCodeSequence (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    (α : Set.Ioc (0:ℝ) 1) : Nonempty (OptimalCodeSequence W ε α) := by
  have hex (k : ℕ) := (cStar_isGreatest W ⟨k+1,Nat.succ_pos k⟩ ε α).1
  choose m₁ m₂ c hc hsize using hex
  exact ⟨⟨m₁,m₂,c,hc,fun k => (hsize k).symm⟩⟩

/-- Lower bound at the beginning of the converse, deduced from Theorem 1. -/
theorem optimalCodeSequence_lower (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    (α : Set.Ioc (0:ℝ) 1) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hp : IsUniqueProductMaximizer W α p₁ p₂) (hg : positiveGap W p₁ p₂)
    (inner : ScarlettLocalInnerBound W ε) (c : OptimalCodeSequence W ε α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k : ℕ in atTop,
      blockLengthReal k * weightedCapacity W α - K * sqrtBlock k ≤
        weightedLogSize α.1 (c.m₁ k) (c.m₂ k) := by
  let B := gaussianCoefficient (dispersion W p₁ p₂) ε α
  obtain ⟨r, hr, hlo⟩ := secondOrder_achievability W ε α hp hg inner
  refine ⟨1 + |B|, by positivity, ?_⟩
  filter_upwards [hr.bound (show (0:ℝ)<1 by norm_num), hlo] with k h hk
  simp only [Real.norm_eq_abs, abs_of_nonneg (sqrtBlock_pos k).le, one_mul] at h
  change blockLengthReal k * weightedCapacity W α + sqrtBlock k * B + r k ≤ _ at hk
  rw [c.attains k]
  have ht := mul_le_mul_of_nonneg_right (neg_abs_le B) (sqrtBlock_pos k).le
  nlinarith only [ht, hk, (abs_le.mp h).1]

/-- An upper little-o statement is equivalent to the eventual upper tests on
the normalized excess. This equivalence requires no boundedness in advance. -/
private theorem upper_iff_tests (f : ℕ → ℝ) (C B : ℝ) :
    (∃ r : ℕ → ℝ, r =o[atTop] sqrtBlock ∧ ∀ᶠ k : ℕ in atTop,
        f k ≤ blockLengthReal k*C + sqrtBlock k*B + r k) ↔
      ∀ t > B, ∀ᶠ k : ℕ in atTop, (f k - blockLengthReal k*C)/sqrtBlock k ≤ t := by
  constructor
  · rintro ⟨r,hr,h⟩ t ht
    filter_upwards [h, hr.bound (sub_pos.mpr ht)] with k hk hsmall
    simp only [Real.norm_eq_abs, abs_of_nonneg (sqrtBlock_pos k).le] at hsmall
    apply (div_le_iff₀ (sqrtBlock_pos k)).2
    nlinarith only [hk, (abs_le.mp hsmall).2]
  · intro h
    have hlower : ∀ t < -B, ∀ᶠ k : ℕ in atTop,
        blockLengthReal k * (-C) + sqrtBlock k * t ≤ -f k := by
      intro t ht
      filter_upwards [h (-t) (by linarith)] with k hk
      have hu := (div_le_iff₀ (sqrtBlock_pos k)).mp hk
      nlinarith only [hu]
    obtain ⟨r,hr,hl⟩ := lowerExpansion_of_eventually hlower
    refine ⟨fun k => -(r k), hr.neg_left, ?_⟩
    filter_upwards [hl] with k hk
    linarith only [hk]

/-- The opening limsup target is equivalent to the upper expansion. The two
published bounds give eventual boundedness of the real normalized excess;
neither supplies the sharp limsup inequality. -/
theorem converseUpper_iff_optimal_limsup (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    (α : Set.Ioc (0:ℝ) 1) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hp : IsUniqueProductMaximizer W α p₁ p₂) (hg : positiveGap W p₁ p₂)
    (inner : ScarlettLocalInnerBound W ε) (outer : KosutRegionalOuterBound W ε)
    (c : OptimalCodeSequence W ε α) :
    converseUpper W ε α p₁ p₂ ↔
      Filter.limsup (fun k : ℕ => (weightedLogSize α.1 (c.m₁ k) (c.m₂ k) -
        blockLengthReal k * weightedCapacity W α)/sqrtBlock k) atTop ≤
        gaussianCoefficient (dispersion W p₁ p₂) ε α := by
  let s (k : ℕ) := (cStar W ⟨k+1,Nat.succ_pos k⟩ ε α -
    blockLengthReal k * weightedCapacity W α)/sqrtBlock k
  obtain ⟨K, h⟩ := isBigO_iff.mp (secondOrder_excess_isBigO W ε α hp hg inner outer)
  have hbounds : ∀ᶠ k in atTop, -K ≤ s k ∧ s k ≤ K := by
    filter_upwards [h] with k hk
    simp only [Real.norm_eq_abs, abs_of_nonneg (sqrtBlock_pos k).le] at hk
    exact ⟨(le_div_iff₀ (sqrtBlock_pos k)).2 (by linarith [(abs_le.mp hk).1]),
      (div_le_iff₀ (sqrtBlock_pos k)).2 (abs_le.mp hk).2⟩
  simp_rw [c.attains]
  exact (upper_iff_tests _ _ _).trans
    (limsup_le_iff' (isCoboundedUnder_le_of_eventually_le atTop (hbounds.mono fun _ hk => hk.1))
      (isBoundedUnder_of_eventually_le (hbounds.mono fun _ hk => hk.2))).symm

end DMMAC
