import DMMACProof.OptimalFace
import DMMACProof.Maximum

/-! Finite-error local rates, using the closure convention of Scarlett, Martinez and
Guillén i Fàbregas. All blocklengths in these sequences are n = k + 1. -/
namespace DMMAC
open Filter Topology Asymptotics

def blockLengthReal (k : ℕ) : ℝ := ((k+1 : ℕ) : ℝ)
noncomputable def sqrtBlock (k : ℕ) : ℝ := Real.sqrt (blockLengthReal k)

theorem sqrtBlock_pos (k : ℕ) : 0 < sqrtBlock k := by
  unfold sqrtBlock blockLengthReal
  positivity

/-- Choose a single vanishing slack from a family of eventual statements. -/
private theorem vanishing_slack (P : ℝ → ℕ → Prop)
    (h : ∀ δ > 0, ∀ᶠ k in atTop, P δ k) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop, P (e k) k := by
  classical
  let tol (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hex (j : ℕ) : ∃ N, ∀ k ≥ N, P (tol j) k :=
    eventually_atTop.1 (h (tol j) (by dsimp [tol]; positivity))
  choose N hN using hex
  let m (k : ℕ) := Nat.findGreatest (fun j => N j ≤ k) k
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop (max j (N j))] with k hk
    exact Nat.le_findGreatest ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk)
  refine ⟨tol ∘ m, tendsto_one_div_add_atTop_nhds_zero_nat.comp hm, ?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with k hk
  exact hN (m k) k (Nat.findGreatest_spec (P := fun j => N j ≤ k) (Nat.zero_le k) hk)

/-- A vanishing loss on the coefficient scale is little-o on the log-size scale. -/
private theorem slack_littleO {e : ℕ → ℝ} (h : Tendsto e atTop (𝓝 0)) :
    (fun k => -(sqrtBlock k * e k)) =o[atTop] sqrtBlock := by
  apply (isLittleO_iff_tendsto (fun k hk => ((sqrtBlock_pos k).ne' hk).elim)).2
  have hz : Tendsto (fun k => -(e k)) atTop (𝓝 0) := by simpa using h.neg
  refine hz.congr (fun k => ?_)
  field_simp [(sqrtBlock_pos k).ne']

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- Two individual-message lower bounds, on the same code at the specified blocklength. -/
def localCodeAt (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1) (R L : ℝ × ℝ) (k : ℕ) : Prop :=
  ∃ (M₁ M₂ : ℕ) (c : Code X₁ X₂ Y (k+1) M₁ M₂),
    IsCode W ε.1 c ∧
    blockLengthReal k * R.1 + sqrtBlock k * L.1 ≤ Real.log (M₁ : ℝ) ∧
    blockLengthReal k * R.2 + sqrtBlock k * L.2 ≤ Real.log (M₂ : ℝ)

/-- Local second-order region in the source's form: closure of all pairs
achievable at the exact fixed tolerance for every sufficiently large blocklength. -/
def localRateRegion (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1) (R : ℝ × ℝ) : Set (ℝ × ℝ) :=
  closure {L | ∀ᶠ k in atTop, localCodeAt W ε R L k}

/-- A single code satisfies the two active inequalities (19),(20) with a common
little-o remainder. The closure in the local region may require varying the
approximating offset as blocklength tends to infinity. -/
theorem localRateRegion_active_bounds (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    {R L : ℝ × ℝ} (hL : L ∈ localRateRegion W ε R) :
    ∃ r : ℕ → ℝ, r =o[atTop] sqrtBlock ∧ ∀ᶠ k in atTop,
      ∃ (M₁ M₂ : ℕ) (c : Code X₁ X₂ Y (k+1) M₁ M₂), IsCode W ε.1 c ∧
        blockLengthReal k * R.1 + sqrtBlock k * L.1 + r k ≤ Real.log M₁ ∧
        blockLengthReal k * (R.1+R.2) + sqrtBlock k * (L.1+L.2) + r k ≤ Real.log (M₁*M₂ : ℝ) := by
  let P (δ : ℝ) (k : ℕ) := ∃ (M₁ M₂ : ℕ) (c : Code X₁ X₂ Y (k+1) M₁ M₂),
    IsCode W ε.1 c ∧ blockLengthReal k * R.1 + sqrtBlock k * (L.1-δ) ≤ Real.log M₁ ∧
    blockLengthReal k*(R.1+R.2) + sqrtBlock k*(L.1+L.2-δ) ≤ Real.log (M₁*M₂ : ℝ)
  have hnear (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k in atTop, P δ k := by
    let O : Set (ℝ × ℝ) := {l | L.1-δ < l.1 ∧ L.1+L.2-δ < l.1+l.2}
    have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd))
    obtain ⟨l, hl, hev⟩ := mem_closure_iff.1 hL O hO (show L ∈ O from ⟨by linarith, by linarith⟩)
    have hl' : L.1-δ < l.1 ∧ L.1+L.2-δ < l.1+l.2 := hl
    filter_upwards [hev] with k hcode
    obtain ⟨M₁, M₂, c, hc, hx, hy⟩ := hcode
    refine ⟨M₁, M₂, c, hc, ?_, ?_⟩
    · calc _ ≤ blockLengthReal k * R.1 + sqrtBlock k * l.1 :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hl'.1.le (sqrtBlock_pos k).le)
           _ ≤ _ := hx
    · rw [Real.log_mul (by exact_mod_cast hc.first_size_pos.ne') (by exact_mod_cast hc.second_size_pos.ne')]
      have hb := mul_le_mul_of_nonneg_left hl'.2.le (sqrtBlock_pos k).le
      linarith only [hx,hy,hb]
  obtain ⟨e, he, h⟩ := vanishing_slack P hnear
  refine ⟨fun k => -(sqrtBlock k * e k), slack_littleO he, ?_⟩
  filter_upwards [h] with k hk
  obtain ⟨M₁, M₂, c, hc, hx, hy⟩ := hk
  exact ⟨M₁,M₂,c,hc,by linarith only [hx], by linarith only [hy]⟩

/-- Convert arbitrarily close eventual lower bounds on a normalized coefficient
to the one-sided little-o statement. No maximizing threshold is required. -/
theorem lowerExpansion_of_eventually {a : ℕ → ℝ} {C B : ℝ}
    (h : ∀ t < B, ∀ᶠ k in atTop,
      blockLengthReal k * C + sqrtBlock k * t ≤ a k) :
    ∃ r : ℕ → ℝ, r =o[atTop] sqrtBlock ∧ ∀ᶠ k in atTop,
      blockLengthReal k * C + sqrtBlock k * B + r k ≤ a k := by
  obtain ⟨e, he, h⟩ := vanishing_slack
    (fun δ k => blockLengthReal k * C + sqrtBlock k * (B-δ) ≤ a k)
    (fun δ hδ => h _ (by linarith))
  refine ⟨fun k => -(sqrtBlock k * e k), slack_littleO he, ?_⟩
  filter_upwards [h] with k hk
  linarith only [hk]

end DMMAC
