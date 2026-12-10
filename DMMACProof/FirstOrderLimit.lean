import DMMACProof.Maximum

/-! The fixed-error limit for the nonasymptotic weighted objective. -/

namespace DMMAC

open Filter Set Topology
open InfoTheory

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- The pair of rates of a code, in nats per use. -/
noncomputable def codeRates (n M₁ M₂ : ℕ) : ℝ × ℝ :=
  (Real.log (M₁ : ℝ) / n, Real.log (M₂ : ℝ) / n)

/-- Qualitative regional strong converse at a fixed average error. Every convergent
sequence of code rate pairs along growing blocklengths has its limit in the
operational capacity region. This is the external input from the MAC strong
converse (Ahlswede, 1982, Section 5). It involves neither a weight nor a support value. -/
def FixedErrorStrongConverse (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0 : ℝ) 1) : Prop :=
  ∀ (n M₁ M₂ : ℕ → ℕ), StrictMono n →
    ∀ c : (k : ℕ) → Code X₁ X₂ Y (n k) (M₁ k) (M₂ k),
      (∀ k, IsCode W ε.1 (c k)) →
      ∀ R, Tendsto (fun k => codeRates (n k) (M₁ k) (M₂ k)) atTop (𝓝 R) →
        R ∈ macCapacityRegion W.transition

private theorem codeRates_sum (n M₁ M₂ : ℕ) (α : ℝ) :
    (codeRates n M₁ M₂).1 + α * (codeRates n M₁ M₂).2 = weightedLogSize α M₁ M₂ / n := by
  unfold codeRates weightedLogSize
  dsimp
  ring

/-- An elementary boundedness argument, independent of the strong converse. -/
private theorem codeRates_mem_box (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0 : ℝ) 1)
    {n M₁ M₂ : ℕ} {c : Code X₁ X₂ Y n M₁ M₂} (hc : IsCode W ε.1 c) :
    let B := Real.log (Fintype.card Y) + |Real.log (1 - ε.1)|
    codeRates n M₁ M₂ ∈ Icc (0,0) (B,B) := by
  dsimp [codeRates, Set.mem_Icc]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hc.blocklength_pos
  have h₁ : (1 : ℝ) ≤ M₁ := by exact_mod_cast hc.first_size_pos
  have h₂ : (1 : ℝ) ≤ M₂ := by exact_mod_cast hc.second_size_pos
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hE : 0 < 1 - ε.1 := sub_pos.mpr ε.2.2
  have hp := card_mul_one_sub_le W.stochastic c hc.first_size_pos hc.second_size_pos hc.error_le
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hp
  have hprod : (M₁ : ℝ) * M₂ ≤ (Fintype.card Y : ℝ)^n / (1-ε.1) :=
    (le_div_iff₀ hE).2 (by rwa [mul_comm ((M₁ : ℝ) * M₂) (1-ε.1)])
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < M₁ * (M₂ : ℝ)) hprod
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) hE.ne', Real.log_pow] at hlog
  have ha := Real.log_nonneg h₁
  have hb := Real.log_nonneg h₂
  have hh : -Real.log (1 - ε.1) ≤ (n : ℝ) * |Real.log (1 - ε.1)| := by
    calc
      _ ≤ |Real.log (1-ε.1)| := neg_le_abs _
      _ ≤ (n : ℝ) * |Real.log (1-ε.1)| := by
        simpa using mul_le_mul_of_nonneg_right hn (abs_nonneg (Real.log (1-ε.1)))
  refine ⟨⟨div_nonneg ha (by positivity), div_nonneg hb (by positivity)⟩, ?_, ?_⟩
  · apply (div_le_iff₀ (by linarith : 0 < (n : ℝ))).2
    nlinarith
  · apply (div_le_iff₀ (by linarith : 0 < (n : ℝ))).2
    nlinarith

private theorem eventually_le_normalizedCStar (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0 : ℝ) 1)
    (α : Set.Ioc (0 : ℝ) 1) {R : ℝ × ℝ}
    (hR : IsAchievableMAC W.transition R.1 R.2) :
    ∀ᶠ k : ℕ in atTop, R.1 + α.1 * R.2 ≤
      cStar W ⟨k+1, Nat.succ_pos k⟩ ε α / ((k+1 : ℕ) : ℝ) := by
  obtain ⟨c, hc⟩ := hR
  have hshift : Tendsto (fun k : ℕ => k+1) atTop atTop := tendsto_add_atTop_nat 1
  have hsmall := ((hc.comp hshift).eventually (gt_mem_nhds ε.2.1))
  filter_upwards [hsmall] with k hk
  let n := k+1
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.succ_pos k
  let m (r : ℝ) := ⌈Real.exp ((n : ℝ)*r)⌉₊
  have hlog (r : ℝ) : (n : ℝ)*r ≤ Real.log (m r) := by
    simpa [m] using Real.log_le_log (Real.exp_pos ((n:ℝ)*r)) (Nat.le_ceil (Real.exp ((n:ℝ)*r)))
  have hadm : IsCode W ε.1 (c n) :=
    ⟨Nat.succ_pos k, one_le_ceil_exp _, one_le_ceil_exp _, ε.2.1, ε.2.2, le_of_lt hk⟩
  have hobj : weightedLogSize α.1 (m R.1) (m R.2) ≤ cStar W ⟨n,Nat.succ_pos k⟩ ε α :=
    (cStar_isGreatest W ⟨n,Nat.succ_pos k⟩ ε α).2 ⟨_,_,c n,hadm,rfl⟩
  apply (le_div_iff₀ hn).2
  unfold weightedLogSize at hobj
  have hlog₂ := mul_le_mul_of_nonneg_left (hlog R.2) α.2.1.le
  nlinarith [hlog R.1]

/-- A regional capacity maximum converts the qualitative strong converse into the
first-order limit. The lower bound follows from vanishing-error codes and closure. -/
theorem tendsto_normalizedCStar_of_strongConverse (W : Channel X₁ X₂ Y)
    (ε : Set.Ioo (0 : ℝ) 1) (α : Set.Ioc (0 : ℝ) 1) {C : ℝ}
    (hmax : IsGreatest ((fun r : ℝ × ℝ => r.1 + α.1 * r.2) ''
      {r | (0 ≤ r.1 ∧ 0 ≤ r.2) ∧ r ∈ macCapacityRegion W.transition}) C)
    (hstrong : FixedErrorStrongConverse W ε) :
    Tendsto (fun k : ℕ => cStar W ⟨k+1, Nat.succ_pos k⟩ ε α / ((k+1 : ℕ) : ℝ)) atTop (𝓝 C) := by
  let score (r : ℝ × ℝ) := r.1 + α.1*r.2
  have hcontinuous : Continuous score := continuous_fst.add (continuous_const.mul continuous_snd)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨R, ⟨_,hR⟩, heq⟩ := hmax.1
    have hOpen : IsOpen {r | a < score r} := isOpen_lt continuous_const hcontinuous
    have hmem : R ∈ {r | a < score r} := lt_of_lt_of_eq ha heq.symm
    obtain ⟨r, hr, hrAch⟩ := mem_closure_iff.1 hR _ hOpen hmem
    exact (eventually_le_normalizedCStar W ε α (R := r) hrAch).mono (fun _ h => lt_of_lt_of_le hr h)
  · intro b hb
    by_contra h
    have hf := not_eventually.1 h
    obtain ⟨j, hj, hjbad⟩ := extraction_of_frequently_atTop hf
    let n (k : ℕ) := j k + 1
    have hn (k : ℕ) : 0 < n k := Nat.succ_pos _
    have hopt (k : ℕ) := (cStar_isGreatest W ⟨n k,hn k⟩ ε α).1
    choose m₁ m₂ c hcode hvalue using hopt
    let rates (k : ℕ) := codeRates (n k) (m₁ k) (m₂ k)
    let B := Real.log (Fintype.card Y) + |Real.log (1-ε.1)|
    have hbox (k : ℕ) : rates k ∈ Icc (0,0) (B,B) := codeRates_mem_box W ε (hcode k)
    obtain ⟨r, hrbox, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hbox
    have hnmono : StrictMono (n ∘ φ) := (hj.add_const 1).comp hφ
    have hreg := hstrong (n ∘ φ) (m₁ ∘ φ) (m₂ ∘ φ) hnmono (fun k => c (φ k))
      (fun k => hcode (φ k)) r hlim
    have hub : score r ≤ C := hmax.2 ⟨r, ⟨hrbox.1,hreg⟩,rfl⟩
    have hlb : b ≤ score r := by
      apply le_of_tendsto_of_tendsto' tendsto_const_nhds (hcontinuous.continuousAt.tendsto.comp hlim)
      intro k
      convert le_of_not_gt (hjbad (φ k)) using 1
      change (codeRates _ _ _).1 + _ * (codeRates _ _ _).2 = _
      rw [codeRates_sum, hvalue]
    linarith

end DMMAC
