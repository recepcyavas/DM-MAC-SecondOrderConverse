import DMMACProof.PairedCodes
import DMMACProof.LocalRates

/-! Transfer a lower expansion from pairs to all original blocklengths. -/
namespace DMMAC
open Filter Topology Asymptotics
noncomputable section

private theorem lower_after_one_unused {m n : ℕ} (hlo : 2*m ≤ n) (hhi : n ≤ 2*m+1)
    (C s t : ℝ)
    (hslack : |C|+|s/Real.sqrt 2| ≤ Real.sqrt (n:ℝ)*(s/Real.sqrt 2-t)) :
    (n:ℝ)*C + Real.sqrt (n:ℝ)*t ≤ (m:ℝ)*(2*C)+Real.sqrt (m:ℝ)*s := by
  have hlo' : (2:ℝ)*(m:ℝ) ≤ n := by exact_mod_cast hlo
  have hhi' : (n:ℝ) ≤ 2*(m:ℝ)+1 := by exact_mod_cast hhi
  let E : ℝ := 2*(m:ℝ)
  let R : ℝ := Real.sqrt E
  let N : ℝ := Real.sqrt (n:ℝ)
  let b : ℝ := s/Real.sqrt 2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = E := Real.sq_sqrt hE
  have hRN : R ≤ N := Real.sqrt_le_sqrt hlo'
  have hNR : N ≤ R+1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith only [hR]
    · nlinarith only [hR,hR2,hhi']
  have h₁ : ((n:ℝ)-E)*C ≤ |C| :=
    (mul_le_mul_of_nonneg_left (le_abs_self C) (sub_nonneg.mpr hlo')).trans
      (mul_le_of_le_one_left (abs_nonneg C) (by linarith only [hhi']))
  have h₂ : (N-R)*b ≤ |b| :=
    (mul_le_mul_of_nonneg_left (le_abs_self b) (sub_nonneg.mpr hRN)).trans
      (mul_le_of_le_one_left (abs_nonneg b) (by linarith only [hNR]))
  have hb : R*b = Real.sqrt (m:ℝ)*s := by
    dsimp [R,E,b]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have h := (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne'
    field_simp
  change (n:ℝ)*C+N*t ≤ (m:ℝ)*(2*C)+Real.sqrt (m:ℝ)*s
  change |C|+|b| ≤ N*(b-t) at hslack
  change ((n:ℝ)-2*(m:ℝ))*C ≤ |C| at h₁
  nlinarith only [h₁,h₂,hb,hslack]

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- Transfer arbitrarily close eventual paired lower bounds, using the last
channel use only for padding at odd lengths. -/
theorem paired_eventually_lower (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    (α : Set.Ioc (0:ℝ) 1) (C B : ℝ)
    (h : ∀ s < B, ∀ᶠ k : ℕ in atTop,
      blockLengthReal k*(2*C)+sqrtBlock k*s ≤ cStar W.paired ⟨k+1,Nat.succ_pos k⟩ ε α) :
    ∀ t < B/Real.sqrt 2, ∀ᶠ k : ℕ in atTop,
      blockLengthReal k*C+sqrtBlock k*t ≤ cStar W ⟨k+1,Nat.succ_pos k⟩ ε α := by
  intro t ht
  have hroot : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨s,hts,hsB⟩ := exists_between ((lt_div_iff₀ hroot).1 ht)
  let δ := s/Real.sqrt 2-t
  have hδ : 0 < δ := sub_pos.mpr ((lt_div_iff₀ hroot).2 hts)
  let p (k : ℕ) := (k+1)/2-1
  have hp : Tendsto p atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop (2*(j+1))] with k hk
    dsimp [p]
    omega
  have hlen : Tendsto blockLengthReal atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hSqrt : Tendsto sqrtBlock atTop atTop := Real.tendsto_sqrt_atTop.comp hlen
  filter_upwards [hp.eventually (h s hsB), eventually_ge_atTop (1:ℕ),
    hSqrt.eventually (eventually_ge_atTop ((|C|+|s/Real.sqrt 2|)/δ))] with k hk hk₀ hlarge
  let m := p k+1
  have hm : m = (k+1)/2 := by dsimp [m,p]; omega
  have hlo : 2*m ≤ k+1 := by omega
  have hhi : k+1 ≤ 2*m+1 := by omega
  have hslack : |C|+|s/Real.sqrt 2| ≤ Real.sqrt (((k+1:ℕ):ℝ))*(s/Real.sqrt 2-t) :=
    (div_le_iff₀ hδ).1 hlarge
  have hscalar := lower_after_one_unused hlo hhi C s t hslack
  have hCStar : cStar W.paired ⟨m, Nat.succ_pos (p k)⟩ ε α ≤
      cStar W ⟨k+1,Nat.succ_pos k⟩ ε α := by
    by_cases he : 2*m = k+1
    · have hlenEq : (⟨k+1,Nat.succ_pos k⟩ : {n : ℕ // 0 < n}) =
          ⟨2*m,Nat.mul_pos (by decide) (Nat.succ_pos (p k))⟩ := Subtype.ext he.symm
      rw [hlenEq]
      exact (paired_cStar_even W ⟨m,Nat.succ_pos (p k)⟩ ε α).ge
    · have he' : k+1 = 2*m+1 := by omega
      have hlenEq : (⟨k+1,Nat.succ_pos k⟩ : {n : ℕ // 0 < n}) =
          ⟨2*m+1,Nat.succ_pos _⟩ := Subtype.ext he'
      rw [hlenEq]
      exact paired_cStar_le_odd W ⟨m,Nat.succ_pos (p k)⟩ ε α
  exact hscalar.trans (hk.trans hCStar)

/-- The coefficient per paired use is divided by the square root of two
when expressed per original channel use. -/
theorem lowerExpansion_of_paired_eventually (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    (α : Set.Ioc (0:ℝ) 1) (C B : ℝ)
    (h : ∀ s < B, ∀ᶠ k : ℕ in atTop,
      blockLengthReal k*(2*C)+sqrtBlock k*s ≤ cStar W.paired ⟨k+1,Nat.succ_pos k⟩ ε α) :
    ∃ r : ℕ → ℝ, r =o[atTop] sqrtBlock ∧ ∀ᶠ k : ℕ in atTop,
      blockLengthReal k*C+sqrtBlock k*(B/Real.sqrt 2)+r k ≤
        cStar W ⟨k+1,Nat.succ_pos k⟩ ε α :=
  lowerExpansion_of_eventually (paired_eventually_lower W ε α C B h)

theorem lowerExpansion_of_paired (W : Channel X₁ X₂ Y) (ε : Set.Ioo (0:ℝ) 1)
    (α : Set.Ioc (0:ℝ) 1) (C B : ℝ) (e : ℕ → ℝ) (he : e =o[atTop] sqrtBlock)
    (h : ∀ᶠ k : ℕ in atTop,
      blockLengthReal k*(2*C)+sqrtBlock k*B+e k ≤ cStar W.paired ⟨k+1,Nat.succ_pos k⟩ ε α) :
    ∃ r : ℕ → ℝ, r =o[atTop] sqrtBlock ∧ ∀ᶠ k : ℕ in atTop,
      blockLengthReal k*C+sqrtBlock k*(B/Real.sqrt 2)+r k ≤
        cStar W ⟨k+1,Nat.succ_pos k⟩ ε α := by
  apply lowerExpansion_of_paired_eventually W ε α C B
  intro s hs
  filter_upwards [h, he.bound (sub_pos.mpr hs)] with k hk hbound
  simp only [Real.norm_eq_abs, abs_of_nonneg (sqrtBlock_pos k).le] at hbound
  have hb := (abs_le.mp hbound).1
  nlinarith only [hb,hk]

end
end DMMAC
