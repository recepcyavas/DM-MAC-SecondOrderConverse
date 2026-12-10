import DMMACProof.PairedCodes
import DMMACProof.WeightedCapacity

/-! Operational scaling of the capacity region under grouping two uses. -/
namespace DMMAC
open InfoTheory Filter Topology Set
open scoped Pointwise
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

theorem IsAchievableMAC.pair_uses (W : Channel X₁ X₂ Y) {R₁ R₂ : ℝ}
    (h : IsAchievableMAC W.transition R₁ R₂) :
    IsAchievableMAC W.paired.transition (2*R₁) (2*R₂) := by
  obtain ⟨c,hc⟩ := h
  have ht : Tendsto (fun k : ℕ => 2*k) atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    omega
  refine isAchievableMAC_of_forall_ge W.paired.stochastic (hc.comp ht) 0 (fun k _ => ?_)
  have hsz (R : ℝ) :
      ⌈Real.exp (((2*k:ℕ):ℝ)*R)⌉₊ = ⌈Real.exp ((k:ℝ)*(2*R))⌉₊ := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    congr 2
    ring
  rw [← hsz R₁,← hsz R₂]
  exact ⟨Code.pair (c (2*k)),(Code.avgErrProb_pair W (c (2*k))).le⟩

private theorem exists_unpair_with_unused (W : Channel X₁ X₂ Y) {k n M₁ M₂ : ℕ}
    (c : Code (X₁ × X₁) (X₂ × X₂) (Y × Y) k M₁ M₂) (hlo : 2*k ≤ n) (hhi : n ≤ 2*k+1) :
    ∃ d : Code X₁ X₂ Y n M₁ M₂, d.avgErrProb W.transition = c.avgErrProb W.paired.transition := by
  by_cases he : n = 2*k
  · subst n
    exact ⟨c.unpair,Code.avgErrProb_unpair W c⟩
  · have hlen : n = 2*k+1 := by omega
    subst n
    let a : X₁ := Classical.choice inferInstance
    let b : X₂ := Classical.choice inferInstance
    exact ⟨c.unpair.appendUnused a b,
      (Code.avgErrProb_appendUnused W c.unpair a b).trans (Code.avgErrProb_unpair W c)⟩

private theorem unpaired_exponent_le {n k : ℕ} (hlo : 2*k ≤ n) (hhi : n ≤ 2*k+1)
    (R δ : ℝ) (hδ : |R|/2 ≤ (n:ℝ)*δ) :
    (n:ℝ)*(R/2-δ) ≤ (k:ℝ)*R := by
  have hlo' : (2:ℝ)*(k:ℝ) ≤ n := by exact_mod_cast hlo
  have hhi' : (n:ℝ) ≤ 2*(k:ℝ)+1 := by exact_mod_cast hhi
  have h : ((n:ℝ)-2*(k:ℝ))*R ≤ |R| :=
    (mul_le_mul_of_nonneg_left (le_abs_self R) (sub_nonneg.mpr hlo')).trans
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hhi']))
  nlinarith only [h,hδ]

/-- An achievable rate of the paired channel gives both half rates in the
original capacity region. An arbitrarily small per-letter slack covers the
unused use at odd lengths before taking the closure. -/
theorem mem_macCapacityRegion_half_of_paired (W : Channel X₁ X₂ Y) {R : ℝ × ℝ}
    (h : IsAchievableMAC W.paired.transition R.1 R.2) :
    (R.1/2,R.2/2) ∈ macCapacityRegion W.transition := by
  apply macSlackSet_subset_macCapacityRegion
  intro δ hδ
  obtain ⟨c,hc⟩ := h
  let p (n : ℕ) := (c (n/2)).avgErrProb W.paired.transition
  have ht : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [eventually_ge_atTop (2*j)] with n hn
    omega
  have hp : Tendsto p atTop (𝓝 0) := hc.comp ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (max ((|R.1|/2)/δ) ((|R.2|/2)/δ))))
  apply isAchievableMAC_of_forall_ge W.stochastic hp N
  intro n hn
  let k := n/2
  have hlo : 2*k ≤ n := by dsimp [k]; omega
  have hhi : n ≤ 2*k+1 := by dsimp [k]; omega
  obtain ⟨d,hd⟩ := exists_unpair_with_unused W (c k) hlo hhi
  have hlarge := hN n hn
  have hs₁ : |R.1|/2 ≤ (n:ℝ)*δ :=
    (div_le_iff₀ hδ).1 ((le_max_left _ _).trans hlarge)
  have hs₂ : |R.2|/2 ≤ (n:ℝ)*δ :=
    (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hlarge)
  have hsz (b : ℝ) (hb : |b|/2 ≤ (n:ℝ)*δ) :
      ⌈Real.exp ((n:ℝ)*(b/2-δ))⌉₊ ≤ ⌈Real.exp ((k:ℝ)*b)⌉₊ :=
    Nat.ceil_mono (Real.exp_le_exp.2 (unpaired_exponent_le hlo hhi b δ hb))
  obtain ⟨d',hd'⟩ := d.exists_avgErrProb_le_of_le W.stochastic
    (one_le_ceil_exp _) (one_le_ceil_exp _) (hsz R.1 hs₁) (hsz R.2 hs₂)
  exact ⟨d',hd'.trans_eq hd⟩

theorem mem_macCapacityRegion_paired_twice (W : Channel X₁ X₂ Y) {R : ℝ × ℝ}
    (h : R ∈ macCapacityRegion W.transition) :
    (2:ℝ) • R ∈ macCapacityRegion W.paired.transition := by
  let f (r : ℝ × ℝ) := (2:ℝ) • r
  have hf : Continuous f := continuous_id.const_smul (2:ℝ)
  have hclosed : IsClosed (f ⁻¹' macCapacityRegion W.paired.transition) :=
    isClosed_closure.preimage hf
  have hsub : {r : ℝ × ℝ | IsAchievableMAC W.transition r.1 r.2} ⊆
      f ⁻¹' macCapacityRegion W.paired.transition := by
    intro r hr
    apply subset_closure
    exact IsAchievableMAC.pair_uses W hr
  exact closure_minimal hsub hclosed h

theorem mem_macCapacityRegion_half (W : Channel X₁ X₂ Y) {R : ℝ × ℝ}
    (h : R ∈ macCapacityRegion W.paired.transition) :
    (1/2:ℝ) • R ∈ macCapacityRegion W.transition := by
  let f (r : ℝ × ℝ) := (1/2:ℝ) • r
  have hf : Continuous f := continuous_id.const_smul (1/2:ℝ)
  have hclosed : IsClosed (f ⁻¹' macCapacityRegion W.transition) :=
    isClosed_closure.preimage hf
  have hsub : {r : ℝ × ℝ | IsAchievableMAC W.paired.transition r.1 r.2} ⊆
      f ⁻¹' macCapacityRegion W.transition := by
    intro r hr
    have he : f r = (r.1/2,r.2/2) := by ext <;> dsimp [f,smul_eq_mul] <;> ring
    change f r ∈ macCapacityRegion W.transition
    rw [he]
    exact mem_macCapacityRegion_half_of_paired W hr
  exact closure_minimal hsub hclosed h

/-- The paired channel's capacity region in the paper's nonnegative quadrant
is exactly twice the original operational region. -/
theorem paired_capacityRegion (W : Channel X₁ X₂ Y) :
    capacityRegion W.paired = (2:ℝ) • capacityRegion W := by
  ext R
  constructor
  · intro hR
    refine Set.mem_smul_set.2 ⟨(1/2:ℝ) • R,⟨⟨?_,?_⟩,mem_macCapacityRegion_half W hR.2⟩,?_⟩
    · exact mul_nonneg (by norm_num) hR.1.1
    · exact mul_nonneg (by norm_num) hR.1.2
    · rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
  · rintro ⟨R',hR',rfl⟩
    exact ⟨⟨mul_nonneg (by norm_num) hR'.1.1,mul_nonneg (by norm_num) hR'.1.2⟩,
      mem_macCapacityRegion_paired_twice W hR'.2⟩

theorem paired_weightedCapacity (W : Channel X₁ X₂ Y) (α : Set.Ioc (0:ℝ) 1) :
    weightedCapacity W.paired α = 2*weightedCapacity W α := by
  have hW := weightedCapacity_isGreatest W α
  have hPair := weightedCapacity_isGreatest W.paired α
  have hval (R : ℝ × ℝ) : weightedRate α.1 ((2:ℝ) • R) = 2*weightedRate α.1 R := by
    unfold weightedRate
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  apply le_antisymm
  · obtain ⟨R,hR,hr⟩ := hPair.1
    rw [paired_capacityRegion] at hR
    obtain ⟨r,hr',rfl⟩ := Set.mem_smul_set.1 hR
    rw [← hr,hval]
    exact mul_le_mul_of_nonneg_left (hW.2 ⟨r,hr',rfl⟩) (by norm_num)
  · obtain ⟨r,hr,hr'⟩ := hW.1
    have hR : (2:ℝ) • r ∈ capacityRegion W.paired := by
      rw [paired_capacityRegion]
      exact Set.mem_smul_set.2 ⟨r,hr,rfl⟩
    rw [← hr',← hval]
    exact hPair.2 ⟨(2:ℝ) • r,hR,rfl⟩

end
end DMMAC
