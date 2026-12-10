import DMMACProof.SmoothedUniformRectangle
import DMMACProof.GoodCodebookPartitions

/-! Appendix A entropy accounting with the additional logarithmic loss. -/
namespace DMMAC
open InfoTheory Filter Topology
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section
universe u

theorem smoothed_partition_entropy_rates {c K K₀ : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) (hK₀ : 0 ≤ K₀) :
    ∃ KH KΦ : ℝ, 0 ≤ KH ∧ 0 ≤ KΦ ∧ ∀ᶠ n : ℕ in atTop, ∀ H Φ : ℝ,
      0 ≤ H → 0 ≤ Φ → Φ ≤ K*(smoothedRectScale n + H) →
      H ≤ K₀*Real.log n + (c/rectBeta n + 2*partitionLog n/partitionLevel n)*Φ +
          (partitionLog n/(partitionLevel n)^2)*(8*rectBeta n*n) →
      H ≤ (KH*Real.log n)*partitionEntropyScale n ∧ Φ ≤ (KΦ*Real.log n)*rectDelta n := by
  obtain ⟨KH,KΦ,hKH,hKΦ,h⟩ := partition_entropy_rates hc hK hK₀
  refine ⟨KH,KΦ,hKH,hKΦ,?_⟩
  filter_upwards [h,eventually_ge_atTop 3] with n hn hlarge
  intro H Φ hH hΦ henergy hcost
  let L := Real.log (n:ℝ)
  let A := c/rectBeta n + 2*partitionLog n/partitionLevel n
  let B := (partitionLog n/(partitionLevel n)^2)*(8*rectBeta n*n)
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hlarge
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_three.le.trans hn')
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hpart : 0 ≤ partitionLog n := by
    unfold partitionLog
    have hpow : 1 ≤ (n:ℝ)^(5/4:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    exact add_nonneg zero_le_one (Real.log_nonneg (by nlinarith))
  have hB : 0 ≤ B := by dsimp [B,rectBeta]; positivity
  have henergy' : Φ/L ≤ K*(rectDelta n+H/L) := by
    apply (div_le_iff₀ hL₀).2
    have he : K*(rectDelta n+H/L)*L = K*(smoothedRectScale n+H) := by
      unfold smoothedRectScale
      change K*(rectDelta n+H/L)*L = K*(rectDelta n*L+H)
      field_simp <;> ring
    rwa [he]
  have hcost' : H/L ≤ K₀*L+A*(Φ/L)+B := by
    calc
      _ ≤ (K₀*L+A*Φ+B)/L := div_le_div_of_nonneg_right hcost hL₀.le
      _ = K₀+A*(Φ/L)+B/L := by field_simp <;> ring
      _ ≤ _ := add_le_add (add_le_add (le_mul_of_one_le_right hK₀ hL) le_rfl) (div_le_self hB hL)
  obtain ⟨he,hp⟩ := hn (H/L) (Φ/L) (div_nonneg hH hL₀.le) (div_nonneg hΦ hL₀.le)
    henergy' hcost'
  exact ⟨((div_le_iff₀ hL₀).1 he).trans_eq (by ring),((div_le_iff₀ hL₀).1 hp).trans_eq (by ring)⟩

private theorem init_smoothed_log_bound (d : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      2*Real.log (2*((n*n*d:ℕ):ℝ)+1) ≤
        (2*(Real.log (2*(d:ℝ)+1)+2))*Real.log n := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually_ge_atTop 1] with n hn hl
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  change 1 ≤ Real.log (n:ℝ) at hl
  have harg : 2*((n*n*d:ℕ):ℝ)+1 ≤ (2*(d:ℝ)+1)*(n:ℝ)^2 := by
    push_cast
    nlinarith only [one_le_pow₀ hn' (n := 2)]
  have hlog := Real.log_le_log (by positivity) harg
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlog
  have hlog' : Real.log (2*((n*n*d:ℕ):ℝ)+1) ≤
      Real.log (2*(d:ℝ)+1)+2*Real.log n := by
    simpa only [Nat.cast_ofNat] using hlog
  have hconst : 0 ≤ Real.log (2*(d:ℝ)+1) :=
    Real.log_nonneg (by linarith [show 0 ≤ (d:ℝ) from Nat.cast_nonneg d])
  have hmul := le_mul_of_one_le_right hconst hl
  nlinarith only [hlog',hmul]

/-- Stable cells with the original unit-width score bins and the enlarged
entropy and conditional-mean budgets. -/
theorem good_codebook_partitions_smoothed (X : Type u) [Fintype X] [Nonempty X]
    (source : VershyninSubgaussian.{0}) {D K : ℝ} (_hD : 0 ≤ D) (hK : 0 ≤ K) :
    ∃ KH KΦ : ℝ, 0 ≤ KH ∧ 0 ≤ KΦ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (word : M → Fin n → X)
        (p : Fin n → X → ℝ) (S : M → Fin 2 → ℝ),
        (∀ t, IsPMF (p t)) → (∀ m i, |S m i| ≤ n*D*Real.log n) →
        (∀ P : Finpartition (univ : Finset M),
          partPhi P (centeredIndicatorStack word p) ≤ K*(smoothedRectScale n+partEntropy P)) →
        ∃ P : Finpartition (univ : Finset M),
          CodebookPartitionBounds n word p S (KH*Real.log n) (KΦ*Real.log n) P := by
  obtain ⟨c₇,hc₇,hsub⟩ := stable_cell_bounds.{0,u} source
  let d := ⌈D⌉₊
  let K₀ := 2*(Real.log (2*(d:ℝ)+1)+2)
  have hD' : D ≤ (d:ℝ) := Nat.le_ceil D
  have hK₀ : 0 ≤ K₀ := by
    have hlog := Real.log_nonneg (show 1 ≤ 2*(d:ℝ)+1 by
      linarith [show 0 ≤ (d:ℝ) from Nat.cast_nonneg d])
    dsimp [K₀]
    linarith
  obtain ⟨KH,KΦ,hKH,hKΦ,habs⟩ := smoothed_partition_entropy_rates hc₇.le hK hK₀
  refine ⟨KH,KΦ,hKH,hKΦ,?_⟩
  filter_upwards [eventually_ge_atTop 2,init_smoothed_log_bound d,habs] with n hn hinit hrates
  intro M _ _ _ word p S hp hS hmean
  let A := centeredIndicatorStack word p
  let P₀ := scorePartition S
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hβ : 0 < rectBeta n := by
    unfold rectBeta
    have hlog := Real.log_pos (show (1:ℝ)<n by exact_mod_cast (show 1<n by omega))
    positivity
  have hinit' : partEntropy P₀ ≤ K₀*Real.log n := by
    apply (initialBins_entropy S (N := n*n*d) ?_).trans hinit
    intro m i
    calc
      _ ≤ (n:ℝ)*D*Real.log n := hS m i
      _ ≤ (n:ℝ)*(d:ℝ)*(n:ℝ) := mul_le_mul (mul_le_mul_of_nonneg_left hD' hn₀.le)
        ((Real.log_le_sub_one_of_pos hn₀).trans (sub_le_self _ zero_le_one)) (Real.log_natCast_nonneg n)
        (mul_nonneg hn₀.le (Nat.cast_nonneg _))
      _ = _ := by push_cast; ring
  obtain ⟨P,hP,hstable,haccount⟩ := partition_concentration
    (univ_nonempty : (univ : Finset M).Nonempty) P₀ n (by omega) A (rectBeta n) c₇
    hβ hc₇ (codeVector_norm_sq_le word hp) (fun J hJ m _ => codeVector_residual_sq_le J hJ word p m)
    (fun J hJ htail => hsub M (Fin n × X) J hJ A _ hβ htail)
  have hH₀ : 0 ≤ partEntropy P := by
    rw [← partition_entropy_uniform]
    exact entropyRV_nonneg uniformPMF_isPMF _
  have hΦ₀ : 0 ≤ partPhi P A := partAvg_nonneg P (fun J _ => sq_nonneg _)
  have hbounds := hrates (partEntropy P) (partPhi P A) hH₀ hΦ₀ (hmean P)
    (haccount.trans (by linarith only [hinit']))
  refine ⟨P,⟨?_,?_,score_variation S hP,fun J hJ => (hstable J hJ).1,
    fun J hJ => (hstable J hJ).2.1,fun J hJ => (hstable J hJ).2.2⟩⟩
  · simpa only [partition_entropy_uniform] using hbounds.1
  · rw [expect_sq_conditionalCenteredStack uniformPMF_isPMF,← partition_phi_uniform]
    exact hbounds.2

end
end DMMAC

