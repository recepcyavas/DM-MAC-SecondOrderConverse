import DMMACProof.PartitionConcentration
import DMMACProof.CodebookPartitionBounds
import DMMACProof.PartitionCodeword
import DMMACProof.ScoreBinning

/-! From the terminating finite refinement to the five simultaneous bounds
for one codebook. The constants are chosen before the blocklength and the codebook. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Filter Topology
open Classical
noncomputable section
universe u

private theorem init_log_bound (D : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      2*Real.log (2*((n*D:ℕ):ℝ)+1) ≤
        (2*(Real.log (2*(D:ℝ)+1)+1))*Real.log n := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.eventually_ge_atTop 1] with n hn hl
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  change 1 ≤ Real.log (n:ℝ) at hl
  have harg : 2*((n*D:ℕ):ℝ)+1 ≤ (2*(D:ℝ)+1)*n := by push_cast; linarith
  have hlog := Real.log_le_log (by positivity) harg
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  have hs := le_mul_of_one_le_right (Real.log_nonneg (show 1 ≤ 2*(D:ℝ)+1 by linarith [show (0:ℝ) ≤ D by positivity])) hl
  linarith only [hlog,hs]

theorem good_codebook_partitions (X : Type u) [Fintype X] [Nonempty X]
    (source : VershyninSubgaussian.{0}) {D K : ℝ} (_hD : 0 ≤ D) (hK : 0 ≤ K) :
    ∃ KH KΦ : ℝ, 0 ≤ KH ∧ 0 ≤ KΦ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (word : M → Fin n → X)
        (p : Fin n → X → ℝ) (L : M → Fin 2 → ℝ),
        (∀ t, IsPMF (p t)) → (∀ m i, |L m i| ≤ n*D) →
        (∀ P : Finpartition (univ : Finset M),
          partPhi P (centeredIndicatorStack word p) ≤ K*(rectDelta n+partEntropy P)) →
        ∃ P : Finpartition (univ : Finset M), CodebookPartitionBounds n word p L KH KΦ P := by
  obtain ⟨c₇,hc₇,hsub⟩ := stable_cell_bounds.{0,u} source
  let d := ⌈D⌉₊
  let K₀ := 2*(Real.log (2*(d:ℝ)+1)+1)
  have hD' : D ≤ (d:ℝ) := Nat.le_ceil D
  have hK₀ : 0 ≤ K₀ := by
    have hlog := Real.log_nonneg (show 1 ≤ 2*(d:ℝ)+1 by linarith [show (0:ℝ) ≤ d by positivity])
    dsimp [K₀]; linarith
  obtain ⟨KH,KΦ,hKH,hKΦ,habs⟩ := partition_entropy_rates hc₇.le hK hK₀
  refine ⟨KH,KΦ,hKH,hKΦ,?_⟩
  filter_upwards [eventually_ge_atTop 2,init_log_bound d,habs] with n hn hinit hrates
  intro M _ _ _ word p L hp hL hmean
  let A := centeredIndicatorStack word p
  let P₀ := scorePartition L
  have hβ : 0 < rectBeta n := by
    unfold rectBeta
    have hlog := Real.log_pos (show (1:ℝ)<n by exact_mod_cast (show 1<n by omega))
    positivity
  have hinit' : partEntropy P₀ ≤ K₀ * Real.log n := by
    apply (initialBins_entropy L (N := n*d) ?_).trans hinit
    intro m i
    exact (hL m i).trans (by exact_mod_cast mul_le_mul_of_nonneg_left hD' (Nat.cast_nonneg n))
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
  refine ⟨P,⟨?_,?_,score_variation L hP,fun J hJ => (hstable J hJ).1,
    fun J hJ => (hstable J hJ).2.1,fun J hJ => (hstable J hJ).2.2⟩⟩
  · simpa only [partition_entropy_uniform] using hbounds.1
  · rw [expect_sq_conditionalCenteredStack uniformPMF_isPMF,← partition_phi_uniform]
    exact hbounds.2

end
end DMMAC
