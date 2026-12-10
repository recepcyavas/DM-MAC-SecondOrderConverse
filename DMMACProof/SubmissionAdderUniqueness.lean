import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic

/-! A concave analytic function whose maximizers are interior has a unique
maximum on a compact convex set. This is the chord argument of Section V. -/
namespace DMMAC
open Filter Topology Set
noncomputable section

theorem unique_max_of_analytic_chords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {F : E → ℝ} (hK : IsCompact K) (hconc : ConcaveOn ℝ K F)
    (hcont : Continuous F) (hInt : ∀ x ∈ K, IsMaxOn F K x → x ∈ interior K)
    (hAnalytic : ∀ x ∈ K, ∀ y ∈ interior K,
      AnalyticAt ℝ (fun t : ℝ => F ((1-t) • x + t • y)) 1)
    {x z : E} (hx : x ∈ K) (hz : z ∈ K) (hmax : IsMaxOn F K x) (hzmax : F z = F x) :
    z = x := by
  let S := K ∩ {v | F v = F x}
  have hS : IsCompact S := hK.inter_right (isClosed_eq hcont continuous_const)
  have hxs : x ∈ S := ⟨hx,rfl⟩
  have hzs : z ∈ S := ⟨hz,hzmax⟩
  obtain ⟨y, hy, hfar⟩ := hS.exists_isMaxOn ⟨x,hxs⟩
    (show ContinuousOn (fun v => dist v x) S from (continuous_id.dist continuous_const).continuousOn)
  by_contra hzx
  have hypos : 0 < dist y x := (dist_pos.mpr hzx).trans_le (isMaxOn_iff.mp hfar z hzs)
  have hyI := hInt y hy.1 (isMaxOn_iff.mpr (fun v hv => hy.2.symm ▸ isMaxOn_iff.mp hmax v hv))
  let line (t : ℝ) := (1-t) • x + t • y
  have hl1 : line 1 = y := by simp [line]
  have hlcont : Continuous line := by dsimp [line]; fun_prop
  have hKloc : ∀ᶠ t in 𝓝 (1:ℝ), line t ∈ K :=
    hlcont.continuousAt.preimage_mem_nhds (hl1 ▸ mem_interior_iff_mem_nhds.mp hyI)
  have heql : ∀ᶠ t in 𝓝[<] (1:ℝ), F (line t) = F x := by
    have he : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [eventually_mem_nhdsWithin,he] with t ht ht0
    have ht1 : 0 ≤ 1-t := sub_nonneg.mpr (le_of_lt ht)
    have ht2 : 1-t+t = 1 := by ring
    apply le_antisymm (isMaxOn_iff.mp hmax _ (hconc.1 hx hy.1 ht1 ht0.le ht2))
    have h := hconc.2 hx hy.1 ht1 ht0.le ht2
    have hxy : F y = F x := hy.2
    rw [smul_eq_mul,smul_eq_mul,hxy] at h
    linear_combination h
  have heq : ∀ᶠ t in 𝓝 (1:ℝ), F (line t) = F x :=
    ((hAnalytic x hx y hyI).frequently_eq_iff_eventually_eq
      (g := fun _ => F x) analyticAt_const).mp
        (heql.frequently.filter_mono (nhdsLT_le_nhdsNE 1))
  have heqr := (heq.and hKloc).filter_mono (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
  obtain ⟨t,ht,he,htK⟩ := (eventually_mem_nhdsWithin.and heqr).exists
  have hfar' := isMaxOn_iff.mp hfar (line t) ⟨htK,he⟩
  have ht' : 1 < t := ht
  have hdist : dist (line t) x = t * dist y x := by
    rw [dist_eq_norm,dist_eq_norm]
    have hl : line t - x = t • (y-x) := by
      dsimp [line]
      rw [sub_smul,one_smul,smul_sub]
      abel
    rw [hl,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith)]
  rw [hdist] at hfar'
  nlinarith

end
end DMMAC

