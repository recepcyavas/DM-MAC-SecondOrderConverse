import DMMACProof.SubmissionGenericity
import DMMACProof.WeightedCapacity
import InfoTheoryLib.Network.MACBounds
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.Rademacher

/-! # The weighted capacity as a function of the channel

Convexity gives local Lipschitz continuity on the interior of the channel
domain, uniformly over the optimizing inputs. Rademacher's theorem then
permits the comparison of channel derivatives at tied maximizers.
-/
namespace DMMAC.Genericity
open Finset hiding expect
open InfoTheory MeasureTheory Set Filter Topology TopologicalSpace
open scoped BigOperators
open Classical
noncomputable section

variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O] [Nonempty A] [Nonempty B]

/-- A total representative of the capacity on its domain of channel coordinates. -/
def capacityAt (α : Set.Ioc (0:ℝ) 1) (x : Coordinates A B O) : ℝ :=
  if h : valid x then weightedCapacity (channel x h) α else 0

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
private theorem entry_mix {x x' : Coordinates A B O} {s t : ℝ} (hs : s+t=1) :
    entry (s • x + t • x') = s • entry x + t • entry x' := by
  funext i y
  cases y with
  | some o => rfl
  | none =>
    simp only [entry, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    linear_combination -hs

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
private theorem valid_convex : Convex ℝ {x : Coordinates A B O | valid x} := by
  intro x hx x' hx' s t hs ht hst i y
  rw [entry_mix hst]
  exact add_nonneg (mul_nonneg hs (hx i y)) (mul_nonneg ht (hx' i y))

private theorem objective_channel_mix {x x' : Coordinates A B O} (hx : valid x) (hx' : valid x')
    (α : Set.Ioc (0:ℝ) 1) {p : A → ℝ} {q : B → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) (hm : valid (s • x+t • x')) :
    productObjective (channel (s • x+t • x') hm) α p q ≤
      s * productObjective (channel x hx) α p q + t * productObjective (channel x' hx') α p q := by
  let W := channel x hx
  let W' := channel x' hx'
  let M := channel (s • x+t • x') hm
  have he : M.transition = s • W.transition + t • W'.transition := entry_mix hst
  have hsum := (mutualInfoOf_convex_channel (hp.prodDist hq)).2 W.stochastic W'.stochastic hs ht hst
  change mutualInfoOf _ _ ≤ s*mutualInfoOf _ _+t*mutualInfoOf _ _ at hsum
  rw [← he] at hsum
  have hev (b : B) : (fun a => M.transition (a,b)) =
      s • (fun a => W.transition (a,b)) + t • (fun a => W'.transition (a,b)) := by rw [he]; rfl
  have hind : macInfo₁ p q M.transition ≤
      s * macInfo₁ p q W.transition + t * macInfo₁ p q W'.transition := by
    rw [macInfo₁_eq_sum hp hq M.stochastic, macInfo₁_eq_sum hp hq W.stochastic,
      macInfo₁_eq_sum hp hq W'.stochastic, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro b _
    have h := (mutualInfoOf_convex_channel hp).2
      (show IsChannel (fun a => W.transition (a,b)) from fun a => W.stochastic _)
      (show IsChannel (fun a => W'.transition (a,b)) from fun a => W'.stochastic _) hs ht hst
    rw [← hev b] at h
    change mutualInfoOf p _ ≤ s*mutualInfoOf p _+t*mutualInfoOf p _ at h
    calc
      _ ≤ q b * (s*mutualInfoOf p (fun a => W.transition (a,b)) +
        t*mutualInfoOf p (fun a => W'.transition (a,b))) := mul_le_mul_of_nonneg_left h (hq.nonneg b)
      _ = _ := by ring
  change (1-α.val) * macInfo₁ p q M.transition + α.val * mutualInfoOf (prodDist p q) M.transition ≤
    s*((1-α.val)*macInfo₁ p q W.transition+α.val*mutualInfoOf _ W.transition) +
    t*((1-α.val)*macInfo₁ p q W'.transition+α.val*mutualInfoOf _ W'.transition)
  nlinarith only [mul_le_mul_of_nonneg_left hind (sub_nonneg.mpr α.property.2),
    mul_le_mul_of_nonneg_left hsum α.property.1.le]

theorem capacityAt_convexOn (α : Set.Ioc (0:ℝ) 1) :
    ConvexOn ℝ {x : Coordinates A B O | valid x} (capacityAt α) := by
  refine ⟨valid_convex, ?_⟩
  intro x hx x' hx' s t hs ht hst
  change valid x at hx
  change valid x' at hx'
  have hm : valid (s • x+t • x') := valid_convex hx hx' hs ht hst
  obtain ⟨p,q,hp,hq,he⟩ := (weightedCapacity_isGreatest_product (channel _ hm) α).1
  change capacityAt α _ ≤ s*capacityAt α _+t*capacityAt α _
  simp only [capacityAt, dite_eq_left hx, dite_eq_left hx', dite_eq_left hm]
  rw [← he]
  exact (objective_channel_mix hx hx' α hp hq hs ht hst hm).trans (add_le_add
    (mul_le_mul_of_nonneg_left (productObjective_le_weightedCapacity (channel x hx) α hp hq) hs)
    (mul_le_mul_of_nonneg_left (productObjective_le_weightedCapacity (channel x' hx') α hp hq) ht))

/-- Rademacher's theorem on the open interior of the channel chart. -/
theorem capacityAt_ae_differentiable (α : Set.Ioc (0:ℝ) 1) :
    ∀ᵐ x : Coordinates A B O ∂volume, x ∈ interior {w | valid w} →
      DifferentiableAt ℝ (capacityAt α) x := by
  let U := interior {w : Coordinates A B O | valid w}
  have hlocal := (capacityAt_convexOn (A := A) (B := B) (O := O) α).locallyLipschitzOn_interior
  have hloc (x : Coordinates A B O) (hx : x ∈ U) :
      ∃ K, ∃ V ∈ 𝓝[U] x, IsOpen V ∧ LipschitzOnWith K (capacityAt α) V := by
    obtain ⟨K,V,hV,hK⟩ := hlocal hx
    rw [nhdsWithin_eq_nhds.mpr (isOpen_interior.mem_nhds hx)] at hV
    obtain ⟨Z,hZ,hopen,hxZ⟩ := mem_nhds_iff.mp hV
    exact ⟨K,Z,mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hxZ),hopen,hK.mono hZ⟩
  choose! K V hV hopen hK using hloc
  obtain ⟨J,hJU,hc,hcov⟩ := countable_cover_nhdsWithin hV
  have hs : ∀ j ∈ J, ∀ᵐ x ∂volume, x ∈ V j → DifferentiableWithinAt ℝ (capacityAt α) (V j) x :=
    fun j hj => (hK j (hJU hj)).ae_differentiableWithinAt_of_mem
  filter_upwards [(ae_ball_iff hc).mpr hs] with x hx
  intro hxU
  obtain ⟨j,hj,hxj⟩ := Set.mem_iUnion₂.mp (hcov hxU)
  exact (hx j hj hxj).differentiableAt ((hopen j (hJU hj)).mem_nhds hxj)

end
end DMMAC.Genericity

