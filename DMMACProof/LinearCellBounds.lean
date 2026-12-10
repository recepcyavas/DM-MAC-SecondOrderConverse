import DMMACProof.LinearTailSplit

/-! Conversion of good projection tails into the two bounds needed by Part A.
The only literature input here is the finite, uniform-law case of Vershynin,
Proposition 2.6.1, implications (i) to (ii) at p=2 and (i) to (iv). -/
namespace DMMAC
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section
universe u

/-- The constant d is the square of a common comparison constant for K₂,K₄
relative to the tail scale K₁. The quantile event uses the source's weak
threshold. Uniform distributions on nonempty finite sets suffice here. -/
def VershyninSubgaussian : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ (Ω : Type u) (C : Finset Ω), C.Nonempty →
    ∀ (Z : Ω → ℝ) (K : ℝ), 0 < K → cellAvg C Z = 0 →
    (∀ t : ℝ, 0 ≤ t → cellWeight C (C.filter fun m => t ≤ |Z m|) ≤
      2*Real.exp (-(t^2)/K^2)) →
    (∀ τ : ℝ, cellAvg C (fun m => Real.exp (τ*Z m)) ≤ Real.exp (d*K^2*τ^2)) ∧
    cellAvg C (fun m => (Z m)^2) ≤ 2*d*K^2

variable {Ω : Type u} {ι : Type*} [Fintype ι]

def CellMGF (β : ℝ) (C : Finset Ω) (A : Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ v : EuclideanSpace ℝ ι,
    cellAvg C (fun m => Real.exp (centeredProj C A v m)) ≤ Real.exp (β*‖v‖^2)

def CellCovBound (β : ℝ) (C : Finset Ω) (A : Ω → EuclideanSpace ℝ ι) : Prop :=
  ∀ v : EuclideanSpace ℝ ι,
    cellAvg C (fun m => (centeredProj C A v m)^2) ≤ 2*β*‖v‖^2

private theorem avg_unit {C : Finset Ω} (hC : C.Nonempty) : cellAvg C (fun _ => (1:ℝ)) = 1 := by
  have hc : (C.card:ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  simp [cellAvg,hc]

private theorem avg_scale_square (C : Finset Ω) (Z : Ω → ℝ) (r : ℝ) :
    cellAvg C (fun m => (r*Z m)^2) = r^2 * cellAvg C (fun m => (Z m)^2) := by
  simp only [cellAvg,mul_pow,← mul_sum]
  ring

private theorem stable_two_sided {C : Finset Ω} (hC : C.Nonempty) (A : Ω → EuclideanSpace ℝ ι)
    {θ : ℝ} (hθ : 0 < θ) (h : LinearTailStable θ C A)
    (v : EuclideanSpace ℝ ι) (hv : ‖v‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    cellWeight C (C.filter fun m => t ≤ |centeredProj C A v m|) ≤
      2 * Real.exp (-(t^2)/(Real.sqrt (8*θ))^2) := by
  classical
  rw [Real.sq_sqrt (by positivity)]
  have hden : (0:ℝ) < C.card := by exact_mod_cast hC.card_pos
  rcases ht.eq_or_lt with rfl | ht
  · simp [cellWeight,hden.ne']
  let T := C.filter (fun m => t/2 < centeredProj C A v m)
  let U := C.filter (fun m => t/2 < centeredProj C A (-v) m)
  let S := C.filter (fun m => t ≤ |centeredProj C A v m|)
  have hsub : S ⊆ T ∪ U := by
    intro m hm
    obtain ⟨hm₁,hm₂⟩ := mem_filter.mp hm
    by_cases hs : 0 ≤ centeredProj C A v m
    · exact mem_union_left _ (mem_filter.mpr ⟨hm₁,by rw [abs_of_nonneg hs] at hm₂; linarith⟩)
    · apply mem_union_right _ (mem_filter.mpr ⟨hm₁,?_⟩)
      rw [abs_of_neg (lt_of_not_ge hs)] at hm₂
      have hn : centeredProj C A (-v) m = -centeredProj C A v m := by simp [centeredProj]
      rw [hn]; linarith
  have hcard : S.card ≤ T.card + U.card := (card_le_card hsub).trans (card_union_le _ _)
  calc
    _ ≤ cellWeight C T + cellWeight C U := by
      unfold cellWeight
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hden.le
    _ ≤ Real.exp (-((t/2)^2)/(2*θ)) + Real.exp (-((t/2)^2)/(2*θ)) :=
      add_le_add (h v hv (t/2) (by positivity)) (h (-v) (by simpa using hv) (t/2) (by positivity))
    _ = _ := by rw [show -((t/2)^2)/(2*θ) = -(t^2)/(8*θ) by ring]; ring

/-- One absolute constant works in both conclusions (88) and (255);
in particular it is chosen before n, the cell, and its dimension. -/
theorem stable_cell_bounds (source : VershyninSubgaussian.{u}) :
    ∃ c₇ : ℝ, 0 < c₇ ∧ ∀ (Ω : Type u) (ι : Type*) [Fintype ι] (C : Finset Ω),
      C.Nonempty → ∀ (A : Ω → EuclideanSpace ℝ ι) (β : ℝ),
      0 < β → LinearTailStable (β/c₇) C A → CellMGF β C A ∧ CellCovBound β C A := by
  obtain ⟨d,hd,hsrc⟩ := source
  refine ⟨8*d,by positivity,?_⟩
  intro Ω ι _ C hC A β hβ hstable
  let θ := β/(8*d)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  let K := Real.sqrt (8*θ)
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hK2 : d*K^2 = β := by
    unfold K; rw [Real.sq_sqrt (by positivity)]; dsimp [θ]; field_simp
  have unit (v : EuclideanSpace ℝ ι) (hv : ‖v‖=1) :
      (∀ τ : ℝ, cellAvg C (fun m => Real.exp (τ*centeredProj C A v m)) ≤ Real.exp (β*τ^2)) ∧
      cellAvg C (fun m => (centeredProj C A v m)^2) ≤ 2*β := by
    have result := hsrc Ω C hC (centeredProj C A v) K hK (centeredProj_zero C hC A v)
      (stable_two_sided hC A hθ hstable v hv)
    rw [hK2, show 2*d*K^2 = 2*β by rw [mul_assoc,hK2]] at result
    exact result
  have both (v : EuclideanSpace ℝ ι) :
      cellAvg C (fun m => Real.exp (centeredProj C A v m)) ≤ Real.exp (β*‖v‖^2) ∧
      cellAvg C (fun m => (centeredProj C A v m)^2) ≤ 2*β*‖v‖^2 := by
    by_cases hzero : v = 0
    · subst v; simp [centeredProj,cellAvg, hC.card_pos.ne']
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr hzero
    let w := (‖v‖⁻¹:ℝ) • v
    have hw : ‖w‖ = 1 := by simp [w,norm_smul,hv.ne']
    have hwv : ‖v‖ • w = v := by simp [w,smul_smul,hv.ne']
    have he (m : Ω) : centeredProj C A v m = ‖v‖ * centeredProj C A w m := by
      conv_lhs => rw [← hwv]
      exact real_inner_smul_left _ _ _
    obtain ⟨hm,hv₂⟩ := unit w hw
    constructor
    · simpa only [he] using hm ‖v‖
    · calc _ = ‖v‖^2 * cellAvg C (fun m => (centeredProj C A w m)^2) := by
             rw [show (fun m => (centeredProj C A v m)^2) =
               (fun m => (‖v‖ * centeredProj C A w m)^2) from
               funext fun m => congrArg (fun x : ℝ => x^2) (he m)]
             exact avg_scale_square _ _ _
           _ ≤ ‖v‖^2*(2*β) := mul_le_mul_of_nonneg_left hv₂ (sq_nonneg _)
           _ = _ := mul_comm _ _
  exact ⟨fun v => (both v).1, fun v => (both v).2⟩

end
end DMMAC
