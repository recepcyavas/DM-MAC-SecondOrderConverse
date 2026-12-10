import DMMACProof.SubmissionBinaryRankTaylor

/-! # A nonsingular small-axis pair for each fixed weight -/
namespace DMMAC.Genericity.BinaryPlane
open Filter Topology Finset
open scoped BigOperators
open Classical
noncomputable section

/-- The numerator of the linear interpolant, a linear function of its last argument. -/
def numerator (φ : V → V) (u v b : V) : V :=
  fun r => wedge b v*φ u r+wedge u b*φ v r

def defect (s t lam mu α : ℝ) (u v w a : V) : V := fun r =>
  wedge u v*grad s t lam mu α w a r - numerator (phi s t lam mu α) u v a r

def rankTest (s t lam mu α : ℝ) (u v : V) :=
  wedge (defect s t lam mu α u v u (basis 0)) (defect s t lam mu α u v u (basis 1)) *
    wedge (defect s t lam mu α u v v (basis 0)) (defect s t lam mu α u v v (basis 1))

theorem hessian_swap (s t lam mu α : ℝ) (a b : V) :
    hessian s t lam mu α a b=hessian s t lam mu α b a := by
  funext r
  unfold hessian average
  repeat' (apply sum_congr rfl; intro _ _)
  ring

private theorem axis_defect (s t lam mu α : ℝ) (x : ℝ) (k c r : Fin 2) :
    let u := atDir 0 (basis 0) x
    let v := atDir 0 (basis 1) x
    defect s t lam mu α u v (atDir 0 (basis c) x) (basis k) r =
      x^2*grad s t lam mu α (atDir 0 (basis c) x) (basis k) r -
      x*phi s t lam mu α (atDir 0 (basis k) x) r := by
  intro u v
  change wedge u v*_ - (wedge (basis k) v*_+wedge u (basis k)*_) = _
  have e : wedge u v=x^2 := by simp [wedge,u,v,atDir,basis]; ring
  rw [e]
  fin_cases k <;> simp [wedge,u,v,atDir,basis]

private theorem axis_limit (s t lam mu α : ℝ) (hs : 0<s) (k c r : Fin 2) :
    Tendsto (fun x => defect s t lam mu α (atDir 0 (basis 0) x) (atDir 0 (basis 1) x)
        (atDir 0 (basis c) x) (basis k) r / x^3)
      (𝓝[>] (0:ℝ)) (𝓝 (hessian s t lam mu α (basis k) (basis c) r -
        hessian s t lam mu α (basis k) (basis k) r / 2)) := by
  refine ((grad_axis_first_limit s t lam mu α (basis k) (basis c) r).sub
    (phi_axis_second_limit s t lam mu α hs (basis k) r)).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with x hx
  rw [axis_defect]
  change 0 < x at hx
  field_simp [hx.ne']
  ring

private theorem wedge_limit {f g : ℝ → V} {a b : V}
    (hf : ∀ r, Tendsto (fun x => f x r/x^3) (𝓝[>] (0:ℝ)) (𝓝 (a r)))
    (hg : ∀ r, Tendsto (fun x => g x r/x^3) (𝓝[>] (0:ℝ)) (𝓝 (b r))) :
    Tendsto (fun x => wedge (f x) (g x)/x^6) (𝓝[>] (0:ℝ)) (𝓝 (wedge a b)) := by
  refine (((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with x hx
  change 0<x at hx
  unfold wedge
  field_simp [hx.ne']

private theorem positive_small_axis (s t lam mu : ℝ) (k : Fin 2) :
    ∀ᶠ x in 𝓝 (0:ℝ), positiveTable s t lam mu (atDir 0 (basis k) x) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have h : ContinuousAt (fun x => 1+linearInput s t lam mu (atDir 0 (basis k) x) i j) 0 := by
    simp only [linearInput_line]
    fun_prop
  exact h.eventually (lt_mem_nhds (by simp [atDir,linearInput]))

private theorem small_axis_rankTest (s t lam mu α : ℝ) (hs : 0<s)
    (U V' Z : V)
    (hU : hessian s t lam mu α (basis 0) (basis 0)=U)
    (hV : hessian s t lam mu α (basis 0) (basis 1)=V')
    (hZ : hessian s t lam mu α (basis 1) (basis 1)=Z)
    (hn : wedge U (2 • V'-Z)≠0 ∧ wedge (2 • V'-U) Z≠0) :
    ∃ u v : V, positiveTable s t lam mu u ∧ positiveTable s t lam mu v ∧
      wedge u v ≠ 0 ∧ rankTest s t lam mu α u v ≠ 0 := by
  let F (c k : Fin 2) (x : ℝ) := defect s t lam mu α (atDir 0 (basis 0) x) (atDir 0 (basis 1) x)
    (atDir 0 (basis c) x) (basis k)
  let H (c k r : Fin 2) := hessian s t lam mu α (basis k) (basis c) r-
    hessian s t lam mu α (basis k) (basis k) r/2
  have h (c : Fin 2) := wedge_limit (f := F c 0) (g := F c 1)
    (a := H c 0) (b := H c 1) (axis_limit s t lam mu α hs 0 c) (axis_limit s t lam mu α hs 1 c)
  have hswap := (hessian_swap s t lam mu α (basis 1) (basis 0)).trans hV
  have h₀ : wedge (H 0 0) (H 0 1) = wedge U (2 • V'-Z)/4 := by
    simp only [H,wedge,hU,hV,hZ,hswap,Pi.sub_apply,Pi.smul_apply,two_smul,Pi.add_apply]
    ring
  have h₁ : wedge (H 1 0) (H 1 1) = wedge (2 • V'-U) Z/4 := by
    simp only [H,wedge,hU,hV,hZ,hswap,Pi.sub_apply,Pi.smul_apply,two_smul,Pi.add_apply]
    ring
  have e (c : Fin 2) : wedge (H c 0) (H c 1) ≠ 0 := by
    fin_cases c
    · change wedge (H 0 0) (H 0 1) ≠ 0
      rw [h₀]
      exact div_ne_zero hn.1 (by norm_num)
    · change wedge (H 1 0) (H 1 1) ≠ 0
      rw [h₁]
      exact div_ne_zero hn.2 (by norm_num)
  have hn' (c : Fin 2) : ∀ᶠ x in 𝓝[>] (0:ℝ), wedge (F c 0 x) (F c 1 x) ≠ 0 := by
    filter_upwards [(h c).eventually (isOpen_ne.mem_nhds (e c))] with x hx
    exact fun he => hx (by simp [he])
  have hpos : ∀ᶠ x in 𝓝[>] (0:ℝ), positiveTable s t lam mu (atDir 0 (basis 0) x) ∧
      positiveTable s t lam mu (atDir 0 (basis 1) x) := ((positive_small_axis s t lam mu 0).and
    (positive_small_axis s t lam mu 1)).filter_mono nhdsWithin_le_nhds
  have hgt : ∀ᶠ x : ℝ in 𝓝[>] 0, 0<x := self_mem_nhdsWithin
  obtain ⟨x,hx,⟨hpu,hpv⟩,hu,hv⟩ := (hgt.and (hpos.and ((hn' 0).and (hn' 1)))).exists
  refine ⟨_,_,hpu,hpv,?_,mul_ne_zero hu hv⟩
  change 0<x at hx
  simp [wedge,atDir,basis,hx.ne']

/-- The chart with second direction coefficient one has a nonsingular pair
for every fixed weight. -/
theorem exists_regular_pair (α : Set.Ioc (0:ℝ) 1) :
    ∃ (s t lam : ℝ) (u v : V), 0<s ∧ 0<t ∧ positiveTable s t lam 1 u ∧
      positiveTable s t lam 1 v ∧ wedge u v ≠ 0 ∧ rankTest s t lam 1 α u v ≠ 0 := by
  obtain ⟨s,hs,hsk⟩ := exists_unit_skew
  rcases α.property.2.lt_or_eq with ha | ha
  · obtain ⟨hu,hv,hz⟩ := hessian_coordinates s s 1 1 α hs hs
    simp only [hsk,mul_one,one_pow,one_mul] at hu hv hz
    obtain ⟨u,v,pu,pv,huv,h⟩ := small_axis_rankTest s s 1 1 α hs _ _ _ hu hv hz
      (interior_minor_coefficients α α.property.1 ha)
    exact ⟨s,s,1,u,v,hs,hs,pu,pv,huv,h⟩
  · obtain ⟨hu,hv,hz⟩ := hessian_coordinates s s (1/2) 1 α hs hs
    have U : hessian s s (1/2) 1 α (basis 0) (basis 0) = ![1/4,1] := by rw [hu,hsk,ha]; norm_num
    have M : hessian s s (1/2) 1 α (basis 0) (basis 1) = ![1,1/2] := by rw [hv,ha]; norm_num
    have Z : hessian s s (1/2) 1 α (basis 1) (basis 1) = ![1,1] := by rw [hz,hsk]
    have hn : wedge (![1/4,1] : V) (2 • (![1,1/2] : V) - ![1,1]) ≠ 0 ∧
        wedge (2 • (![1,1/2] : V) - ![1/4,1]) ![1,1] ≠ 0 := by
      norm_num [wedge,Pi.sub_apply,Pi.smul_apply]
    obtain ⟨u,v,pu,pv,huv,h⟩ := small_axis_rankTest s s (1/2) 1 α hs _ _ _ U M Z hn
    exact ⟨s,s,1/2,u,v,hs,hs,pu,pv,huv,h⟩

end
end DMMAC.Genericity.BinaryPlane

