import DMMACProof.SubmissionBinaryRankAnalytic

/-! # Connected domains for the joint analytic rank test -/
namespace DMMAC.Genericity.BinaryPlane
open Filter Topology Set
open scoped BigOperators
open Classical
noncomputable section

abbrev Base := Fin 7 → ℝ

def uPoint (w : Base) : V := ![w 3,w 4]
def vPoint (w : Base) : V := ![w 5,w 6]
def pack (s t lam : ℝ) (u v : V) : Base := ![s,t,lam,u 0,u 1,v 0,v 1]

def positiveDomain (s t lam : ℝ) : Set V := {v | positiveTable s t lam 1 v}
def pairDomain : Set Base := {w | 0<w 0 ∧ 0<w 1 ∧
  uPoint w ∈ positiveDomain (w 0) (w 1) (w 2) ∧ vPoint w ∈ positiveDomain (w 0) (w 1) (w 2)}

theorem convex_positiveDomain (s t lam : ℝ) : Convex ℝ (positiveDomain s t lam) := by
  intro u hu v hv a b ha hb hab i j
  have e : 1+linearInput s t lam 1 (a • u+b • v) i j =
      a*(1+linearInput s t lam 1 u i j)+b*(1+linearInput s t lam 1 v i j) := by
    simp only [linearInput,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination -hab
  rw [e]
  rcases ha.eq_or_lt with ha | ha
  · have eb : b=1 := by linarith
    simpa [← ha,eb] using hv i j
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (hu i j)) (mul_nonneg hb (hv i j).le)

theorem zero_positiveDomain (s t lam : ℝ) : 0 ∈ positiveDomain s t lam := by
  intro i j
  simp [linearInput]

theorem isOpen_positiveDomain (s t lam : ℝ) : IsOpen (positiveDomain s t lam) := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have hc : ContinuousAt (fun v : V => 1+linearInput s t lam 1 v i j) u := by
    unfold linearInput
    fun_prop
  exact hc.eventually (lt_mem_nhds (hu i j))

private theorem coordinate_analytic {I : Type*} [Fintype I] (w : I → ℝ) (i : I) :
    AnalyticAt ℝ (fun x : I → ℝ => x i) w := (ContinuousLinearMap.proj (R := ℝ) i).analyticAt w

theorem uPoint_analytic (w : Base) (r : Fin 2) : AnalyticAt ℝ (fun z => uPoint z r) w := by
  fin_cases r
  · exact coordinate_analytic w 3
  · exact coordinate_analytic w 4

theorem vPoint_analytic (w : Base) (r : Fin 2) : AnalyticAt ℝ (fun z => vPoint z r) w := by
  fin_cases r
  · exact coordinate_analytic w 5
  · exact coordinate_analytic w 6

theorem isOpen_pairDomain : IsOpen pairDomain := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hnear (f : Base → V) (hf : ∀ r, AnalyticAt ℝ (fun z => f z r) w)
      (hp : f w ∈ positiveDomain (w 0) (w 1) (w 2)) :
      ∀ᶠ z in 𝓝 w, f z ∈ positiveDomain (z 0) (z 1) (z 2) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have ha := analytic_linearInput (coordinate_analytic w 0) (coordinate_analytic w 1)
      (coordinate_analytic w 2) hf hw.1 hw.2.1 i j
    exact (continuousAt_const.add ha.continuousAt).eventually (lt_mem_nhds (hp i j))
  exact ((continuous_apply 0).continuousAt.eventually (lt_mem_nhds hw.1)).and
    (((continuous_apply 1).continuousAt.eventually (lt_mem_nhds hw.2.1)).and
      ((hnear _ (uPoint_analytic w) hw.2.2.1).and (hnear _ (vPoint_analytic w) hw.2.2.2)))

private theorem unpack_pack (s t l : ℝ) (u v : V) :
    uPoint (pack s t l u v)=u ∧ vPoint (pack s t l u v)=v := by
  constructor <;> funext r <;> fin_cases r <;> rfl

private theorem center_mem (s t l : ℝ) (hs : 0<s) (ht : 0<t) : pack s t l 0 0 ∈ pairDomain := by
  exact ⟨hs,ht,(unpack_pack _ _ _ _ _).1 ▸ zero_positiveDomain _ _ _,
    (unpack_pack _ _ _ _ _).2 ▸ zero_positiveDomain _ _ _⟩

theorem isConnected_pairDomain : IsConnected pairDomain := by
  let anchor := pack 1 1 0 0 0
  have ha : anchor ∈ pairDomain := center_mem _ _ _ one_pos one_pos
  apply IsPathConnected.isConnected
  refine ⟨anchor,ha,?_⟩
  intro w hw
  let m := pack (w 0) (w 1) (w 2) 0 0
  have em := unpack_pack (w 0) (w 1) (w 2) 0 0
  have path₁ : JoinedIn pairDomain anchor m := by
    apply JoinedIn.of_segment_subset
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    have h (r : Fin 2) : 0 < a+b*w r.castSucc.castSucc.castSucc.castSucc.castSucc := by
      have hp : 0 < w r.castSucc.castSucc.castSucc.castSucc.castSucc := by
        fin_cases r <;> first | exact hw.1 | exact hw.2.1
      rcases hb.eq_or_lt with hb | hb
      · simp [← hb] at hab ⊢
        linarith
      · exact add_pos_of_nonneg_of_pos ha (mul_pos hb hp)
    have hu : uPoint (a • anchor + b • m) = 0 := by funext r; fin_cases r <;> simp [uPoint,anchor,m,pack]
    have hv : vPoint (a • anchor + b • m) = 0 := by funext r; fin_cases r <;> simp [vPoint,anchor,m,pack]
    refine ⟨?_,?_,hu ▸ zero_positiveDomain _ _ _, hv ▸ zero_positiveDomain _ _ _⟩
    · simpa [anchor,m,pack] using h 0
    · simpa [anchor,m,pack] using h 1
  apply path₁.trans
  apply JoinedIn.of_segment_subset
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩
  have coords (i : Fin 3) : (a • m+b • w) (Fin.castLE (by decide) i) = w (Fin.castLE (by decide) i) := by
    fin_cases i <;> simp [m,pack, ← add_mul,hab]
  have eu : uPoint (a • m+b • w) = a • (0 : V)+b • uPoint w := by
    funext i; fin_cases i <;> simp [uPoint,m,pack]
  have ev : vPoint (a • m+b • w) = a • (0 : V)+b • vPoint w := by
    funext i; fin_cases i <;> simp [vPoint,m,pack]
  change 0 < (a • m+b • w) 0 ∧ 0 < (a • m+b • w) 1 ∧ _ ∧ _
  have c₀ : (a • m+b • w) 0 = w 0 := coords 0
  have c₁ : (a • m+b • w) 1 = w 1 := coords 1
  have c₂ : (a • m+b • w) 2 = w 2 := coords 2
  rw [c₀,c₁,c₂,eu,ev]
  exact ⟨hw.1,hw.2.1,(convex_positiveDomain _ _ _) (zero_positiveDomain _ _ _) hw.2.2.1 ha hb hab,
    (convex_positiveDomain _ _ _) (zero_positiveDomain _ _ _) hw.2.2.2 ha hb hab⟩

def pairTest (α : ℝ) (w : Base) := rankTest (w 0) (w 1) (w 2) 1 α (uPoint w) (vPoint w)

theorem analytic_pairTest (α : ℝ) (w : Base) (hw : w∈pairDomain) : AnalyticAt ℝ (pairTest α) w :=
  analytic_test (coordinate_analytic w 0) (coordinate_analytic w 1) (coordinate_analytic w 2)
    (uPoint_analytic w) (vPoint_analytic w) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 α

theorem nonzero_pairTest (α : Set.Ioc (0:ℝ) 1) : ∃ w∈pairDomain, pairTest α w ≠ 0 := by
  obtain ⟨s,t,lam,u,v,hs,ht,hu,hv,_,hn⟩ := exists_regular_pair α
  let w := pack s t lam u v
  have e := unpack_pack s t lam u v
  refine ⟨w,⟨hs,ht,e.1 ▸ hu,e.2 ▸ hv⟩,?_⟩
  change rankTest s t lam 1 α (uPoint w) (vPoint w)≠0
  simpa only [w,e.1,e.2] using hn

end
end DMMAC.Genericity.BinaryPlane

