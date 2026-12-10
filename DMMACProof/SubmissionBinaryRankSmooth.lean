import DMMACProof.SubmissionBinaryRankReconstruction

/-! # Smoothness of the parameter maps and nontriviality of the fiber equation -/
namespace DMMAC.Genericity.BinaryPlane
open Set Topology Filter
open Classical
noncomputable section

private theorem baseProj (p : Param) (i : Fin 7) : AnalyticAt ℝ (fun z : Param => z.1 i) p :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) i).analyticAt p.1).comp
    ((ContinuousLinearMap.fst ℝ Base V).analyticAt p)

private theorem lastProj (p : Param) (i : Fin 2) : AnalyticAt ℝ (fun z : Param => z.2 i) p :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).analyticAt p.2).comp
    ((ContinuousLinearMap.snd ℝ Base V).analyticAt p)

private theorem uProj (p : Param) (i : Fin 2) : AnalyticAt ℝ (fun z : Param => uPoint z.1 i) p :=
  (uPoint_analytic p.1 i).comp ((ContinuousLinearMap.fst ℝ Base V).analyticAt p)

private theorem vProj (p : Param) (i : Fin 2) : AnalyticAt ℝ (fun z : Param => vPoint z.1 i) p :=
  (vPoint_analytic p.1 i).comp ((ContinuousLinearMap.fst ℝ Base V).analyticAt p)

theorem analytic_triangle (p : Param) : AnalyticAt ℝ triangleDet p :=
  analytic_wedge (fun i => (uProj p i).sub (lastProj p i)) (fun i => (vProj p i).sub (lastProj p i))

theorem isOpen_domain : IsOpen domain := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hB : ∀ᶠ z : Param in 𝓝 p,z.1∈pairDomain :=
    continuous_fst.continuousAt.eventually (isOpen_pairDomain.mem_nhds hp.1)
  have htable : ∀ᶠ z : Param in 𝓝 p, z.2∈positiveDomain (z.1 0) (z.1 1) (z.1 2) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have e := analytic_linearInput (baseProj p 0) (baseProj p 1) (baseProj p 2) (lastProj p)
      hp.1.1 hp.1.2.1 i j
    exact (continuousAt_const.add e.continuousAt).eventually (lt_mem_nhds (hp.2.1 i j))
  exact hB.and (htable.and (((analytic_wedge (uProj p) (vProj p)).continuousAt.eventually
    (isOpen_ne.mem_nhds hp.2.2.1)).and (((analytic_wedge (lastProj p) (vProj p)).continuousAt.eventually
    (isOpen_ne.mem_nhds hp.2.2.2.1)).and ((analytic_triangle p).continuousAt.eventually
    (isOpen_ne.mem_nhds hp.2.2.2.2)))))

theorem residual_analytic_at (α : ℝ) (p : Param) (hp : p ∈ domain) :
    AnalyticAt ℝ (residual α) p := by
  apply analyticAt_pi_iff.mpr
  intro r
  have h₁ := analytic_phi (baseProj p 0) (baseProj p 1) (baseProj p 2) (uProj p) hp.1.1 hp.1.2.1 hp.1.2.2.1 α r
  have h₂ := analytic_phi (baseProj p 0) (baseProj p 1) (baseProj p 2) (vProj p) hp.1.1 hp.1.2.1 hp.1.2.2.2 α r
  have h₃ := analytic_phi (baseProj p 0) (baseProj p 1) (baseProj p 2) (lastProj p) hp.1.1 hp.1.2.1 hp.2.1 α r
  exact ((analytic_wedge (uProj p) (vProj p)).mul h₃).sub
    (((analytic_wedge (lastProj p) (vProj p)).mul h₁).add ((analytic_wedge (uProj p) (lastProj p)).mul h₂))

theorem channelMap_analytic_at (p : Param) (hp : p ∈ domain) : AnalyticAt ℝ channelMap p := by
  have a (i) := (uProj p i).sub (lastProj p i)
  have b (i) := (vProj p i).sub (lastProj p i)
  have hd := ((a 0).mul (b 1)).sub ((b 0).mul (a 1))
  have he : (uPoint p.1 0-p.2 0)*(vPoint p.1 1-p.2 1) -
      (vPoint p.1 0-p.2 0)*(uPoint p.1 1-p.2 1) ≠ 0 := by
    simpa only [triangleDet,wedge,Pi.sub_apply,mul_comm (vPoint p.1 0-p.2 0) (uPoint p.1 1-p.2 1)]
      using hp.2.2.2.2
  have hw₀ : AnalyticAt ℝ (fun z => (weights z).1) p := by
    exact (((b 1).mul (lastProj p 0).neg).sub ((b 0).mul (lastProj p 1).neg)).div hd he
  have hw₁ : AnalyticAt ℝ (fun z => (weights z).2) p := by
    exact (((a 0).mul (lastProj p 1).neg).sub ((a 1).mul (lastProj p 0).neg)).div hd he
  apply analyticAt_pi_iff.mpr
  intro ro
  by_cases e : ro.2=0
  · simp only [channelMap,ite_eq_left e]
    exact hw₀.mul (analyticAt_const.add (analytic_linearInput (baseProj p 0) (baseProj p 1) (baseProj p 2)
      (uProj p) hp.1.1 hp.1.2.1 ro.1.1 ro.1.2))
  · simp only [channelMap,ite_eq_right e]
    exact hw₁.mul (analyticAt_const.add (analytic_linearInput (baseProj p 0) (baseProj p 1) (baseProj p 2)
      (vProj p) hp.1.1 hp.1.2.1 ro.1.1 ro.1.2))

private theorem hessian_add (s t lam α : ℝ) (a b : V) :
    hessian s t lam 1 α (a+b) (a+b) 0 =
      hessian s t lam 1 α a a 0+hessian s t lam 1 α a b 0+
      hessian s t lam 1 α b a 0+hessian s t lam 1 α b b 0 := by
  simp only [hessian,average,← Finset.sum_add_distrib,linearInput,linearColumn,Pi.add_apply]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

private theorem one_linear_impossible (s t lam : ℝ) (α : Set.Ioc (0:ℝ) 1) (hs : 0<s) (ht : 0<t)
    (L : V →ₗ[ℝ] ℝ) : ∃ v∈positiveDomain s t lam, phi s t lam 1 α v 0 ≠ L v := by
  by_contra! h
  have eh (b : V) (x : ℝ) : atDir 0 b x=x • b := by funext k; simp [atDir]
  have hsmall (b : V) : (fun x => phi s t lam 1 α (atDir 0 b x) 0) =ᶠ[𝓝 0] (fun x : ℝ => x*L b) := by
    have hc : ContinuousAt (fun x : ℝ => x • b) 0 := by fun_prop
    have hz : (0:ℝ) • b ∈ positiveDomain s t lam := by simpa using zero_positiveDomain s t lam
    filter_upwards [hc.eventually ((isOpen_positiveDomain s t lam).mem_nhds hz)] with x hx
    rw [eh,h (x • b) hx,map_smul,smul_eq_mul]
  have hlin (b : V) : grad s t lam 1 α 0 b 0=L b := by
    have hd := phi_line_derivative s t lam 1 α hs 0 b 0 (by
      simp [eh,positiveTable,linearInput]) 0
    have h' := hd.congr_of_eventuallyEq (hsmall b).symm
    have ha : HasDerivAt (fun x : ℝ => x*L b) (L b) 0 := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id (0:ℝ)).mul_const (L b)
    simpa [eh] using h'.unique ha
  have hquad (b : V) : hessian s t lam 1 α b b 0=0 := by
    have hlim := phi_axis_second_limit s t lam 1 α hs b 0
    have hz : (fun x => (phi s t lam 1 α (atDir 0 b x) 0 - x*grad s t lam 1 α 0 b 0)/x^2)
        =ᶠ[𝓝[>] (0:ℝ)] (fun _ => 0) := by
      filter_upwards [(hsmall b).filter_mono nhdsWithin_le_nhds] with x hx
      simp only [hx,hlin,sub_self,zero_div]
    have he := tendsto_nhds_unique (hlim.congr' hz) (tendsto_const_nhds (x := (0:ℝ)))
    linarith
  obtain ⟨_,hm,_⟩ := hessian_coordinates s t lam 1 α hs ht
  have e := hessian_add s t lam α (basis 0) (basis 1)
  rw [hquad,hquad,hquad, hessian_swap s t lam 1 α (basis 1) (basis 0),hm] at e
  norm_num at e
  have hα := α.property.1
  linarith

/-- For every base with independent first two points, the first component
of the fiber score equation is nontrivial on its connected positivity domain. -/
theorem fiber_data (α : Set.Ioc (0:ℝ) 1) (p : Param) (hp : p∈domain) :
    ∃ T : Set V, IsOpen T ∧ IsConnected T ∧ p.2∈T ∧
      (∀ y∈T, AnalyticAt ℝ (fun b => residual α (p.1,b) 0) y) ∧
      ∃ y∈T, residual α (p.1,y) 0≠0 := by
  let T := positiveDomain (p.1 0) (p.1 1) (p.1 2)
  let u := uPoint p.1
  let v := vPoint p.1
  let φ := phi (p.1 0) (p.1 1) (p.1 2) 1 α
  refine ⟨T,isOpen_positiveDomain _ _ _,(convex_positiveDomain _ _ _).isConnected
    ⟨0,zero_positiveDomain _ _ _⟩,hp.2.1,?_,?_⟩
  · intro y hy
    have e := analytic_phi (s := fun _ : V => p.1 0) (t := fun _ => p.1 1)
      (lam := fun _ => p.1 2) (v := id) analyticAt_const analyticAt_const analyticAt_const
      (fun k => (ContinuousLinearMap.proj (R := ℝ) k).analyticAt y) hp.1.1 hp.1.2.1 hy α 0
    have P (i : Fin 2) := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).analyticAt y
    have da := analytic_wedge (v := id) (w := fun _ : V => v) P (fun _ => analyticAt_const)
    have db := analytic_wedge (v := fun _ : V => u) (w := id) (fun _ => analyticAt_const) P
    exact ((analyticAt_const (v := wedge u v)).mul e).sub
      ((da.mul (analyticAt_const (v := φ u 0))).add (db.mul (analyticAt_const (v := φ v 0))))
  · let L : V →ₗ[ℝ] ℝ := {
      toFun := fun b => numerator φ u v b 0 / wedge u v
      map_add' := by intro a b; simp [numerator,wedge,Pi.add_apply]; ring
      map_smul' := by intro c b; simp [numerator,wedge,Pi.smul_apply]; ring }
    obtain ⟨y,hy,hn⟩ := one_linear_impossible (p.1 0) (p.1 1) (p.1 2) α hp.1.1 hp.1.2.1 L
    refine ⟨y,hy,?_⟩
    change wedge u v * φ y 0 - numerator φ u v y 0 ≠ 0
    intro he
    apply hn
    change φ y 0 = numerator φ u v y 0 / wedge u v
    exact (eq_div_iff hp.2.2.1).mpr (by linarith)

end
end DMMAC.Genericity.BinaryPlane

