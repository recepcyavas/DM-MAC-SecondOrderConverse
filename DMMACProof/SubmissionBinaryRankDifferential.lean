import DMMACProof.SubmissionBinaryRankSmooth

/-! # Surjectivity of both score equations at a regular pair -/
namespace DMMAC.Genericity.BinaryPlane
open Set Filter Topology
open scoped BigOperators
open Classical
noncomputable section

private def pushU (a : V) : Param := (pack 0 0 0 a 0,0)

private theorem shift_residual (α : ℝ) (p : Param) (a : V) (t : ℝ) (r : Fin 2) :
    let φ := phi (p.1 0) (p.1 1) (p.1 2) 1 α
    let u := atDir (uPoint p.1) a t
    let v := vPoint p.1
    residual α (p+t • pushU a) r =
      wedge u v*φ p.2 r - (wedge p.2 v * φ u r + wedge u p.2 * φ v r) := by
  intro φ u v
  have eu : uPoint (p+t • pushU a).1=u := by funext i; fin_cases i <;> rfl
  have ev : vPoint (p+t • pushU a).1=v := by funext i; fin_cases i <;> simp [pushU,pack,vPoint,v]
  have ew : (p+t • pushU a).2=p.2 := by simp [pushU]
  have ec (k : Fin 3) : (p+t • pushU a).1 (Fin.castLE (by decide) k)=p.1 (Fin.castLE (by decide) k) := by
    fin_cases k <;> simp [pushU,pack]
  have e₀ : (p+t • pushU a).1 0=p.1 0 := ec 0
  have e₁ : (p+t • pushU a).1 1=p.1 1 := ec 1
  have e₂ : (p+t • pushU a).1 2=p.1 2 := ec 2
  simp only [residual,numerator,ew,eu,ev,e₀,e₁,e₂,φ,v,u]

private theorem wedge_shift (u a v : V) (t : ℝ) : wedge (atDir u a t) v=wedge u v+t*wedge a v := by
  unfold wedge atDir
  ring

private theorem derivative_push (α : ℝ) {p : Param} (hp : p∈domain) (a : V) (r : Fin 2) :
    let u := uPoint p.1
    let v := vPoint p.1
    let φ := phi (p.1 0) (p.1 1) (p.1 2) 1 α
    fderiv ℝ (residual α) p (pushU a) r =
      wedge a v*φ p.2 r -
        (wedge p.2 v*grad (p.1 0) (p.1 1) (p.1 2) 1 α u a r + wedge a p.2*φ v r) := by
  intro u v φ
  let g (t : ℝ) := p+t • pushU a
  have g0 : g 0=p := by simp [g]
  have hg : HasDerivAt g (pushU a) 0 := by
    simpa only [g,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const (pushU a)).const_add p
  have hf := (residual_analytic_at α p hp).differentiableAt.hasFDerivAt
  let evalR := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) r
  have hfg : HasFDerivAt (fun y => residual α y r) (evalR.comp (fderiv ℝ (residual α) p)) p :=
    evalR.hasFDerivAt.comp p hf
  have hfg0 : HasFDerivAt (fun y => residual α y r) (evalR.comp (fderiv ℝ (residual α) p)) (g 0) := by
    rwa [g0]
  have hd := hfg0.comp_hasDerivAt 0 hg
  have hu : atDir u a 0=u := by funext i; simp [atDir]
  have hφ := phi_line_derivative (p.1 0) (p.1 1) (p.1 2) 1 α hp.1.1 u a 0 (by
    rw [hu]; exact hp.1.2.2.1) r
  have hA (b : V) : HasDerivAt (fun t : ℝ => wedge (atDir u a t) b) (wedge a b) 0 := by
    simpa only [wedge_shift,id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (wedge a b)).const_add (wedge u b)
  have hder := ((hA v).mul_const (φ p.2 r)).sub
    ((hφ.const_mul (wedge p.2 v)).add ((hA p.2).mul_const (φ v r)))
  rw [hu] at hder
  apply HasDerivAt.unique hd
  convert hder using 1
  funext t
  exact shift_residual α p a t r

private theorem plucker (a u v w : V) :
    wedge a v*wedge u w-wedge u v*wedge a w=wedge w v*wedge u a := by
  unfold wedge
  ring

private theorem derivative_defect (α : ℝ) {p : Param} (hp : p∈domain) (hz : residual α p=0) (a : V) :
    let u := uPoint p.1
    let v := vPoint p.1
    fderiv ℝ (residual α) p (pushU a) =
      (-(wedge p.2 v)/wedge u v) • defect (p.1 0) (p.1 1) (p.1 2) 1 α u v u a := by
  intro u v
  let φ := phi (p.1 0) (p.1 1) (p.1 2) 1 α
  funext r
  have eq := congrFun hz r
  change wedge u v * φ p.2 r - (wedge p.2 v * φ u r + wedge u p.2 * φ v r) = 0 at eq
  rw [derivative_push α hp a r]
  change wedge a v * φ p.2 r - (wedge p.2 v * _ + wedge a p.2 * φ v r) =
    (-(wedge p.2 v)/wedge u v)*(wedge u v * _ - (wedge a v * φ u r + wedge u a * φ v r))
  rw [div_mul_eq_mul_div,eq_div_iff hp.2.2.1]
  linear_combination wedge a v * eq + φ v r * plucker a u v p.2

private theorem surjective_of_wedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] V) (a b : E) (hn : wedge (L a) (L b)≠0) : Function.Surjective L := by
  intro y
  let d := wedge (L a) (L b)
  let c := wedge y (L b)/d
  let e := wedge (L a) y/d
  refine ⟨c • a + e • b,?_⟩
  funext r
  rw [map_add,map_smul,map_smul]
  change (wedge y (L b)/d)*(L a r) + (wedge (L a) y/d)*(L b r) = y r
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff (show d≠0 from hn)]
  fin_cases r
  · change wedge y (L b)*L a 0+wedge (L a) y*L b 0=y 0*wedge (L a) (L b)
    unfold wedge
    ring
  · change wedge y (L b)*L a 1+wedge (L a) y*L b 1=y 1*wedge (L a) (L b)
    unfold wedge
    ring

theorem full_rank_residual (α : ℝ) {p : Param} (hp : p∈domain) (hz : residual α p=0)
    (hn : pairTest α p.1 ≠ 0) : Function.Surjective (fderiv ℝ (residual α) p) := by
  let u := uPoint p.1
  let v := vPoint p.1
  let F := defect (p.1 0) (p.1 1) (p.1 2) 1 α u v u
  have hD : wedge (F (basis 0)) (F (basis 1))≠0 := (mul_ne_zero_iff.mp hn).1
  apply surjective_of_wedge _ (pushU (basis 0)) (pushU (basis 1))
  rw [derivative_defect α hp hz, derivative_defect α hp hz]
  let s := -wedge p.2 v/wedge u v
  have hs : s≠0 := div_ne_zero (neg_ne_zero.mpr hp.2.2.2.1) hp.2.2.1
  change wedge (s • F (basis 0)) (s • F (basis 1))≠0
  have e : wedge (s • F (basis 0)) (s • F (basis 1))=s^2*wedge (F (basis 0)) (F (basis 1)) := by
    simp only [wedge,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ hs) hD

end
end DMMAC.Genericity.BinaryPlane

