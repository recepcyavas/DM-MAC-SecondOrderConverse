import DMMACProof.SubmissionBinaryRankMinor
import Mathlib.Analysis.Convex.PathConnected

/-! # Analyticity of the binary scores and their determinant test -/
namespace DMMAC.Genericity.BinaryPlane
open Filter Topology Finset
open scoped BigOperators
open Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

private theorem analytic_score {s : E → ℝ} (hs : AnalyticAt ℝ s x) (h : 0<s x) (i : BIndex) :
    AnalyticAt ℝ (fun z => score (s z) i) x := by
  fin_cases i
  · change AnalyticAt ℝ (fun z => (-1)/s z) x
    exact analyticAt_const.div hs h.ne'
  · exact hs

private theorem analytic_law {s : E → ℝ} (hs : AnalyticAt ℝ s x) (i : BIndex) :
    AnalyticAt ℝ (fun z => law (s z) i) x := by
  have den : 1+(s x)^2 ≠ 0 := by positivity
  have hd : AnalyticAt ℝ (fun z => 1+(s z)^2) x := analyticAt_const.add (hs.pow _)
  fin_cases i
  · exact (hs.pow 2).div hd den
  · exact analyticAt_const.div hd den

theorem analytic_linearInput {s t lam : E → ℝ} {v : E → V}
    (hs : AnalyticAt ℝ s x) (ht : AnalyticAt ℝ t x) (hl : AnalyticAt ℝ lam x)
    (hv : ∀ i, AnalyticAt ℝ (fun z => v z i) x) (ps : 0<s x) (pt : 0<t x)
    (i j : BIndex) : AnalyticAt ℝ (fun z => linearInput (s z) (t z) (lam z) 1 (v z) i j) x := by
  exact ((hv 0).mul ((hl.mul (analytic_score hs ps i)).add (analyticAt_const.mul (analytic_score ht pt j)))).add
    (((hv 1).mul (analytic_score hs ps i)).mul (analytic_score ht pt j))

private theorem analytic_linearColumn {t : E → ℝ} {v : E → V}
    (ht : AnalyticAt ℝ t x) (hv : ∀ i, AnalyticAt ℝ (fun z => v z i) x) (pt : 0<t x)
    (j : BIndex) : AnalyticAt ℝ (fun z => linearColumn (t z) 1 (v z) j) x :=
  (analyticAt_const.mul (hv 0)).mul (analytic_score ht pt j)

private theorem analytic_average {s t : E → ℝ} {f : E → BIndex → BIndex → ℝ}
    (hs : AnalyticAt ℝ s x) (ht : AnalyticAt ℝ t x)
    (hf : ∀ i j, AnalyticAt ℝ (fun z => f z i j) x) :
    AnalyticAt ℝ (fun z => average (s z) (t z) (f z)) x := by
  exact univ.analyticAt_fun_sum fun i _ => univ.analyticAt_fun_sum fun j _ =>
    ((analytic_law hs i).mul (analytic_law ht j)).mul (hf i j)

private theorem analytic_log {f : E → ℝ} (h : AnalyticAt ℝ f x) (hp : 0<f x) :
    AnalyticAt ℝ (fun z => Real.log (f z)) x :=
  AnalyticAt.comp (f := f) (analyticAt_log hp) h

theorem analytic_phi {s t lam : E → ℝ} {v : E → V}
    (hs : AnalyticAt ℝ s x) (ht : AnalyticAt ℝ t x) (hl : AnalyticAt ℝ lam x)
    (hv : ∀ i, AnalyticAt ℝ (fun z => v z i) x) (ps : 0<s x) (pt : 0<t x)
    (hp : positiveTable (s x) (t x) (lam x) 1 (v x)) (α : ℝ) (r : Fin 2) :
    AnalyticAt ℝ (fun z => phi (s z) (t z) (lam z) 1 α (v z) r) x := by
  apply analytic_average hs ht
  intro i j
  have A := (analyticAt_const (v := (1:ℝ))).add (analytic_linearInput hs ht hl hv ps pt i j)
  have B := (analyticAt_const (v := (1:ℝ))).add (analytic_linearColumn ht hv pt j)
  have C := (analytic_log A (hp i j)).sub ((analyticAt_const (v := (1-α))).mul (analytic_log B (positive_column ps hp j)))
  by_cases e : r=0
  · convert ((analytic_score hs ps i).mul A).mul C using 1
    simp [e,Pi.mul_def,Pi.add_def,Pi.sub_def]
  · convert ((analytic_score ht pt j).mul A).mul C using 1
    simp [e,Pi.mul_def,Pi.add_def,Pi.sub_def]

theorem analytic_grad {s t lam : E → ℝ} {v a : E → V}
    (hs : AnalyticAt ℝ s x) (ht : AnalyticAt ℝ t x) (hl : AnalyticAt ℝ lam x)
    (hv : ∀ i, AnalyticAt ℝ (fun z => v z i) x) (ha : ∀ i, AnalyticAt ℝ (fun z => a z i) x)
    (ps : 0<s x) (pt : 0<t x)
    (hp : positiveTable (s x) (t x) (lam x) 1 (v x)) (α : ℝ) (r : Fin 2) :
    AnalyticAt ℝ (fun z => grad (s z) (t z) (lam z) 1 α (v z) (a z) r) x := by
  apply analytic_average hs ht
  intro i j
  have A := (analyticAt_const (v := (1:ℝ))).add (analytic_linearInput hs ht hl hv ps pt i j)
  have B := (analyticAt_const (v := (1:ℝ))).add (analytic_linearColumn ht hv pt j)
  have da := analytic_linearInput hs ht hl ha ps pt i j
  have db := analytic_linearColumn ht ha pt j
  have C := (analytic_log A (hp i j)).sub ((analyticAt_const (v := (1-α))).mul (analytic_log B (positive_column ps hp j)))
  have G := ((da.mul C).add da).sub
    ((((analyticAt_const (v := (1-α))).mul A).mul db).div B (positive_column ps hp j).ne')
  by_cases e : r=0
  · convert (analytic_score hs ps i).mul G using 1
    simp [e,gradCore,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.div_def]
  · convert (analytic_score ht pt j).mul G using 1
    simp [e,gradCore,Pi.mul_def,Pi.add_def,Pi.sub_def,Pi.div_def]

theorem analytic_wedge {v w : E → V} (hv : ∀ i, AnalyticAt ℝ (fun z => v z i) x)
    (hw : ∀ i, AnalyticAt ℝ (fun z => w z i) x) :
    AnalyticAt ℝ (fun z => wedge (v z) (w z)) x := ((hv 0).mul (hw 1)).sub ((hv 1).mul (hw 0))

theorem analytic_test {s t lam : E → ℝ} {u v : E → V}
    (hs : AnalyticAt ℝ s x) (ht : AnalyticAt ℝ t x) (hl : AnalyticAt ℝ lam x)
    (hu : ∀ i, AnalyticAt ℝ (fun z => u z i) x) (hv : ∀ i, AnalyticAt ℝ (fun z => v z i) x)
    (ps : 0<s x) (pt : 0<t x)
    (hpu : positiveTable (s x) (t x) (lam x) 1 (u x))
    (hpv : positiveTable (s x) (t x) (lam x) 1 (v x)) (α : ℝ) :
    AnalyticAt ℝ (fun z => rankTest (s z) (t z) (lam z) 1 α (u z) (v z)) x := by
  have hf {w : E → V} (hw : ∀ i, AnalyticAt ℝ (fun z => w z i) x)
      (hpw : positiveTable (s x) (t x) (lam x) 1 (w x)) (a : V) (r : Fin 2) :
      AnalyticAt ℝ (fun z => defect (s z) (t z) (lam z) 1 α (u z) (v z) (w z) a r) x := by
    have h := analytic_grad hs ht hl hw (a := fun _ => a) (fun _ => analyticAt_const) ps pt hpw α r
    exact ((analytic_wedge hu hv).mul h).sub
      ((((analytic_wedge (v := fun _ => a) (fun _ => analyticAt_const) hv).mul
        (analytic_phi hs ht hl hu ps pt hpu α r))).add
        ((analytic_wedge (w := fun _ => a) hu (fun _ => analyticAt_const)).mul
          (analytic_phi hs ht hl hv ps pt hpv α r)))
  exact (analytic_wedge (hf hu hpu (basis 0)) (hf hu hpu (basis 1))).mul
    (analytic_wedge (hf hv hpv (basis 0)) (hf hv hpv (basis 1)))

end
end DMMAC.Genericity.BinaryPlane

