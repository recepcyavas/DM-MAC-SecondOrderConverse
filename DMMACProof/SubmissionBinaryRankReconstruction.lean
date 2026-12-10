import DMMACProof.SubmissionBinaryRankDirection
import DMMACProof.SubmissionBinaryRankStationary
import DMMACProof.SubmissionBinaryRankDomain
import DMMACProof.SubmissionGenericUniqueInverse

/-! # Barycentric reconstruction and the two zero-score equations -/
namespace DMMAC.Genericity.BinaryPlane
open InfoTheory MeasureTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

abbrev Chart := Coordinates BIndex BIndex (Fin 2)
abbrev Param := Base × V

def rowMinor (x : Chart) :=
  (x ((0,0),0)-x ((1,0),0))*(x ((0,1),1)-x ((1,0),1)) -
  (x ((0,0),1)-x ((1,0),1))*(x ((0,1),0)-x ((1,0),0))

theorem ae_rowMinor : ∀ᵐ x : Chart ∂volume, rowMinor x ≠ 0 := by
  have h := Literature.mityagin rowMinor (fun x => by
    unfold rowMinor
    exact (((ContinuousLinearMap.proj (R := ℝ) _).analyticAt x).sub
      ((ContinuousLinearMap.proj (R := ℝ) _).analyticAt x)).mul
      (((ContinuousLinearMap.proj (R := ℝ) _).analyticAt x).sub
      ((ContinuousLinearMap.proj (R := ℝ) _).analyticAt x)) |>.sub
      ((((ContinuousLinearMap.proj (R := ℝ) _).analyticAt x).sub
      ((ContinuousLinearMap.proj (R := ℝ) _).analyticAt x)).mul
      (((ContinuousLinearMap.proj (R := ℝ) _).analyticAt x).sub
      ((ContinuousLinearMap.proj (R := ℝ) _).analyticAt x)))) (by
    refine ⟨fun ro => if ro=((0,0),0) ∨ ro=((0,1),1) then 1 else 0,?_⟩
    norm_num [rowMinor])
  exact h

def residual (α : ℝ) (p : Param) : V := fun r =>
  let w := p.1
  let φ := phi (w 0) (w 1) (w 2) 1 α
  wedge (uPoint w) (vPoint w)*φ p.2 r-numerator φ (uPoint w) (vPoint w) p.2 r

def triangleDet (p : Param) := wedge (uPoint p.1-p.2) (vPoint p.1-p.2)

def weights (p : Param) := solveTwo (uPoint p.1 0-p.2 0) (vPoint p.1 0-p.2 0)
  (uPoint p.1 1-p.2 1) (vPoint p.1 1-p.2 1) (-(p.2 0)) (-(p.2 1))

def channelMap (p : Param) : Chart := fun z =>
  if z.2=0 then (weights p).1*(1+linearInput (p.1 0) (p.1 1) (p.1 2) 1 (uPoint p.1) z.1.1 z.1.2)
  else (weights p).2*(1+linearInput (p.1 0) (p.1 1) (p.1 2) 1 (vPoint p.1) z.1.1 z.1.2)

def domain : Set Param := {p | p.1 ∈ pairDomain ∧ p.2 ∈ positiveDomain (p.1 0) (p.1 1) (p.1 2) ∧
  wedge (uPoint p.1) (vPoint p.1)≠0 ∧ wedge p.2 (vPoint p.1)≠0 ∧ triangleDet p≠0}

private theorem triangle_identities (u v w : V) (a b c : ℝ) (hc : c≠0)
    (hs : c+a+b=1) (h : ∀ r,c*w r+a*u r+b*v r=0) :
    c*wedge w v = -a*wedge u v ∧ c*wedge u w= -b*wedge u v ∧
      c*wedge (u-w) (v-w) = wedge u v := by
  have h₀ := h 0
  have h₁ := h 1
  have e : ∀ r, w r = -(a*u r+b*v r)/c := by
    intro r
    apply (eq_div_iff hc).2
    linear_combination h r
  simp only [wedge,Pi.sub_apply,e]
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  · field_simp
    linear_combination (u 0*v 1-u 1*v 0)*c*hs

private theorem triangle_weights (u v w : V) (a b c : ℝ)
    (hs : c+a+b=1) (hw : ∀ r,c*w r+a*u r+b*v r=0) (hd : wedge (u-w) (v-w)≠0) :
    solveTwo (u 0-w 0) (v 0-w 0) (u 1-w 1) (v 1-w 1) (-(w 0)) (-(w 1)) = (a,b) := by
  have e : (u 0-w 0)*(v 1-w 1)-(v 0-w 0)*(u 1-w 1) ≠ 0 := by
    simpa only [wedge,Pi.sub_apply,mul_comm (v 0-w 0) (u 1-w 1)] using hd
  apply solveTwo_eq e
  · linear_combination hw 0 - w 0*hs
  · linear_combination hw 1 - w 1*hs

set_option maxHeartbeats 800000 in
theorem represented_by_score_zeros (α : Set.Ioc (0:ℝ) 1)
    (x : Chart) (hx : valid x) (hp : ∀ r y,0<entry x r y) (hm : rowMinor x≠0)
    (p q : BIndex → ℝ) (hP : IsPMF p) (hQ : IsPMF q) (pp : ∀ a,0<p a) (pq : ∀ b,0<q b)
    (hcap : productObjective (channel x hx) α p q = weightedCapacity (channel x hx) α)
    (hb : ∀ s t : ℝ,0<s → 0<t → ∃ y, secondMoment (channel x hx) s t y ≠ 0)
    (hfail : ¬outputRankCondition (channel x hx) p q) :
    ∃ z ∈ domain, residual α z=0 ∧ channelMap z=x := by
  obtain ⟨s,hs,esp⟩ := parametrize hP pp
  obtain ⟨t,ht,etq⟩ := parametrize hQ pq
  subst p
  subst q
  let W := channel x hx
  obtain ⟨lam,hl⟩ := rank_failure_direction W hp s t hs ht (hb s t hs ht) hfail
  let u := point W s t (some 0)
  let v := point W s t (some 1)
  let w := point W s t none
  let a := mass W s t (some 0)
  let b := mass W s t (some 1)
  let c := mass W s t none
  let z : Param := (pack s t lam u v,w)
  have ueq : uPoint z.1=u := by funext n; fin_cases n <;> rfl
  have veq : vPoint z.1=v := by funext n; fin_cases n <;> rfl
  have pos y : positiveTable s t lam 1 (point W s t y) := fun i j =>
    (column_as_plane W hp s t lam hs ht hl y i j) ▸ div_pos (hp _ _) (mass_pos W hp hs ht _)
  have rwc (y : Option (Fin 2)) (i j) : W.transition (i,j) y =
      mass W s t y*(1+linearInput s t lam 1 (point W s t y) i j) := by
    rw [column_as_plane W hp s t lam hs ht hl,column]
    field_simp [(mass_pos W hp hs ht _).ne']
  have xa (i j) : x ((i,j),0)=a*(1+linearInput s t lam 1 u i j) := rwc (some 0) i j
  have xb (i j) : x ((i,j),1)=b*(1+linearInput s t lam 1 v i j) := rwc (some 1) i j
  have hdet : wedge u v≠0 := by
    intro hzero
    apply hm
    unfold rowMinor
    simp only [xa,xb,linearInput,one_mul]
    unfold wedge at hzero
    linear_combination a*b*((lam*score s 0+score t 0-(lam*score s 1+score t 0))*
      (score s 0*score t 1-score s 1*score t 0) -
      (lam*score s 0+score t 1-(lam*score s 1+score t 0))*
      (score s 0*score t 0-score s 1*score t 0))*hzero
  obtain ⟨hsum,h₀,h₁⟩ := barycenter W hp s t hs ht
  simp only [Fintype.sum_option,Fin.sum_univ_two] at hsum h₀ h₁
  have eqsum : c+a+b=1 := by change c+(a+b)=1 at hsum; linarith
  have hw (r : Fin 2) : c*w r+a*u r+b*v r=0 := by
    fin_cases r
    · change c*secondMoment W s t none+a*secondMoment W s t (some 0)+b*secondMoment W s t (some 1)=0
      linarith only [h₀]
    · change c*interactionMoment W s t none+a*interactionMoment W s t (some 0)+b*interactionMoment W s t (some 1)=0
      linarith only [h₁]
  have hc : c≠0 := (mass_pos W hp hs ht _).ne'
  obtain ⟨ha,hb',hd⟩ := triangle_identities u v w a b c hc eqsum hw
  have hwv : wedge w v≠0 := by intro e; rw [e,mul_zero] at ha; exact (mul_ne_zero (neg_ne_zero.mpr (mass_pos W hp hs ht _).ne') hdet) ha.symm
  have hd' : wedge (u-w) (v-w)≠0 := fun e => hdet (by rw [← hd,e,mul_zero])
  have wt : weights z = (a,b) := by
    unfold weights
    rw [ueq,veq]
    change solveTwo (u 0-w 0) (v 0-w 0) (u 1-w 1) (v 1-w 1) (-(w 0)) (-(w 1)) = (a,b)
    exact triangle_weights u v w a b c eqsum hw hd'
  refine ⟨z,?_,?_,?_⟩
  · change (0<s ∧ 0<t ∧ positiveTable s t lam 1 (uPoint z.1) ∧ positiveTable s t lam 1 (vPoint z.1)) ∧
      positiveTable s t lam 1 w ∧ wedge (uPoint z.1) (vPoint z.1) ≠ 0 ∧ wedge w (vPoint z.1) ≠ 0 ∧
      wedge (uPoint z.1-w) (vPoint z.1-w) ≠ 0
    rw [ueq,veq]
    exact ⟨⟨hs,ht,pos (some 0),pos (some 1)⟩,pos none,hdet,hwv,hd'⟩
  · funext r
    let φ := phi s t lam 1 α
    have e := score_stationarity W hp s t lam α hs ht hl hcap r
    simp only [Fintype.sum_option,Fin.sum_univ_two] at e
    change c*φ w r+(a*φ u r+b*φ v r)=0 at e
    change wedge (uPoint z.1) (vPoint z.1)*φ w r-
      (wedge w (vPoint z.1)*φ (uPoint z.1) r+wedge (uPoint z.1) w*φ (vPoint z.1) r)=0
    rw [ueq,veq]
    apply mul_left_cancel₀ hc
    linear_combination wedge u v*e - φ u r*ha - φ v r*hb'
  · funext ro
    obtain ⟨⟨i,j⟩,o⟩ := ro
    fin_cases o
    · change channelMap z ((i,j),0)=x ((i,j),0)
      simp only [channelMap,wt,ueq,ite_eq_left (show (0:Fin 2)=0 from rfl)]
      exact (xa i j).symm
    · change channelMap z ((i,j),1)=x ((i,j),1)
      simp only [channelMap,wt,veq,ite_eq_right (show (1:Fin 2)≠0 by decide)]
      exact (xb i j).symm

end
end DMMAC.Genericity.BinaryPlane

