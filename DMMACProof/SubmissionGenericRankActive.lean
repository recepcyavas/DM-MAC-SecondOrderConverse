import DMMACProof.SubmissionGenericRankUnused
import DMMACProof.SubmissionGenericRankRestrict

/-! The remaining channel rows add one independent conditional output row
for every unused input letter, after the optimizer on the support is fixed. -/
namespace DMMAC.Genericity
open InfoTheory MeasureTheory
open Finset hiding expect
open Classical
noncomputable section

private theorem stacked_signed_outputs {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
    [Nonempty A] [Nonempty B] [Nonempty Y] (W : Channel A B Y) (p u : A → ℝ) (q v : B → ℝ) (y : Y) :
    (stackedOutput W p q).transpose.mulVecLin (Sum.elim u v) y =
      ∑ a, ∑ b, (u a*q b+p a*v b)*W.transition (a,b) y := by
  rw [stackedOutput_apply]
  unfold outputGivenFirst outputGivenSecond outDist
  simp only [mul_sum,add_mul,sum_add_distrib]
  rw [sum_comm (f := fun b a => v b*(p a*W.transition (a,b) y))]
  simp only [mul_assoc,mul_left_comm]

private theorem restrict_rect_sum {A B : Type*} [Fintype A] [Fintype B] (S : Finset A) (T : Finset B)
    (f : A × B → ℝ) (h : ∀ r : UnusedRows S T, f r.1=0) :
    ∑ a : S, ∑ b : T, f (a.1,b.1) = ∑ r, f r := by
  rw [Fintype.sum_prod_type]
  have he (a : S) : ∑ b : T, f (a.1,b.1) = ∑ b, f (a.1,b) :=
    sum_supported T (fun b => f (a.1,b)) (fun b hb => h ⟨(a.1,b),fun he => hb he.2⟩)
  simp_rw [he]
  exact sum_supported S (fun a => ∑ b, f (a,b)) (fun a ha => sum_eq_zero fun b _ =>
    h ⟨(a,b),fun he => ha he.1⟩)

variable {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]

def originalMarginalCoords (S : Finset (Option I)) (T : Finset (Option J)) (g : ProbPairs S T) :
    MarginalCoords I J :=
  Sum.elim (fun i => zeroExtend S g.1.1 (some i)) (fun j => zeroExtend T g.1.2 (some j))

theorem complete_if_unused (S : Finset (Option I)) (T : Finset (Option J))
    [Nonempty S] [Nonempty T] (x : Coordinates (Option I) (Option J) O) (hx : valid x)
    (g : ProbPairs S T) (m := originalMarginalCoords S T g)
    (hm : m = originalMarginalCoords S T g := by rfl)
    (hr : outputRankCondition (restrictMAC (channel x hx) S T) g.1.1 g.1.2)
    (hunused : ∀ (k : I ⊕ J) (d : {l : I ⊕ J // l≠k} → ℝ),
      (∀ o, ∑ r, jointTangent m (normalizedDirection k d) r*x (r,o)=0) →
      ∀ r : UnusedRows S T, jointTangent m (normalizedDirection k d) r.1=0) :
    outputRankCondition (channel x hx) (zeroExtend S g.1.1) (zeroExtend T g.1.2) := by
  let p := zeroExtend S g.1.1
  let q := zeroExtend T g.1.2
  have hp := zeroExtend_pmf S g.2.1
  have hq := zeroExtend_pmf T g.2.2
  have hL : leftMarginal 1 m = p := by
    rw [hm]; exact fill_from_total 1 p hp.sum_eq_one
  have hR : rightMarginal 1 m = q := by
    rw [hm]; exact fill_from_total 1 q hq.sum_eq_one
  change outputRankCondition (channel x hx) p q
  rw [← hL,← hR]
  by_contra hbad
  obtain ⟨k,d,hz⟩ := normalized_null_of_rank_failure x hx m (hL ▸ hp) (hR ▸ hq) hbad
  let v := normalizedDirection k d
  let U := leftMarginal 0 v
  let V := rightMarginal 0 v
  have hh := hunused k d (fun o => hz (some o))
  have hcoeff (r : Option I × Option J) : jointTangent m v r = U r.1*q r.2+p r.1*V r.2 := by
    simp only [jointTangent,hL,hR,U,V]
  obtain ⟨a,_,ha⟩ := (sum_pos_iff_of_nonneg (fun i (_ : i ∈ univ) => g.2.1.nonneg i)).mp
    (show 0 < ∑ i, g.1.1 i by rw [g.2.1.sum_eq_one]; norm_num)
  obtain ⟨b,_,hb⟩ := (sum_pos_iff_of_nonneg (fun j (_ : j ∈ univ) => g.2.2.nonneg j)).mp
    (show 0 < ∑ j, g.1.2 j by rw [g.2.2.sum_eq_one]; norm_num)
  have hU (i : Option I) (hi : i ∉ S) : U i=0 := by
    have he := hh ⟨(i,b.1),fun e => hi e.1⟩
    change jointTangent m v (i,b.1)=0 at he
    rw [hcoeff] at he
    simpa [p,q,zeroExtend,hi,b.property,hb.ne'] using he
  have hV (j : Option J) (hj : j ∉ T) : V j=0 := by
    have he := hh ⟨(a.1,j),fun e => hj e.2⟩
    change jointTangent m v (a.1,j)=0 at he
    rw [hcoeff] at he
    simpa [p,q,zeroExtend,hj,a.property,ha.ne'] using he
  let W := restrictMAC (channel x hx) S T
  have ht : (stackedOutput W g.1.1 g.1.2).transpose.mulVecLin
      (Sum.elim (fun a : S => U a.1) (fun b : T => V b.1))=0 := by
    funext y
    rw [stacked_signed_outputs]
    have e := restrict_rect_sum S T (fun r => jointTangent m v r*entry x r y)
      (fun r => by rw [show jointTangent m v r.1=0 from hh r,zero_mul])
    rw [hz y] at e
    have hps (i : S) : p i.1=g.1.1 i := by simp [p,zeroExtend]
    have hqs (j : T) : q j.1=g.1.2 j := by simp [q,zeroExtend]
    simpa only [hcoeff,hps,hqs,W,restrictMAC,channel,Pi.zero_apply] using e
  obtain ⟨hrU,hrV⟩ := outputRank_tangent_injective W g.2.1 hr (fun a : S => U a.1)
    (fun b : T => V b.1) ((sum_supported S U hU).trans (fillMarginal_mass 0 _)) ht
  have allU (i : Option I) : U i=0 := by
    by_cases hi : i∈S
    · exact congrFun hrU ⟨i,hi⟩
    · exact hU i hi
  have allV (j : Option J) : V j=0 := by
    by_cases hj : j∈T
    · exact congrFun hrV ⟨j,hj⟩
    · exact hV j hj
  have hv (i : I ⊕ J) : v i=0 := by
    cases i with
    | inl i => exact allU (some i)
    | inr j => exact allV (some j)
  simpa [v,normalizedDirection] using hv k

end
end DMMAC.Genericity
