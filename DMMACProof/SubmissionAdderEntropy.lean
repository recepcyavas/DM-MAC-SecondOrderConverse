import DMMACProof.AdderExampleInformation
import DMMACProof.Pentagon
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The binary-noise adder of Proposition 5 for an arbitrary Bernoulli noise law. -/
namespace DMMAC
open InfoTheory Real Matrix Set
noncomputable section

/-- Conditional output distribution for each of the three input sums. -/
def bernoulliAdderRows (e : Ioo (0 : ℝ) 1) : Fin 3 → Fin 4 → ℝ :=
  ![![1-e.1,e.1,0,0], ![0,1-e.1,e.1,0], ![0,0,1-e.1,e.1]]

theorem bernoulliAdderRows_channel (e : Ioo (0 : ℝ) 1) : IsChannel (bernoulliAdderRows e) := by
  intro i
  have h := e.2.1.le
  have h' := sub_nonneg.mpr e.2.2.le
  constructor
  · intro y
    fin_cases i <;> fin_cases y <;> simp [bernoulliAdderRows,h,h']
  · fin_cases i <;> simp [bernoulliAdderRows,Fin.sum_univ_four]

def bernoulliAdder (e : Ioo (0 : ℝ) 1) := adderMAC _ (bernoulliAdderRows_channel e)

theorem bernoulliAdderRows_rank (e : Ioo (0 : ℝ) 1) : AdderRowRank (bernoulliAdderRows e) := by
  apply (Matrix.mulVec_surjective_iff_rank_eq_card (M := bernoulliAdderRows e)).mp
  intro f
  let z := f 2/(1-e.1)
  let y := (f 1-e.1*z)/(1-e.1)
  let x := (f 0-e.1*y)/(1-e.1)
  have h : 1-e.1 ≠ 0 := (sub_pos.mpr e.2.2).ne'
  refine ⟨![x,y,z,0], ?_⟩
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,bernoulliAdderRows,x,y,z] <;>
    field_simp <;> ring

/-- Distribution of the sum of three independent Bernoulli variables of
parameters a, b and e. Conditioning on the second bit gives a mixture of
two translates of the sum of the first bit and the noise. -/
def threeBitLaw (a b e : ℝ) : Fin 4 → ℝ :=
  ![(1-b)*((1-a)*(1-e)),
    (1-b)*(a*(1-e)+(1-a)*e)+b*((1-a)*(1-e)),
    (1-b)*(a*e)+b*(a*(1-e)+(1-a)*e),
    b*(a*e)]

def threeBitEntropy (a b e : ℝ) := entropy (threeBitLaw a b e)

theorem threeBitEntropy_swap (a b e : ℝ) : threeBitEntropy a b e = threeBitEntropy b a e := by
  apply congrArg entropy
  funext i
  fin_cases i <;> simp [threeBitLaw] <;> ring

theorem threeBitEntropy_endpoints (a e : ℝ) : threeBitEntropy a 1 e = threeBitEntropy a 0 e := by
  simp [threeBitEntropy,entropy_eq_sum_negMulLog,Fin.sum_univ_four,threeBitLaw,add_assoc]

theorem threeBitEntropy_middle (a e : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1) :
    threeBitEntropy a 0 e < threeBitEntropy a (1/2) e := by
  let p := threeBitLaw a 0 e
  let q := threeBitLaw a 1 e
  have ha' := sub_nonneg.mpr ha.2
  have he' := sub_nonneg.mpr he.2
  have ha0 := ha.1
  have he0 := he.1
  have hp (i : Fin 4) : 0 ≤ p i := by
    fin_cases i <;> simp [p,threeBitLaw] <;> positivity
  have hq (i : Fin 4) : 0 ≤ q i := by
    fin_cases i <;> simp [q,threeBitLaw] <;> positivity
  have hne : ∃ i, p i ≠ q i := by
    by_contra! hh
    have h0 := hh 0
    have h1 := hh 1
    have h2 := hh 2
    dsimp [p,q,threeBitLaw] at h0 h1 h2
    nlinarith only [h0,h1,h2]
  have hm (i : Fin 4) : threeBitLaw a (1/2) e i = (1/2)*p i + (1/2)*q i := by
    fin_cases i <;> dsimp [p,q,threeBitLaw] <;> ring
  have hw : (1/2:ℝ)+(1/2) = 1 := by norm_num
  have hle (i : Fin 4) : 1/2*negMulLog (p i)+1/2*negMulLog (q i) ≤
      negMulLog (threeBitLaw a (1/2) e i) := by
    rw [hm]
    exact concaveOn_negMulLog.2 (hp i) (hq i) (by norm_num) (by norm_num) hw
  obtain ⟨i,hi⟩ := hne
  have hlt : 1/2*negMulLog (p i)+1/2*negMulLog (q i) <
      negMulLog (threeBitLaw a (1/2) e i) := by
    rw [hm]
    exact strictConcaveOn_negMulLog.2 (hp i) (hq i) hi (by norm_num) (by norm_num) hw
  have h := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j) ⟨i,Finset.mem_univ _,hlt⟩
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← entropy_eq_sum_negMulLog,← entropy_eq_sum_negMulLog,← entropy_eq_sum_negMulLog] at h
  change (1/2)*threeBitEntropy a 0 e + (1/2)*threeBitEntropy a 1 e < threeBitEntropy a (1/2) e at h
  rw [threeBitEntropy_endpoints] at h
  linarith

private theorem binary_false {p : Bool → ℝ} (hp : IsPMF p) : p false = 1-p true := by
  have h := hp.sum_eq_one
  rw [Fintype.sum_bool] at h
  linarith

private theorem rowEntropy (e : Ioo (0 : ℝ) 1) (x : Bool × Bool) :
    entropy ((bernoulliAdder e).transition x) = binEntropy e.1 := by
  obtain ⟨a,b⟩ := x
  rw [entropy_eq_sum_negMulLog,Fin.sum_univ_four,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  cases a <;> cases b <;> simp [bernoulliAdder,binarySum,bernoulliAdderRows] <;> ring

theorem bernoulliAdder_objective (e : Ioo (0 : ℝ) 1) (α : ℝ)
    {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    productObjective (bernoulliAdder e) α p q =
      (1-α)*threeBitEntropy (p true) 0 e.1 + α*threeBitEntropy (p true) (q true) e.1 -
      binEntropy e.1 := by
  have hsum : outputLaw (bernoulliAdder e) p q = threeBitLaw (p true) (q true) e.1 := by
    funext y
    fin_cases y <;> simp [outputLaw_eq_sum,bernoulliAdder,bernoulliAdderRows,binarySum,
      threeBitLaw,binary_false hp,binary_false hq] <;> ring
  have hcond (b : Bool) : outDist p (fun a => (bernoulliAdder e).transition (a,b)) =
      threeBitLaw (p true) (if b then 1 else 0) e.1 := by
    funext y
    cases b <;> fin_cases y <;> simp [outDist,bernoulliAdder,bernoulliAdderRows,binarySum,
      threeBitLaw,binary_false hp]
  have hI (b : Bool) : mutualInfoOf p (fun a => (bernoulliAdder e).transition (a,b)) =
      threeBitEntropy (p true) 0 e.1 - binEntropy e.1 := by
    rw [mutualInfoOf_eq hp (fun a => (bernoulliAdder e).stochastic (a,b)),hcond]
    simp_rw [rowEntropy]
    rw [← Finset.sum_mul,hp.sum_eq_one,one_mul]
    cases b
    · rfl
    · exact congrArg (· - binEntropy e.1) (threeBitEntropy_endpoints _ _)
  rw [productObjective,macInfo₁_eq_sum hp hq (bernoulliAdder e).stochastic]
  simp_rw [hI]
  rw [← Finset.sum_mul,hq.sum_eq_one,one_mul]
  change _ + α * mutualInfoOf (prodDist p q) (bernoulliAdder e).transition = _
  rw [mutualInfoOf_eq (hp.prodDist hq) (bernoulliAdder e).stochastic]
  change _ + α * (entropy (outputLaw (bernoulliAdder e) p q) - _) = _
  rw [hsum]
  simp_rw [rowEntropy]
  rw [← Finset.sum_mul,(hp.prodDist hq).sum_eq_one,one_mul]
  unfold threeBitEntropy
  ring

end
end DMMAC

