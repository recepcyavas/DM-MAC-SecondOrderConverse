import DMMACProof.SubmissionAdderEntropy
import DMMACProof.SubmissionAdderUniqueness
import DMMACProof.OptimalFace
import InfoTheoryLib.Statistics.Bernoulli

/-! Existence, interiority and uniqueness for every binary-noise parameter
in Proposition 5. The sole additional literature input is the published
concavity of the entropy of sums of independent Bernoulli random variables. -/
namespace DMMAC
open InfoTheory Set Real Filter Topology
noncomputable section

abbrev adderParameterSquare : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

/-- Hillion and Johnson, “A proof of the Shepp–Olkin entropy concavity
conjecture,” Bernoulli 23 (2017), Thm. 1.2, doi:10.3150/16-BEJ860,
arXiv:1503.01570. This is the n=3 case on the affine slice where the
third parameter is fixed. The four probabilities are defined in
`threeBitLaw` by conditioning on the second Bernoulli bit. -/
axiom Literature.hillionJohnsonThree (e : ℝ) (he : e ∈ Icc (0:ℝ) 1) :
    ConcaveOn ℝ adderParameterSquare (fun x => threeBitEntropy x.1 x.2 e)

private def F (e α : ℝ) (x : ℝ × ℝ) :=
  (1-α)*threeBitEntropy x.1 0 e + α*threeBitEntropy x.1 x.2 e - binEntropy e

private theorem concave_F (e : Ioo (0:ℝ) 1) (α : Ioc (0:ℝ) 1) :
    ConcaveOn ℝ adderParameterSquare (F e.1 α.1) := by
  have h := Literature.hillionJohnsonThree e.1 ⟨e.2.1.le,e.2.2.le⟩
  refine ⟨h.1,?_⟩
  intro x hx y hy a b ha hb hab
  have hsum := h.2 hx hy ha hb hab
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hfirst := h.2 (x := (x.1,0)) (y := (y.1,0)) ⟨hx.1,h0⟩ ⟨hy.1,h0⟩ ha hb hab
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_zero,add_zero]
    at hfirst hsum
  change a*F e.1 α.1 x + b*F e.1 α.1 y ≤ _
  simp only [F,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  have hfirst' := mul_le_mul_of_nonneg_left hfirst (sub_nonneg.mpr α.2.2)
  have hsum' := mul_le_mul_of_nonneg_left hsum α.2.1.le
  linear_combination hfirst' + hsum' - binEntropy e.1 * hab

private theorem interior_of_max (e : Ioo (0:ℝ) 1) (α : Ioc (0:ℝ) 1) (x : ℝ × ℝ)
    (hx : x ∈ adderParameterSquare) (hmax : IsMaxOn (F e.1 α.1) adderParameterSquare x) :
    x ∈ interior adderParameterSquare := by
  rw [show adderParameterSquare = Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 from rfl,
    interior_prod_eq,interior_Icc]
  obtain ⟨a,b⟩ := x
  obtain ⟨ha,hb⟩ := hx
  have he : e.1 ∈ Icc (0:ℝ) 1 := ⟨e.2.1.le,e.2.2.le⟩
  have hm : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hbound {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1)
      (hend : v = 0 ∨ v = 1) : threeBitEntropy u v e.1 < threeBitEntropy u (1/2) e.1 := by
    rcases hend with rfl | rfl
    · exact threeBitEntropy_middle _ _ hu he
    · rw [threeBitEntropy_endpoints]
      exact threeBitEntropy_middle _ _ hu he
  have haux {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (h : v ≠ 0 ∧ v ≠ 1) : v ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hv.1 h.1.symm,lt_of_le_of_ne hv.2 h.2⟩
  constructor
  · apply haux ha
    by_contra! hh
    have hend : a = 0 ∨ a = 1 := by tauto
    have hs := hbound hb ha hend
    have hf := hbound h0 ha hend
    rw [threeBitEntropy_swap b a,threeBitEntropy_swap b (1/2)] at hs
    rw [threeBitEntropy_swap 0 a,threeBitEntropy_swap 0 (1/2)] at hf
    have h := isMaxOn_iff.mp hmax ((1/2),b) ⟨hm,hb⟩
    exact (sub_lt_sub_right (add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left hf.le (sub_nonneg.mpr α.2.2))
      (mul_lt_mul_of_pos_left hs α.2.1)) (binEntropy e.1)).not_ge h
  · apply haux hb
    by_contra! hh
    have hend : b = 0 ∨ b = 1 := by tauto
    have hs := hbound ha hb hend
    have h := isMaxOn_iff.mp hmax (a,(1/2)) ⟨ha,hm⟩
    change (1-α.1)*threeBitEntropy a 0 e.1 + α.1*threeBitEntropy a (1/2) e.1 - binEntropy e.1 ≤
      (1-α.1)*threeBitEntropy a 0 e.1 + α.1*threeBitEntropy a b e.1 - binEntropy e.1 at h
    linarith only [h,mul_lt_mul_of_pos_left hs α.2.1]

private theorem continuous_F (e α : ℝ) : Continuous (F e α) := by
  unfold F
  have h (b : (ℝ × ℝ) → ℝ) (hb : Continuous b) :
      Continuous (fun x : ℝ × ℝ => threeBitEntropy x.1 (b x) e) := by
    apply continuous_entropy.comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [threeBitLaw] <;> fun_prop
  exact ((continuous_const.mul (h _ continuous_const)).add
    (continuous_const.mul (h _ continuous_snd))).sub continuous_const

@[local fun_prop] private theorem analytical_term {f : ℝ → ℝ} {t : ℝ} (hf : AnalyticAt ℝ f t) (h : 0 < f t) :
    AnalyticAt ℝ (fun s => negMulLog (f s)) t := hf.neg.mul (hf.log h)

private theorem analytic_F (e : Ioo (0:ℝ) 1) (α : ℝ) (x y : ℝ × ℝ)
    (hy : y ∈ interior adderParameterSquare) :
    AnalyticAt ℝ (fun t : ℝ => F e.1 α ((1-t) • x + t • y)) 1 := by
  rw [show adderParameterSquare = Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 from rfl,
    interior_prod_eq,interior_Icc] at hy
  have ha : 0 < y.1 := hy.1.1
  have ha' : 0 < 1-y.1 := sub_pos.mpr hy.1.2
  have hb : 0 < y.2 := hy.2.1
  have hb' : 0 < 1-y.2 := sub_pos.mpr hy.2.2
  have he := e.2.1
  have he' := sub_pos.mpr e.2.2
  simp only [F,threeBitEntropy,entropy_eq_sum_negMulLog,Fin.sum_univ_four,threeBitLaw,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,zero_mul,one_mul,sub_zero,add_zero,negMulLog_zero]
  fun_prop (disch := (simp only [sub_self,zero_mul,one_mul,zero_add]; positivity))

private theorem pmf_eq_of_true_eq {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (he : p true = q true) : p = q := by
  have h1 := hp.sum_eq_one
  have h2 := hq.sum_eq_one
  rw [Fintype.sum_bool] at h1 h2
  funext b
  cases b <;> linarith

/-- The optimizer claimed in the second example of Proposition 5. Both
input laws are allowed to depend on the noise and on the weight. -/
theorem bernoulliAdder_unique_optimizer (e : Ioo (0:ℝ) 1) (α : Ioc (0:ℝ) 1) :
    ∃ p q, IsUniqueProductMaximizer (bernoulliAdder e) α p q ∧ FullSupport p ∧ FullSupport q := by
  obtain ⟨p,q,hp,hq,hcap⟩ := (weightedCapacity_isGreatest_product (bernoulliAdder e) α).1
  let x := (p true,q true)
  have hparam {r : Bool → ℝ} (hr : IsPMF r) : r true ∈ Icc (0:ℝ) 1 :=
    ⟨hr.nonneg _,hr.le_one _⟩
  have hx : x ∈ adderParameterSquare := ⟨hparam hp,hparam hq⟩
  have hFx : F e.1 α.1 x = weightedCapacity (bernoulliAdder e) α :=
    (bernoulliAdder_objective e α.1 hp hq).symm.trans hcap
  have hmax : IsMaxOn (F e.1 α.1) adderParameterSquare x := by
    apply isMaxOn_iff.mpr
    intro y hy
    rw [hFx]
    exact (bernoulliAdder_objective e α.1 (bernoulliPMF_isPMF hy.1.1 hy.1.2)
      (bernoulliPMF_isPMF hy.2.1 hy.2.2)).symm.le.trans
        (productObjective_le_weightedCapacity (bernoulliAdder e) α
          (bernoulliPMF_isPMF hy.1.1 hy.1.2) (bernoulliPMF_isPMF hy.2.1 hy.2.2))
  have hInt := interior_of_max e α x hx hmax
  rw [show adderParameterSquare = Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 from rfl,
    interior_prod_eq,interior_Icc] at hInt
  have hfs {r : Bool → ℝ} (hr : IsPMF r) (hi : r true ∈ Ioo (0:ℝ) 1) : FullSupport r := by
    have h := hr.sum_eq_one
    rw [Fintype.sum_bool] at h
    intro b
    cases b
    · linarith only [h,hi.2]
    · exact hi.1
  refine ⟨p,q,⟨hp,hq,hcap,?_⟩,hfs hp hInt.1,hfs hq hInt.2⟩
  intro r s hr hs hrcap
  have hEq : F e.1 α.1 (r true,s true) = F e.1 α.1 x :=
    (bernoulliAdder_objective e α.1 hr hs).symm.trans (hrcap.trans hFx.symm)
  have h := unique_max_of_analytic_chords (isCompact_Icc.prod isCompact_Icc)
    (concave_F e α) (continuous_F _ _) (interior_of_max e α)
    (fun a _ b hbi => analytic_F e α.1 a b hbi) hx ⟨hparam hr,hparam hs⟩ hmax hEq
  exact ⟨pmf_eq_of_true_eq hr hp (congrArg Prod.fst h),
    pmf_eq_of_true_eq hs hq (congrArg Prod.snd h)⟩

end
end DMMAC

