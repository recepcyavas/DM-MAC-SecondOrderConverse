import DMMACProof.SubmissionGenericRankIncidence
import DMMACProof.SubmissionGenericGeometry
import Mathlib.MeasureTheory.Function.Jacobian
import DMMACProof.SubmissionGenericUniqueTies

/-! Differential of the concurrent-line system for the one-use stationary
rank argument. The channel and the interior first-user probabilities are
parametrized by unrestricted log odds. -/
namespace DMMAC.Genericity
open InfoTheory Real
open Finset hiding expect
open Classical
noncomputable section

variable {I B O : Type*} [Fintype I] [Fintype B] [Fintype O]

private theorem invOdds_denom (l : O → ℝ) : 0 < 1+∑ o, exp (l o) :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun o _ => (exp_pos (l o)).le)

theorem inverseOdds_pos (l : O → ℝ) (y : Option O) : 0 < inverseOdds l y := by
  cases y <;> simp [inverseOdds,invOdds_denom,exp_pos]

theorem inverseOdds_pmf (l : O → ℝ) : IsPMF (inverseOdds l) := by
  refine ⟨fun y => (inverseOdds_pos l y).le,?_⟩
  rw [Fintype.sum_option]
  simp only [inverseOdds,← sum_div,← add_div,div_self (invOdds_denom _).ne']

private def extendScore (h : O → ℝ) : Option O → ℝ := Option.elim' 0 h

private theorem inverseOdds_tilt (l h : O → ℝ) (t : ℝ) (y : Option O) :
    inverseOdds (fun o => l o+t*h o) y = tiltRow (inverseOdds l) (extendScore h) t y := by
  let Z := 1+∑ o, exp (l o)
  let Z' := 1+∑ o, exp (l o+t*h o)
  have hz : Z ≠ 0 := (invOdds_denom l).ne'
  have hz' : Z' ≠ 0 := (invOdds_denom (fun o => l o+t*h o)).ne'
  have he : expect (inverseOdds l) (fun y => exp (t*extendScore h y)) = Z'/Z := by
    simp only [expect,Fintype.sum_option,inverseOdds,extendScore,Option.elim',mul_zero,exp_zero,one_mul]
    dsimp [Z',Z]
    simp only [exp_add,div_mul_eq_mul_div,← sum_div,← add_div,mul_comm (exp (t*_))]
  rw [tiltRow,he]
  cases y with
  | none =>
    change 1/Z' = (1/Z)*exp (t*0)/(Z'/Z)
    simp only [mul_zero,exp_zero,mul_one]
    field_simp
  | some k =>
    change exp (l k+t*h k)/Z' = exp (l k)/Z*exp (t*h k)/(Z'/Z)
    rw [exp_add]
    field_simp

abbrev LineChannel (I B O : Type*) := ((Option I × B) × O) → ℝ
abbrev LineExtra (I B O : Type*) := (I ⊕ B ⊕ O) → ℝ

private def rowLogits (x : LineChannel I B O) (i : Option I) (j : B) (k : O) := x ((i,j),k)
private def firstLaw (u : LineExtra I B O) := inverseOdds (fun i => u (.inl i))
private def colLaw (x : LineChannel I B O) (j : B) (i : Option I) :=
  inverseOdds (rowLogits x i j)
private def outputCol (x : LineChannel I B O) (u : LineExtra I B O) (j : B) :=
  mixRow (firstLaw u) (colLaw x j)

omit [Fintype B] in
private theorem outputCol_pos (x : LineChannel I B O) (u : LineExtra I B O) (j : B) (y : Option O) :
    0 < outputCol x u j y := by
  exact sum_pos (fun i _ => mul_pos (inverseOdds_pos _ _) (inverseOdds_pos _ _)) univ_nonempty

/-- Residual in the column-line incidence equation. -/
def lineResidual (i₀ i₁ : Option I) (α : ℝ)
    (z : LineChannel I B O × LineExtra I B O) (k : B × O) : ℝ :=
  z.1 ((i₀,k.1),k.2) - (1-α)*(log (outputCol z.1 z.2 k.1 (some k.2)) -
    log (outputCol z.1 z.2 k.1 none)) +
    z.2 (.inr (.inl k.1))*(z.1 ((i₁,k.1),k.2)-z.1 ((i₀,k.1),k.2)) - z.2 (.inr (.inr k.2))

def shiftColumns (z : LineChannel I B O × LineExtra I B O) (d : B × O → ℝ) :
    LineChannel I B O × LineExtra I B O :=
  (fun a => z.1 a + d (a.1.2,a.2),z.2)

theorem diff_shift (z : LineChannel I B O × LineExtra I B O) :
    Differentiable ℝ (shiftColumns z) := by
  unfold shiftColumns
  fun_prop

omit [Fintype I] [Fintype B] [Fintype O] in
theorem hsZero (z : LineChannel I B O × LineExtra I B O) : shiftColumns z 0 = z := by
  simp [shiftColumns]

private theorem contDiff_inverseOdds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → O → ℝ) (hf : ∀ o, ContDiff ℝ 1 (fun x => f x o)) (y : Option O) :
    ContDiff ℝ 1 (fun x => inverseOdds (f x) y) := by
  have hZ : ContDiff ℝ 1 (fun x => 1+∑ o, exp (f x o)) := by fun_prop
  cases y
  · exact contDiff_const.div hZ fun x => (invOdds_denom _).ne'
  · exact (Real.contDiff_exp.comp (hf _)).div hZ fun x => (invOdds_denom _).ne'

theorem lineResidual_contDiff (i₀ i₁ : Option I) (α : ℝ) :
    ContDiff ℝ 1 (lineResidual (B := B) (O := O) i₀ i₁ α) := by
  apply contDiff_pi.mpr
  intro k
  have hO (y : Option O) : ContDiff ℝ 1 (fun z : LineChannel I B O × LineExtra I B O =>
      outputCol z.1 z.2 k.1 y) := by
    apply ContDiff.sum
    intro i _
    apply ContDiff.mul
    · apply contDiff_inverseOdds
      intro i
      fun_prop
    · apply contDiff_inverseOdds
      intro o
      dsimp [rowLogits]
      fun_prop
  have hl (y : Option O) : ContDiff ℝ 1 (fun z : LineChannel I B O × LineExtra I B O =>
      log (outputCol z.1 z.2 k.1 y)) := (hO y).log fun z => (outputCol_pos _ _ _ _).ne'
  unfold lineResidual
  fun_prop

omit [Fintype B] in
private theorem shift_derivative (i₀ i₁ : Option I) (α : ℝ)
    (z : LineChannel I B O × LineExtra I B O) (d : B × O → ℝ) (k : B × O) :
    deriv (fun t : ℝ => lineResidual i₀ i₁ α (shiftColumns z (t • d)) k) 0 =
    deriv (translatedOffset (firstLaw z.2) (colLaw z.1 k.1) α
      (extendScore (fun o => d (k.1,o))) none (some k.2)) 0 := by
  let j := k.1
  let o := k.2
  let h := extendScore (fun a => d (j,a))
  let p := firstLaw z.2
  let w := colLaw z.1 j
  have hw (t : ℝ) (a : Option I) (y : Option O) :
      colLaw (shiftColumns z (t • d)).1 j a y = tiltRow (w a) h t y :=
    inverseOdds_tilt _ _ _ _
  let c := z.1 ((i₀,j),o)+z.2 (.inr (.inl j))*(z.1 ((i₁,j),o)-z.1 ((i₀,j),o))-z.2 (.inr (.inr o))
  have he : (fun t : ℝ => lineResidual i₀ i₁ α (shiftColumns z (t • d)) k) =
      fun t => translatedOffset p w α h none (some o) t + c := by
    funext t
    have hcol (y : Option O) : outputCol (shiftColumns z (t • d)).1 (shiftColumns z (t • d)).2 k.1 y =
        mixRow p (fun i => tiltRow (w i) h t) y := by
      apply sum_congr rfl
      intro i _
      exact congrArg (fun a : ℝ => p i*a) (hw t i y)
    simp only [lineResidual,translatedOffset,hcol]
    dsimp only [c,shiftColumns,Pi.smul_apply,smul_eq_mul,h,extendScore,Option.elim',j,o]
    ring
  rw [he]
  exact deriv_add_const _

/-- Common translations in the b columns suffice to prescribe every
first-order change of the line residual. -/
theorem lineResidual_shift_surjective (i₀ i₁ : Option I) (α : ℝ) (ha : 0 < α)
    (z : LineChannel I B O × LineExtra I B O) :
    Function.Surjective (fderiv ℝ (lineResidual i₀ i₁ α ∘ shiftColumns z) 0) := by
  let F := lineResidual (B := B) (O := O) i₀ i₁ α
  let g := shiftColumns z
  let H := F ∘ g
  have hF := (lineResidual_contDiff (B := B) (O := O) i₀ i₁ α).differentiable (by norm_num)
  have hg := diff_shift z
  have hH : Differentiable ℝ H := hF.comp hg
  have hker : Function.Injective (fderiv ℝ H 0) := by
    apply (injective_iff_map_eq_zero (fderiv ℝ H 0)).mpr
    intro d hd
    have hl : HasDerivAt (fun t : ℝ => t • d) d 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const d
    have hH' := (hH 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    rw [hd] at hH'
    have hcoord (k : B × O) := ((ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 hH').deriv
    funext k
    have hz := translatedOffset_deriv_kernel (firstLaw z.2) (colLaw z.1 k.1)
      (inverseOdds_pmf _) (fun i => inverseOdds_pmf _) (outputCol_pos z.1 z.2 k.1) ha
      (extendScore fun o => d (k.1,o)) none rfl (by
        intro y
        cases y with
        | none =>
          unfold translatedOffset
          simp [extendScore,Option.elim']
        | some o =>
          rw [← shift_derivative i₀ i₁ α z d (k.1,o)]
          exact hcoord (k.1,o))
    exact congrFun hz (some k.2)
  exact (LinearMap.injective_iff_surjective (f := (fderiv ℝ H 0).toLinearMap)).mp hker

theorem lineResidual_submersion (i₀ i₁ : Option I) (α : ℝ) (ha : 0 < α)
    (z : LineChannel I B O × LineExtra I B O) :
    Function.Surjective (fderiv ℝ (lineResidual i₀ i₁ α) z) := by
  let F := lineResidual (B := B) (O := O) i₀ i₁ α
  let g := shiftColumns z
  let H := F ∘ g
  have hF := (lineResidual_contDiff (B := B) (O := O) i₀ i₁ α).differentiable (by norm_num)
  have hg := diff_shift z
  have hsur := lineResidual_shift_surjective i₀ i₁ α ha z
  intro v
  obtain ⟨d,hd⟩ := hsur v
  refine ⟨fderiv ℝ g 0 d,?_⟩
  have he := fderiv_comp 0 (hF (g 0)) (hg 0)
  change fderiv ℝ H 0 = _ at he
  rw [he] at hd
  simpa only [ContinuousLinearMap.comp_apply,g,hsZero,F] using hd

/-- Independent column-line coincidence is excluded even after allowing the
first marginal, the b line positions, and the common offset to vary. The
conclusion lives in the original free row-probability coordinates. -/
def probabilityCoordinates (x : LineChannel I B O) : LineChannel I B O :=
  fun z => inverseOdds (rowLogits x z.1.1 z.1.2) (some z.2)

theorem diff_probabilityCoordinates : Differentiable ℝ (probabilityCoordinates (I := I) (B := B) (O := O)) := by
  apply differentiable_pi.mpr
  intro k
  exact (contDiff_inverseOdds (fun x => rowLogits x k.1.1 k.1.2)
    (fun o => by dsimp [rowLogits]; fun_prop) (some k.2)).differentiable (by norm_num)

theorem line_incidence_probability_null (i₀ i₁ : Option I) (α : ℝ) (ha : 0 < α)
    (hsize : Fintype.card I + Fintype.card B + Fintype.card O < Fintype.card B*Fintype.card O) :
    MeasureTheory.volume (probabilityCoordinates '' {x : LineChannel I B O |
      ∃ u : LineExtra I B O, lineResidual i₀ i₁ α (x,u) = 0}) = 0 := by
  let F := lineResidual (B := B) (O := O) i₀ i₁ α
  have hd : Module.finrank ℝ (LineExtra I B O) < Module.finrank ℝ (B × O → ℝ) := by
    simpa [LineExtra,Fintype.card_sum,Fintype.card_prod,add_assoc] using hsize
  have h := project_regular_zero_null Set.univ F isOpen_univ
    (lineResidual_contDiff i₀ i₁ α).contDiffOn
    (fun z _ _ => lineResidual_submersion i₀ i₁ α ha z) hd
  have hset : Prod.fst '' {z | z ∈ Set.univ ∧ F z = 0} =
      {x : LineChannel I B O | ∃ u : LineExtra I B O, F (x,u) = 0} := by
    ext x
    constructor
    · rintro ⟨⟨x,u⟩,⟨_,he⟩,rfl⟩
      exact ⟨u,he⟩
    · rintro ⟨u,he⟩
      exact ⟨(x,u),⟨Set.mem_univ _,he⟩,rfl⟩
  rw [hset] at h
  have hC : ContDiff ℝ 1 (probabilityCoordinates (I := I) (B := B) (O := O)) := by
    apply contDiff_pi.mpr
    intro k
    apply contDiff_inverseOdds
    intro o
    dsimp [rowLogits]
    fun_prop
  exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    _ (hC.differentiable (by norm_num)).differentiableOn h

set_option maxHeartbeats 1200000 in
/-- For almost every stochastic channel the annihilator equations force
the first user's multiplier to be constant. This quantifies over all
strictly positive first input marginals simultaneously. -/
theorem ae_multipliers_first_constant (α : ℝ) (ha : 0 < α)
    (hsize : Fintype.card I + Fintype.card B + Fintype.card O < Fintype.card B*Fintype.card O) :
    ∀ᵐ s : LineChannel I B O ∂MeasureTheory.volume,
      ∀ (W : Option I × B → Option O → ℝ), IsChannel W → (∀ i y, 0 < W i y) →
      (∀ i o, s (i,o) = W i (some o)) →
      ∀ {p : Option I → ℝ}, IsPMF p → (∀ i, 0 < p i) →
      ∀ (R : B → O → ℝ) (Q : O → ℝ) (x u : Option I → ℝ) (y v : B → ℝ) (η : O → ℝ),
      columnMultiplier (fun i j => logOdds (W (i,j)))
        (fun j k => (1-α)*logOdds (mixRow p (fun i => W (i,j))) k+α*Q k) R x u y v η →
      ∀ i₀ i₁, x i₀ = x i₁ := by
  classical
  let E (i₀ i₁ : Option I) := probabilityCoordinates '' {z : LineChannel I B O |
    ∃ a : LineExtra I B O, lineResidual i₀ i₁ α (z,a) = 0}
  have hev (i₀ i₁ : Option I) : ∀ᵐ s ∂MeasureTheory.volume, s ∉ E i₀ i₁ := by
    simpa only [MeasureTheory.ae_iff,not_not,Set.ofPred_mem_eq] using
      (line_incidence_probability_null (B := B) (O := O) i₀ i₁ α ha hsize)
  filter_upwards [MeasureTheory.ae_all_iff.2 (fun i₀ => MeasureTheory.ae_all_iff.2 (hev i₀))] with s hs
  intro W hW hWp hcoord p hp hpp R Q x u y v η hcol i₀ i₁
  by_contra hn
  obtain ⟨t,C,hline⟩ := multiplier_implies_concurrent (fun i j => logOdds (W (i,j)))
    (fun j => logOdds (mixRow p (fun i => W (i,j)))) R Q α x u y v η hcol hn
  let z : LineChannel I B O := fun k => logOdds (W k.1) k.2
  let a : LineExtra I B O := Sum.elim (logOdds p) (Sum.elim t C)
  have hrow (i : Option I) (j : B) : colLaw z j i = W (i,j) :=
    show inverseOdds (logOdds (W (i,j))) = W (i,j) from inverseOdds_logOdds (hW (i,j)) (hWp (i,j))
  have hp' : firstLaw a = p := by
    change inverseOdds (logOdds p) = p
    exact inverseOdds_logOdds hp hpp
  have hzero : lineResidual i₀ i₁ α (z,a) = 0 := by
    funext k
    obtain ⟨j,k⟩ := k
    have h := hline j k
    have hq (y : Option O) : outputCol z a j y = mixRow p (fun i => W (i,j)) y := by
      simp only [outputCol,mixRow,hrow,hp']
    have hpos (y : Option O) := outputCol_pos z a j y
    simp only [hq] at hpos
    change z ((i₀,j),k) - (1-α)*(log (outputCol z a j (some k)) - log (outputCol z a j none)) +
      t j*(z ((i₁,j),k)-z ((i₀,j),k))-C k = 0
    rw [hq,hq,← Real.log_div (hpos _).ne' (hpos _).ne']
    exact sub_eq_zero.mpr h
  apply hs i₀ i₁
  refine ⟨z,⟨a,hzero⟩,?_⟩
  funext k
  exact (congrFun (hrow k.1.1 k.1.2) (some k.2)).trans (hcoord _ _).symm

end
end DMMAC.Genericity

