import DMMACProof.GeneralizedAdder
import DMMACProof.GeneralizedAdderMinor
import DMMACProof.RowInverse
import DMMACProof.OptimalFace

/-! Properties of the generalized adder used in the converse. -/
namespace DMMAC

open InfoTheory Finset Matrix
open scoped BigOperators

variable {Y : Type*} [Fintype Y] {T : Fin 3 → Y → ℝ}

/-- Full row rank lets a linear statistic of the output recover the
conditional mean of any function of the input sum. -/
theorem adder_row_readout (hRank : AdderRowRank T) (f : Fin 3 → ℝ) :
    ∃ g : Y → ℝ, Matrix.mulVec T g = f :=
  (Matrix.mulVec_surjective_iff_rank_eq_card (M := T)).mpr (by simpa [AdderRowRank] using hRank) f

private theorem adder_signed_rows_zero (hRank : AdderRowRank T) (u : Fin 3 → ℝ)
    (h : Matrix.vecMul u (T : Matrix (Fin 3) Y ℝ) = 0) : u = 0 := by
  funext i
  obtain ⟨g,hg⟩ := adder_row_readout hRank (Pi.single i (1:ℝ))
  have he := Matrix.dotProduct_mulVec u (T : Matrix (Fin 3) Y ℝ) g
  rw [h,hg,dotProduct_single_one,zero_dotProduct] at he
  exact he

variable [Nonempty Y]

/-- Equation `readouts`, including inputs on which some transition entries vanish. -/
theorem adder_readouts (hT : IsChannel T) (hRank : AdderRowRank T) :
    ∃ gSum gProd : Y → ℝ,
      (∀ a b, (∑ y, (adderMAC T hT).transition (a,b) y * gSum y) = binaryValue a + binaryValue b) ∧
      (∀ a b, (∑ y, (adderMAC T hT).transition (a,b) y * gProd y) = binaryValue a * binaryValue b) := by
  obtain ⟨g,hg⟩ := adder_row_readout hRank ![0,1,2]
  obtain ⟨f,hf⟩ := adder_row_readout hRank ![0,0,1]
  refine ⟨g,f,?_,?_⟩
  · intro a b
    have h := congrFun hg (binarySum (a,b))
    change (∑ y, T (binarySum (a,b)) y * g y) = _ at h
    change (∑ y, T (binarySum (a,b)) y * g y) = _
    rw [h]
    cases a <;> cases b <;> norm_num [binarySum,binaryValue]
  · intro a b
    have h := congrFun hf (binarySum (a,b))
    change (∑ y, T (binarySum (a,b)) y * f y) = _ at h
    change (∑ y, T (binarySum (a,b)) y * f y) = _
    rw [h]
    cases a <;> cases b <;> norm_num [binarySum,binaryValue]

/-- The first user's conditional output rows are independent in the form
used by the one-user inverse in Part A. -/
theorem adder_first_rows_injective (hT : IsChannel T) (hRank : AdderRowRank T)
    {p : Bool → ℝ} (hp : FullSupport p) (u : Bool → ℝ)
    (hz : rowShift (fun a b => (adderMAC T hT).transition (a,b)) p u = 0) : u = 0 := by
  let v : Fin 3 → ℝ := ![u false*p false, u false*p true + u true*p false, u true*p true]
  have hv : Matrix.vecMul v (T : Matrix (Fin 3) Y ℝ) = 0 := by
    funext y
    have hy := congrFun hz y
    simp [rowShift,binarySum] at hy
    simp [Matrix.vecMul,dotProduct,Fin.sum_univ_three,v]
    linear_combination hy
  have h := adder_signed_rows_zero hRank v hv
  have h₀ : u false*p false = 0 := congrFun h (0 : Fin 3)
  have h₁ : u true*p true = 0 := congrFun h (2 : Fin 3)
  funext a
  cases a
  · exact (mul_eq_zero.mp h₀).resolve_right (hp false).ne'
  · exact (mul_eq_zero.mp h₁).resolve_right (hp true).ne'

theorem adder_second_rows_injective (hT : IsChannel T) (hRank : AdderRowRank T)
    {p : Bool → ℝ} (hp : FullSupport p) (u : Bool → ℝ)
    (hz : rowShift (fun b a => (adderMAC T hT).transition (a,b)) p u = 0) : u = 0 := by
  apply adder_first_rows_injective hT hRank hp u
  have hswap (a b : Bool) : (adderMAC T hT).transition (a,b) =
      (adderMAC T hT).transition (b,a) := by
    funext y
    simp only [adderMAC_transition,binarySum_swap a b]
  have hK : (fun a b => (adderMAC T hT).transition (a,b)) =
      (fun a b => (adderMAC T hT).transition (b,a)) := funext fun a => funext (hswap a)
  rwa [hK]

omit [Nonempty Y] in
private theorem adder_some_nonzero_minor (hT : IsChannel T) (hRank : AdderRowRank T) :
    ∃ y, T 0 y*T 2 y ≠ (T 1 y)^2 := by
  by_contra! h
  have hpoint (y : Y) : 0 ≤ T 0 y + T 2 y - 2*T 1 y := by
    have hsum : 0 ≤ T 0 y + T 2 y := add_nonneg ((hT 0).nonneg y) ((hT 2).nonneg y)
    have hsq : (2*T 1 y)^2 ≤ (T 0 y + T 2 y)^2 := by
      nlinarith only [h y,sq_nonneg (T 0 y-T 2 y)]
    exact sub_nonneg.mpr (le_of_pow_le_pow_left₀ two_ne_zero hsum hsq)
  have hsum : ∑ y, (T 0 y + T 2 y - 2*T 1 y) = 0 := by
    rw [sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum,
      (hT 0).sum_eq_one, (hT 1).sum_eq_one, (hT 2).sum_eq_one]
    norm_num
  have hr : T 0 = T 2 := by
    funext y
    have he := (sum_eq_zero_iff_of_nonneg (fun z _ => hpoint z)).mp hsum y (mem_univ y)
    have he' : T 0 y + T 2 y = 2*T 1 y := sub_eq_zero.mp he
    have heSq := congrArg (fun t : ℝ => t^2) he'
    change (T 0 y + T 2 y)^2 = (2*T 1 y)^2 at heSq
    have hz : (T 0 y-T 2 y)^2 = 0 := by nlinarith only [heSq,h y]
    rw [pow_two,mul_eq_zero] at hz
    exact sub_eq_zero.mp (hz.elim id id)
  obtain ⟨g,hg⟩ := adder_row_readout hRank (Pi.single (0 : Fin 3) (1:ℝ))
  have h₀ := congrFun hg (0 : Fin 3)
  have h₂ := congrFun hg (2 : Fin 3)
  change dotProduct (T 0) g = _ at h₀
  change dotProduct (T 2) g = _ at h₂
  have he := h₀.symm.trans ((congrArg (fun r => dotProduct r g) hr).trans h₂)
  norm_num [Pi.single_apply] at he

/-- Positive conditional mutual information under any full-support product
law for a full-rank generalized adder. -/
theorem adder_positiveGap (hT : IsChannel T) (hRank : AdderRowRank T)
    {p₁ p₂ : Bool → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂)
    (hp₁ : FullSupport p₁) (hp₂ : FullSupport p₂) :
    positiveGap (adderMAC T hT) p₁ p₂ := by
  obtain ⟨y,hy⟩ := adder_some_nonzero_minor hT hRank
  let W := adderMAC T hT
  have hμ := macJoint_isPMF h₁ h₂ W.stochastic
  have hp : 0 < dist (macJoint p₁ p₂ W.transition) Prod.snd y := by
    by_contra! hzero
    have hrow (a b : Bool) : W.transition (a,b) y = 0 := by
      apply le_antisymm _ ((W.stochastic (a,b)).nonneg y)
      by_contra! hp
      exact (not_lt_of_ge hzero)
        (dist_pos (ω := ((a,b),y)) hμ Prod.snd (mul_pos (mul_pos (hp₁ a) (hp₂ b)) hp))
    apply hy
    have ha : T 0 y = 0 := hrow false false
    have hb : T 1 y = 0 := hrow false true
    simp [ha,hb]
  refine positiveGap_of_channel_minor_at_output W h₁ h₂ hp₁ hp₂ false true false true y hp ?_
  simpa [W,binarySum,pow_two] using hy

/-- Exchanging the users preserves the sum mutual information of an adder. -/
theorem adder_sumInfo_swap (hT : IsChannel T)
    {p₁ p₂ : Bool → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂) :
    macInfo₁₂ p₁ p₂ (adderMAC T hT).transition =
      macInfo₁₂ p₂ p₁ (adderMAC T hT).transition := by
  let W := adderMAC T hT
  change mutualInfoOf (prodDist p₁ p₂) W.transition = mutualInfoOf (prodDist p₂ p₁) W.transition
  rw [mutualInfoOf_eq (h₁.prodDist h₂) W.stochastic, mutualInfoOf_eq (h₂.prodDist h₁) W.stochastic]
  apply congrArg₂ (· - ·)
  · congr 1
    funext y
    simp only [outDist,Fintype.sum_prod_type,prodDist,W,adderMAC_transition]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by
      rw [binarySum_swap a b,mul_comm (p₁ a) (p₂ b)]
  · simp only [Fintype.sum_prod_type,prodDist,W]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by
      have he : (adderMAC T hT).transition (a,b) = (adderMAC T hT).transition (b,a) := by
        funext y
        simp only [adderMAC_transition,binarySum_swap a b]
      rw [he,mul_comm (p₁ a) (p₂ b)]

theorem adder_equal_optimizer_at_sum_rate (hT : IsChannel T)
    {α : Set.Ioc (0:ℝ) 1} (hα : α.1 = 1) {p₁ p₂ : Bool → ℝ}
    (hOpt : IsUniqueProductMaximizer (adderMAC T hT) α p₁ p₂) : p₁ = p₂ := by
  have hswap : productObjective (adderMAC T hT) α.1 p₂ p₁ =
      weightedCapacity (adderMAC T hT) α := by
    rw [← hOpt.attains]
    simp only [productObjective,hα,sub_self,zero_mul,one_mul,zero_add]
    exact (adder_sumInfo_swap hT hOpt.first_pmf hOpt.second_pmf).symm
  exact (hOpt.unique hOpt.second_pmf hOpt.first_pmf hswap).2

/-- Equal input marginals give duplicate rows in the stacked matrix,
so the original rank condition of Theorem 2 fails. -/
theorem adder_stacked_rank_fails (hT : IsChannel T) (p : Bool → ℝ) :
    ¬ outputRankCondition (adderMAC T hT) p p := by
  classical
  let W := adderMAC T hT
  let M : Matrix (Bool ⊕ Bool) Bool ℝ := fun s a => if Sum.elim id id s = a then 1 else 0
  let Q : Matrix Bool Y ℝ := outputGivenFirst W p
  have hrows (a : Bool) : outputGivenSecond W p a = outputGivenFirst W p a := by
    funext y
    simp only [outputGivenFirst,outputGivenSecond,outDist,W,adderMAC_transition]
    exact sum_congr rfl fun b _ => by rw [binarySum_swap a b]
  have hM : stackedOutput W p p = M*Q := by
    ext s y
    rw [Matrix.mul_apply]
    cases s with
    | inl a => cases a <;> simp [stackedOutput,M,Q]
    | inr a => cases a <;> simp [stackedOutput,M,Q,hrows]
  have hr : (stackedOutput W p p).rank ≤ 2 := by
    rw [hM]
    exact (Matrix.rank_mul_le_right M Q).trans (by simpa using Q.rank_le_card_height)
  intro h
  have h' : (stackedOutput W p p).rank = 3 := by simpa [outputRankCondition,W] using h
  omega

end DMMAC
