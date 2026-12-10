import DMMACProof.SubmissionGenericity

/-! Centered input contrasts for the two-use incidence argument. Both input
and output probability coordinates omit a single reference symbol. -/
namespace DMMAC.Genericity

open InfoTheory Finset Matrix
open scoped BigOperators Kronecker

noncomputable section
variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O]
  [DecidableEq A] [DecidableEq B]

private def mean {I : Type*} [Fintype I] (p f : I → ℝ) : ℝ := ∑ i, p i*f i

/-- Interpolation in the centered nonreference indicators of a single user. -/
theorem reconstruct_centered {I : Type*} [Fintype I] [DecidableEq I]
    {p : Option I → ℝ} (hp : IsPMF p) (f : Option I → ℝ) (i : Option I) :
    mean p f + ∑ u, centered p i u * (f (some u)-f none) = f i := by
  have hs := hp.sum_eq_one
  rw [Fintype.sum_option] at hs
  have hz : mean p f - (∑ u, p (some u)*(f (some u)-f none)) = f none := by
    simp only [mean,Fintype.sum_option,mul_sub,sum_sub_distrib,← sum_mul]
    linear_combination f none*hs
  cases i with
  | none =>
    simpa [centered,neg_mul,sum_neg_distrib,sub_eq_add_neg] using hz
  | some i =>
    simp only [centered,Option.some.injEq,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
      sum_ite_eq,mem_univ,ite_true]
    linarith only [hz]

abbrev UserChart (A B O : Type*) := Coordinates (Option A) (Option B) O

def baseOutput (x : UserChart A B O) (p : Option A → ℝ) (q : Option B → ℝ) (y : O) :=
  mean p fun i => mean q fun j => x ((i,j),y)

def firstEffects (x : UserChart A B O) (q : Option B → ℝ) (y : O) (a : A) :=
  mean q fun j => x ((some a,j),y)-x ((none,j),y)

def secondEffects (x : UserChart A B O) (p : Option A → ℝ) (y : O) (b : B) :=
  mean p fun i => x ((i,some b),y)-x ((i,none),y)

def mainEffects (x : UserChart A B O) (p : Option A → ℝ) (q : Option B → ℝ) :
    Matrix O (A ⊕ B) ℝ := Matrix.of fun y => Sum.elim (firstEffects x q y) (secondEffects x p y)

def mixedEffects (x : UserChart A B O) : Matrix O (A × B) ℝ := Matrix.of fun y ab =>
  x ((some ab.1,some ab.2),y) - x ((some ab.1,none),y) -
  x ((none,some ab.2),y) + x ((none,none),y)

def restoreChart (p : Option A → ℝ) (q : Option B → ℝ) (r : O → ℝ)
    (G : Matrix O (A ⊕ B) ℝ) (K : Matrix O (A × B) ℝ) : UserChart A B O :=
  fun u => r u.2 + (∑ a, centered p u.1.1 a * G u.2 (.inl a)) +
    (∑ b, centered q u.1.2 b * G u.2 (.inr b)) +
    ∑ a, ∑ b, centered p u.1.1 a * centered q u.1.2 b * K u.2 (a,b)

omit [Fintype O] in
/-- The output mean, both main effects and the interaction recover every
channel row, also at input laws on a proper face. -/
theorem restoreChart_eq (x : UserChart A B O)
    {p : Option A → ℝ} {q : Option B → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    restoreChart p q (baseOutput x p q) (mainEffects x p q) (mixedEffects x) = x := by
  funext ⟨⟨i,j⟩,y⟩
  let F (i : Option A) (j : Option B) := x ((i,j),y)
  have h₁ := reconstruct_centered hp (fun i => mean q (F i)) i
  have he₁ a : mean q (F (some a)) - mean q (F none) = firstEffects x q y a := by
    simp [mean,firstEffects,F,mul_sub,sum_sub_distrib]
  simp_rw [he₁] at h₁
  have h₂ (b : B) := reconstruct_centered hp (fun i => F i (some b)-F i none) i
  have he₂ (a : A) (b : B) : (F (some a) (some b)-F (some a) none) -
      (F none (some b)-F none none) = mixedEffects x y (a,b) := by simp [F,mixedEffects]; ring
  simp_rw [he₂] at h₂
  have ht := reconstruct_centered hq (F i) j
  simp_rw [← h₂] at ht
  simp only [mul_add,sum_add_distrib,mul_sum] at ht
  change _ + _ + _ + _ = _
  rw [show baseOutput x p q y + ∑ a, centered p i a * mainEffects x p q y (.inl a) = mean q (F i)
      from h₁]
  change mean q (F i) + (∑ b,centered q j b*mean p (fun i' => F i' (some b)-F i' none)) +
    (∑ a, ∑ b, centered p i a * centered q j b * mixedEffects x y (a,b)) = F i j
  apply Eq.trans _ ht
  rw [sum_comm (f := fun a b => centered p i a * centered q j b * mixedEffects x y (a,b))]
  simp only [add_assoc]
  congr 2
  repeat' (apply sum_congr rfl; intro _ _)
  ring

/-- Embedding a signed increment on nonreference coordinates into all
symbols by completing its sum to zero. -/
def contrast {I : Type*} [DecidableEq I] : Matrix (Option I) I ℝ :=
  Matrix.of fun i u => match i with
    | none => -1
    | some v => if v=u then 1 else 0

private theorem lift_first {I J : Type*} [Fintype I] [DecidableEq I]
    (R : Matrix (Option I) J ℝ) (hc : ∀ j, ∑ i, R i j = 0) :
    (contrast (I := I)) * R.submatrix some id = R := by
  ext i j
  cases i with
  | none =>
    have h := hc j
    rw [Fintype.sum_option] at h
    simp only [Matrix.mul_apply,contrast,Matrix.of_apply,Matrix.submatrix_apply,id_eq,neg_one_mul,sum_neg_distrib]
    linarith
  | some i => simp only [Matrix.mul_apply,contrast,Matrix.of_apply,Matrix.submatrix_apply,id_eq,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

/-- A signed two-time law with zero row and column sums is recovered from
the nonreference-by-nonreference minor by the two contrast embeddings. -/
theorem residual_contrasts {I : Type*} [Fintype I] [DecidableEq I]
    (R : Matrix (Option I) (Option I) ℝ) (hc : ∀ j, ∑ i, R i j = 0)
    (hr : ∀ i, ∑ j, R i j = 0) :
    (contrast (I := I)) * R.submatrix some some * (contrast (I := I))ᵀ = R := by
  have h₁ := lift_first R hc
  have h₂ := lift_first (R.submatrix some id)ᵀ (fun j => hr (some j))
  have ht : R.submatrix some some * (contrast (I := I))ᵀ = R.submatrix some id := by
    simpa [Matrix.transpose_mul,Matrix.transpose_submatrix,Matrix.submatrix_submatrix] using
      congrArg Matrix.transpose h₂
  rw [Matrix.mul_assoc,ht,h₁]

private theorem contrast_mulVec_sum {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℝ) :
    ∑ i, contrast.mulVec v i = 0 := by
  simp [Fintype.sum_option,Matrix.mulVec,dotProduct,contrast,ite_mul,sum_neg_distrib]

/-- The rows of the main-effect matrix are precisely the nonreference
output coordinates of the differential of the channel output law. -/
theorem mainEffects_matrix (x : UserChart A B O) (hx : valid x)
    (p : Option A → ℝ) (q : Option B → ℝ) :
    mainEffects x p q =
    ((stackedOutput (channel x hx) p q).submatrix id some)ᵀ *
      Matrix.fromBlocks (contrast : Matrix (Option A) A ℝ) 0 0
        (contrast : Matrix (Option B) B ℝ) := by
  ext y u
  cases u with
  | inl a =>
    simp [mainEffects,firstEffects,mean,Matrix.mul_apply,Fintype.sum_sum_type,
      Fintype.sum_option,contrast,stackedOutput,Matrix.submatrix,outputGivenFirst,
      InfoTheory.outDist,entry,channel,mul_ite,Function.swap,mul_sub,Finset.sum_sub_distrib]
    ring
  | inr b =>
    simp [mainEffects,secondEffects,mean,Matrix.mul_apply,Fintype.sum_sum_type,
      Fintype.sum_option,contrast,stackedOutput,Matrix.submatrix,outputGivenSecond,
      InfoTheory.outDist,entry,channel,mul_ite,Function.swap,mul_sub,Finset.sum_sub_distrib]
    ring

omit [Fintype O] in
theorem mixedEffects_matrix (x : UserChart A B O) :
    mixedEffects x = (Matrix.of fun ij y => x (ij,y))ᵀ *
      Matrix.kronecker (contrast : Matrix (Option A) A ℝ) (contrast : Matrix (Option B) B ℝ) := by
  ext y ab
  obtain ⟨a,b⟩ := ab
  simp [mixedEffects,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_option,
    Matrix.kronecker,Matrix.kroneckerMap,contrast,mul_ite,Function.swap,sum_add_distrib,sum_neg_distrib]
  ring

def reducedResidual {I : Type*} [Fintype I] (j : Option I × Option I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun a b => pairResidual j (some a,some b)

private def fullResidual {I : Type*} [Fintype I] (j : I × I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun a b => pairResidual j (a,b)

private theorem embed_residual {I : Type*} [Fintype I] [DecidableEq I]
    {j : Option I × Option I → ℝ} (hj : IsPMF j) :
    contrast (I := I) * reducedResidual j * (contrast (I := I))ᵀ = fullResidual j :=
  residual_contrasts (fullResidual j) (pairResidual_second hj) (pairResidual_first hj)

/-- In free output coordinates the independent output law requires the
matrix cancellation used in the congruence-incidence calculation. -/
theorem independent_output_cancellation (x : UserChart A B O) (hx : valid x)
    {p : Option A → ℝ} {q : Option B → ℝ}
    {j : Option A × Option A → ℝ} {k : Option B × Option B → ℝ}
    (hj : HasTwoMarginals j p) (hk : HasTwoMarginals k q)
    (ho : twoUseOutput (channel x hx) j k =
      prodDist (outputLaw (channel x hx) p q) (outputLaw (channel x hx) p q)) :
    let G := mainEffects x p q
    let Γ := mixedEffects x
    G * Matrix.fromBlocks (reducedResidual j) 0 0 (reducedResidual k) * Gᵀ +
      Γ * Matrix.kronecker (reducedResidual j) (reducedResidual k) * Γᵀ = 0 := by
  let W := channel x hx
  let U := reducedResidual j
  let V := reducedResidual k
  let C := contrast (I := A)
  let D := contrast (I := B)
  let Bc := Matrix.fromBlocks C 0 0 D
  let B₀ := Matrix.fromBlocks U 0 0 V
  let P := (stackedOutput W p q).submatrix id some
  let T := Matrix.of fun ij y => x (ij,y)
  have hblock : Bc*B₀*Bcᵀ = Matrix.fromBlocks (fullResidual j) 0 0 (fullResidual k) := by
    simp only [Bc,B₀,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,Matrix.transpose_zero,
      Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
    rw [show C*U*Cᵀ = fullResidual j from embed_residual hj.pmf,
      show D*V*Dᵀ = fullResidual k from embed_residual hk.pmf]
  have hkr : (C ⊗ₖ D) * (U ⊗ₖ V) * (C ⊗ₖ D)ᵀ =
      jointPair (pairResidual j) (pairResidual k) := by
    rw [← Matrix.kroneckerMap_transpose,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      show C*U*Cᵀ = fullResidual j from embed_residual hj.pmf,
      show D*V*Dᵀ = fullResidual k from embed_residual hk.pmf]
    rfl
  have hlin : (mainEffects x p q)*B₀*(mainEffects x p q)ᵀ =
       Pᵀ*Matrix.fromBlocks (fullResidual j) 0 0 (fullResidual k)*P := by
    rw [mainEffects_matrix x hx,← hblock]
    simp only [P,Bc,W,C,D,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  have hmix : (mixedEffects x)*(U ⊗ₖ V)*(mixedEffects x)ᵀ =
      Tᵀ*jointPair (pairResidual j) (pairResidual k)*T := by
    rw [mixedEffects_matrix,← hkr]
    simp only [T,C,D,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.kronecker,Matrix.mul_assoc]
  change mainEffects x p q*B₀*(mainEffects x p q)ᵀ + mixedEffects x*(U ⊗ₖ V)*(mixedEffects x)ᵀ = 0
  rw [hlin,hmix]
  have he := twoUseOutput_expand W j k
  dsimp only at he
  rw [show pairFirst j=p from funext hj.first,show pairSecond j=p from funext hj.second,
    show pairFirst k=q from funext hk.first,show pairSecond k=q from funext hk.second,
    twoUseOutput_product,ho,sub_self] at he
  ext y z
  have h := congrFun he (some y,some z)
  change 0 = twoUseLinear W p p q q (pairResidual j) (pairResidual k) (some y,some z) +
    twoUseOutput W (pairResidual j) (pairResidual k) (some y,some z) at h
  rw [twoUseLinear_eq_matrix] at h
  have hJ := congrFun (congrFun (twoUse_joint_matrix W (pairResidual j) (pairResidual k)) (some y)) (some z)
  change twoUseOutput W (pairResidual j) (pairResidual k) (some y,some z) = _ at hJ
  rw [hJ] at h
  exact h.symm

private theorem contrast_column_sum {I : Type*} [Fintype I] [DecidableEq I] (i : I) :
    ∑ a, (contrast (I := I)) a i = 0 := by simp [contrast,Fintype.sum_option]

theorem mainEffects_full_column_rank [DecidableEq O] (x : UserChart A B O) (hx : valid x)
    {p : Option A → ℝ} {q : Option B → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (hr : outputRankCondition (channel x hx) p q) :
    (mainEffects x p q).rank = Fintype.card (A ⊕ B) := by
  let W := channel x hx
  let P := stackedOutput W p q
  let C := Matrix.fromBlocks (contrast (I := A)) 0 0 (contrast (I := B))
  have h0 s : (∑ a, C (.inl a) s) = 0 := by
    cases s with
    | inl a => exact contrast_column_sum a
    | inr b => simp [C]
  have h0' s : (∑ i, C i s) = 0 := by
    rw [Fintype.sum_sum_type,h0,zero_add]
    cases s with
    | inl a => simp [C]
    | inr b => exact contrast_column_sum b
  have hrow i : ∑ y, P i y = 1 := by
    cases i with
    | inl i => exact (outputGivenFirst_isChannel W hq i).sum_eq_one
    | inr j => exact (outputGivenSecond_isChannel W hp j).sum_eq_one
  have hcol s : ∑ y, (Pᵀ*C) y s = 0 := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    rw [sum_comm]
    simp only [← sum_mul,hrow,one_mul,h0']
  have hc : C.mulVecLin.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.2
    intro v hv
    funext i
    cases i with
    | inl a =>
      have h := congrFun hv (.inl (some a))
      simpa [C,Matrix.mulVecLin_apply,Matrix.fromBlocks_mulVec,Matrix.mulVec,dotProduct,
        contrast,ite_mul] using h
    | inr b =>
      have h := congrFun hv (.inr (some b))
      simpa [C,Matrix.mulVecLin_apply,Matrix.fromBlocks_mulVec,Matrix.mulVec,dotProduct,
        contrast,ite_mul] using h
  have hdim := C.mulVecLin.finrank_range_add_finrank_ker
  rw [hc,finrank_bot,add_zero,Module.finrank_pi] at hdim
  have he := lift_first (Pᵀ*C) hcol
  have hfree : (Pᵀ*C).submatrix some id = mainEffects x p q :=
    (mainEffects_matrix x hx p q).symm
  rw [hfree] at he
  apply Nat.le_antisymm (mainEffects x p q).rank_le_card_width
  rw [← hdim]
  change C.rank ≤ _
  rw [← rank_map_centered W hp hr C h0,← he]
  exact Matrix.rank_mul_le_right _ _

private theorem reducedResidual_rank {I : Type*} [Fintype I] [DecidableEq I]
    {j : Option I × Option I → ℝ} (hj : IsPMF j) :
    (fullResidual j).rank = (reducedResidual j).rank := by
  apply le_antisymm
  · rw [← embed_residual hj]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · exact (fullResidual j).rank_submatrix_le some some

private theorem product_of_residual_rank_zero {I : Type*} [Fintype I] {l : I × I → ℝ} {r : I → ℝ}
    (hl : HasTwoMarginals l r) (he : (fullResidual l).rank = 0) : l = prodDist r r := by
  classical
  have hbot := Submodule.finrank_eq_zero.mp he
  have hrz : pairResidual l = 0 := by
    funext a
    have hm : (fullResidual l).mulVecLin (Pi.single a.2 1) ∈ LinearMap.range (fullResidual l).mulVecLin :=
      ⟨_,rfl⟩
    rw [hbot,Submodule.mem_bot] at hm
    simpa [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,fullResidual] using congrFun hm a.1
  simpa [pairResidual,show pairFirst l = r from funext hl.first,
    show pairSecond l = r from funext hl.second,sub_eq_zero] using hrz

theorem cancellation_reduced_ranks (x : UserChart A B O) (hx : valid x)
    {p : Option A → ℝ} {q : Option B → ℝ} (hp : IsPMF p) (hr : outputRankCondition (channel x hx) p q)
    {j : Option A × Option A → ℝ} {k : Option B × Option B → ℝ}
    (hj : HasTwoMarginals j p) (hk : HasTwoMarginals k q)
    (ho : twoUseOutput (channel x hx) j k =
      prodDist (outputLaw (channel x hx) p q) (outputLaw (channel x hx) p q)) :
    (j = prodDist p p ∧ k = prodDist q q) ∨
      (2 ≤ (reducedResidual j).rank ∧ 2 ≤ (reducedResidual k).rank) := by
  have hb := cancellation_rank_bound _ hp hr hj hk ho
  change (fullResidual j).rank+(fullResidual k).rank ≤
    (fullResidual j).rank*(fullResidual k).rank at hb
  rcases cancellation_ranks hb with hz | h
  · left
    exact ⟨product_of_residual_rank_zero hj hz.1,product_of_residual_rank_zero hk hz.2⟩
  · exact Or.inr (by simpa [reducedResidual_rank hj.pmf,reducedResidual_rank hk.pmf] using h)

/-- Select a nonsingular minor of a full column rank matrix. Row labels, and
hence the chart choices, belong to a finite set. -/
theorem exists_row_chart {I D : Type*} [Fintype I] [Fintype D] [DecidableEq I]
    (G : Matrix D I ℝ) (h : G.rank = Fintype.card I) :
    ∃ e : (I ⊕ Fin (Fintype.card D-Fintype.card I)) ≃ D,
      (G.submatrix (fun i => e (.inl i)) id).det ≠ 0 := by
  classical
  let S := Set.range G.row
  have hdim : Module.finrank ℝ (Submodule.span ℝ S) = Fintype.card I := by
    rw [← G.rank_eq_finrank_span_row,h]
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  let e₀ := Fintype.equivFinOfCardEq (α := I) hdim.symm
  choose irow hrow using hf
  let g (i : I) := irow (e₀ i)
  have hv : (fun i : I => G.row (g i)) = f ∘ e₀ := funext fun i => hrow _
  have hli : LinearIndependent ℝ (fun i : I => G.row (g i)) := by
    rw [hv]
    exact hi.comp _ e₀.injective
  have hg : Function.Injective g := fun a b he =>
    hli.injective (congrArg G.row he)
  let e₁ := Equiv.ofInjective g hg
  have hcard : Fintype.card (Fin (Fintype.card D-Fintype.card I)) =
      Fintype.card ((Set.range g)ᶜ : Set D) := by
    rw [Fintype.card_fin,Fintype.card_compl_set,← Fintype.card_congr e₁]
  let e₂ := Fintype.equivOfCardEq hcard
  let e := (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ Set.range g))
  refine ⟨e,?_⟩
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.linearIndependent_row_iff.mp
  exact hli

/-- Complete the main-effect columns by the unused coordinate vectors. -/
def completed {I E : Type*} [DecidableEq E] (G : Matrix (I ⊕ E) I ℝ) :
    Matrix (I ⊕ E) (I ⊕ E) ℝ :=
  Matrix.fromBlocks (G.submatrix Sum.inl id) 0 (G.submatrix Sum.inr id) 1

theorem completed_det {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I] [DecidableEq E]
    (G : Matrix (I ⊕ E) I ℝ) :
    (completed G).det = (G.submatrix Sum.inl id).det := by
  simp [completed]

theorem completed_main {I E : Type*} [DecidableEq E] (G : Matrix (I ⊕ E) I ℝ) (d : I ⊕ E) (i : I) :
    completed G d (.inl i) = G d i := by cases d <;> rfl

private theorem pad_congruence {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]
    (G : Matrix (I ⊕ E) I ℝ) (M : Matrix I I ℝ) :
    completed G * (Matrix.fromBlocks M 0 0 (0 : Matrix E E ℝ)) * (completed G)ᵀ =
      G*M*Gᵀ := by
  ext r s
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply,zero_mul,mul_zero,sum_const_zero,add_zero,Matrix.transpose_apply,
    completed_main]

/-- Normalization by a full-rank chart. The interaction K is the normalized
interaction tensor in the complex-incidence estimate. Its recovery of the
un-normalized channel uses only the chosen minor and the main-effect columns. -/
theorem normalize_cancellation {I E J : Type*} [Fintype I] [Fintype E] [Fintype J]
    [DecidableEq I] [DecidableEq E] (G : Matrix (I ⊕ E) I ℝ)
    (Γ : Matrix (I ⊕ E) J ℝ) (S : Matrix I I ℝ) (R : Matrix J J ℝ)
    (hg : (G.submatrix Sum.inl id).det ≠ 0) (h : G*S*Gᵀ+Γ*R*Γᵀ = 0) :
    ∃ K : Matrix (I ⊕ E) J ℝ, Γ = completed G*K ∧
      K*R*Kᵀ = -Matrix.fromBlocks S 0 0 (0 : Matrix E E ℝ) := by
  let L := completed G
  have hd : IsUnit L.det := isUnit_iff_ne_zero.mpr ((completed_det G).trans_ne hg)
  let K := L⁻¹ * Γ
  have hK : L*K = Γ := Matrix.mul_nonsing_inv_cancel_left _ _ hd
  refine ⟨K,hK.symm,?_⟩
  let B := Matrix.fromBlocks S 0 0 (0 : Matrix E E ℝ)
  have hc : L*B*Lᵀ + L*(K*R*Kᵀ)*Lᵀ = 0 := by
    rw [show L*B*Lᵀ=G*S*Gᵀ from pad_congruence G S]
    rw [← hK] at h
    simpa only [Matrix.transpose_mul,Matrix.mul_assoc] using h
  have hinj (M : Matrix (I ⊕ E) (I ⊕ E) ℝ) :
      L⁻¹*(L*M*Lᵀ)*(L⁻¹)ᵀ = M := by
    calc
      _ = (L⁻¹*L)*M*(L⁻¹*L)ᵀ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = M := by rw [Matrix.nonsing_inv_mul L hd,Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one]
  have he := congrArg (fun T => L⁻¹*T*(L⁻¹)ᵀ) hc
  simp only [Matrix.mul_add,Matrix.add_mul,hinj,Matrix.mul_zero,Matrix.zero_mul] at he
  exact eq_neg_of_add_eq_zero_right he

/-- On any proper face of the ternary input simplex, the centered temporal
residual has rank at most one. This lets the sharp two-use count treat all
boundary maximizing laws without selecting a measurable optimizer. -/
theorem ternary_boundary_residual_rank {p : Three → ℝ} {j : Three × Three → ℝ}
    (hj : HasTwoMarginals j p) (t : Three) (ht : p t = 0) :
    (reducedResidual j).rank ≤ 1 := by
  let U := reducedResidual j
  have hrow (b : Three) : pairResidual j (t,b) = 0 := by
    have hs := hj.first t
    rw [ht] at hs
    have hz := (sum_eq_zero_iff_of_nonneg (fun b _ => hj.pmf.nonneg (t,b))).mp hs b (mem_univ b)
    simp [pairResidual,prodDist,hz,show pairFirst j t = 0 from (hj.first t).trans ht]
  have hn : ∃ v : Plane → ℝ, v ≠ 0 ∧ Uᵀ.mulVecLin v = 0 := by
    cases t with
    | none =>
      refine ⟨fun _ => 1,fun h => one_ne_zero (congrFun h 0),?_⟩
      funext b
      have hs := pairResidual_second hj.pmf (some b)
      rw [pairSecond,Fintype.sum_option,hrow,zero_add] at hs
      simpa only [U,reducedResidual,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
        Matrix.transpose_apply,Matrix.of_apply,mul_one,Pi.zero_apply] using hs
    | some a =>
      refine ⟨Pi.single a 1,fun h => (one_ne_zero : (1:ℝ) ≠ 0) (by simpa using congrFun h a),?_⟩
      funext b
      simpa [U,Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Matrix.col,Matrix.transpose_apply,
        reducedResidual] using hrow (some b)
  obtain ⟨v,hv,hz⟩ := hn
  have hk : 0 < Module.finrank ℝ Uᵀ.mulVecLin.ker :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v,hz⟩,fun e => hv (congrArg Subtype.val e)⟩
  have hd := Uᵀ.mulVecLin.finrank_range_add_finrank_ker
  change Uᵀ.rank+_=_ at hd
  rw [Matrix.rank_transpose,Module.finrank_pi] at hd
  norm_num [Plane] at hd
  change U.rank ≤ 1
  omega

/-- Reordering the free output entries changes both sides of the cancellation
identity by the same row and column permutation. -/
private theorem reindex_congruence {I E D Z : Type*} [Fintype I] [Fintype E]
    (e : Z ≃ D) (G : Matrix D I ℝ) (Γ : Matrix D E ℝ) (S : Matrix I I ℝ) (R : Matrix E E ℝ)
    (h : G*S*Gᵀ+Γ*R*Γᵀ=0) :
    let G' := G.submatrix e id
    let Γ' := Γ.submatrix e id
    G'*S*G'ᵀ+Γ'*R*Γ'ᵀ=0 := by
  ext y z
  exact congrFun (congrFun h (e y)) (e z)

/-- Parameters of every counterexample to two-use identification on an
arbitrary simplex face. Both residuals have rank at least two. The number
of real parameters from the main effects is exactly d times (a+b), since
the extra columns of the completion are prescribed coordinate vectors. -/
theorem failed_twoUse_has_chart [DecidableEq O] (x : UserChart A B O) (hx : valid x)
    {p : Option A → ℝ} {q : Option B → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (hr : outputRankCondition (channel x hx) p q)
    (hbad : ¬ twoUseCondition (channel x hx) p q) :
    let E := Fin (Fintype.card O - Fintype.card (A ⊕ B))
    ∃ (e : ((A ⊕ B) ⊕ E) ≃ O) (R₁ : Matrix A A ℝ) (R₂ : Matrix B B ℝ)
      (K : Matrix ((A ⊕ B) ⊕ E) (A × B) ℝ),
      2 ≤ R₁.rank ∧ 2 ≤ R₂.rank ∧
      K*Matrix.kronecker R₁ R₂*Kᵀ =
        -Matrix.fromBlocks (Matrix.fromBlocks R₁ 0 0 R₂) 0 0 (0 : Matrix E E ℝ) ∧
      let G := (mainEffects x p q).submatrix e id
      restoreChart p q (baseOutput x p q) (G.submatrix e.symm id)
        ((completed G*K).submatrix e.symm id) = x := by
  classical
  unfold twoUseCondition at hbad
  push Not at hbad
  obtain ⟨j,k,hj,hk,ho,hbad⟩ := hbad
  have hnp : ¬(j = prodDist p p ∧ k=prodDist q q) := fun h => hbad h.1 h.2
  obtain ⟨h₁,h₂⟩ := (cancellation_reduced_ranks x hx hp hr hj hk ho).resolve_left hnp
  obtain ⟨e,he⟩ := exists_row_chart _ (mainEffects_full_column_rank x hx hp hq hr)
  let G := (mainEffects x p q).submatrix e id
  let Γ := (mixedEffects x).submatrix e id
  have H := reindex_congruence e _ _ _ _ (independent_output_cancellation x hx hj hk ho)
  obtain ⟨K,hΓ,hK⟩ := normalize_cancellation G Γ _ _ he H
  refine ⟨e,reducedResidual j,reducedResidual k,K,h₁,h₂,hK,?_⟩
  change restoreChart p q _ _ ((completed G*K).submatrix e.symm id) = x
  rw [← hΓ]
  have hg : G.submatrix e.symm id = mainEffects x p q := by ext; simp [G,Matrix.submatrix]
  have hi : Γ.submatrix e.symm id = mixedEffects x := by ext; simp [Γ,Matrix.submatrix]
  rw [hg,hi]
  exact restoreChart_eq x hp hq

end
end DMMAC.Genericity