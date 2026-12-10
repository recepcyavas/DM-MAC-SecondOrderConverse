import DMMACProof.BinaryInteractionCovariance
import DMMACProof.CellBilinearMoments
import DMMACProof.CovarianceColumnEnergy
import DMMACProof.CubicFourthMoment

/-! Scalar cell bounds for binary input words in Appendix D. -/
namespace DMMAC

open InfoTheory Matrix
open Finset hiding expect
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open Classical
noncomputable section

variable {M : Type*} [Fintype M] {n : ℕ}

def binaryCellVector (J : Finset M) (word : M → Fin n → Bool) (m : J) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (binaryCenteredCellWord J word m.val)

omit [Fintype M] in
theorem binaryCenteredCellWord_abs_le_one (J : Finset M) (hJ : J.Nonempty)
    (word : M → Fin n → Bool) (m : M) (t : Fin n) :
    |binaryCenteredCellWord J word m t| ≤ 1 := by
  have hp := cellSymbolPMF_isPMF hJ word t
  have h₀ := hp.nonneg true
  have h₁ := hp.le_one true
  rw [abs_le]
  cases he : word m t
  · change -(1:ℝ) ≤ binaryValue (word m t)-cellSymbolPMF J word t true ∧
      binaryValue (word m t)-cellSymbolPMF J word t true ≤ 1
    rw [he]
    change -(1:ℝ) ≤ 0-cellSymbolPMF J word t true ∧ 0-cellSymbolPMF J word t true ≤ 1
    constructor <;> linarith
  · change -(1:ℝ) ≤ binaryValue (word m t)-cellSymbolPMF J word t true ∧
      binaryValue (word m t)-cellSymbolPMF J word t true ≤ 1
    rw [he]
    change -(1:ℝ) ≤ 1-cellSymbolPMF J word t true ∧ 1-cellSymbolPMF J word t true ≤ 1
    constructor <;> linarith

omit [Fintype M] in
private theorem binaryCellVector_coordinate (J : Finset M) (word : M → Fin n → Bool)
    (m : J) (t : Fin n) : centeredCellWord J word m (t,true) = binaryCellVector J word m t := by
  simp only [centeredCellWord,centeredIndicatorStack,binaryCellVector,binaryCenteredCellWord,
    WithLp.ofLp_toLp]
  cases word m.val t <;> simp [binaryValue]

private def binaryLiftVector (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n × Bool) :=
  WithLp.toLp 2 fun i => if i.2 then v i.1 else 0

private def binaryLiftMatrix (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Bool) (Fin n × Bool) ℝ :=
  fun i j => if i.2 && j.2 then Q i.1 j.1 else 0

private theorem binaryLiftVector_norm_sq (v : EuclideanSpace ℝ (Fin n)) :
    ‖binaryLiftVector v‖^2 = ‖v‖^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,binaryLiftVector]

private theorem binaryLiftVector_inner (J : Finset M) (word : M → Fin n → Bool)
    (m : J) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪binaryLiftVector v,centeredCellWord J word m⟫_ℝ = ⟪v,binaryCellVector J word m⟫_ℝ := by
  simp [PiLp.inner_apply,RCLike.inner_apply,Fintype.sum_prod_type,binaryLiftVector,
    binaryCellVector_coordinate J word m]

private theorem binaryLiftMatrix_symm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    (binaryLiftMatrix Q).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  rcases i with ⟨s,a⟩
  rcases j with ⟨t,b⟩
  cases a <;> cases b <;> simp [binaryLiftMatrix,hQ.apply]

private theorem binaryLiftMatrix_frob (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadFrobSq (binaryLiftMatrix Q) = quadFrobSq Q := by
  simp [quadFrobSq,Fintype.sum_prod_type,binaryLiftMatrix]

private theorem binaryLiftMatrix_quad (J : Finset M) (word : M → Fin n → Bool)
    (m : J) (Q : Matrix (Fin n) (Fin n) ℝ) :
    quadEval (binaryLiftMatrix Q) (centeredCellWord J word m) =
      quadEval Q (binaryCellVector J word m) := by
  simp [quadEval_eq_dotProduct_mulVec,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,
    binaryLiftMatrix,binaryCellVector_coordinate J word m]

/-- Selecting the true coordinate restricts the full cell bounds without
increasing the linear, MGF, or quadratic constants. -/
theorem binaryCellVector_bounds (J : Finset M) (hJ : J.Nonempty)
    (word : M → Fin n → Bool) (p : Fin n → Bool → ℝ) {β T : ℝ}
    (hmgf : CellMGF β J (centeredIndicatorStack word p))
    (hquad : quadStable T J (centeredIndicatorStack word p))
    (hcov : CellCovBound β J (centeredIndicatorStack word p)) :
    BilinearVectorBounds (uniformPMF J) (binaryCellVector J word) n β T ∧
    (∀ v, variance (uniformPMF J) (fun m => ⟪v,binaryCellVector J word m⟫_ℝ) ≤ 2*β*‖v‖^2) := by
  obtain ⟨h,hvar⟩ := centeredCellWord_bounds J hJ word p hmgf hquad hcov
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro i
    simpa only [binaryCellVector_coordinate J word] using h.centered (i,true)
  · intro m
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin n, (1:ℝ) := sum_le_sum fun i _ => by
        have hb := binaryCenteredCellWord_abs_le_one J hJ word m.val i
        have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
        rw [sq_abs,one_pow] at hs
        exact hs
      _ = _ := by simp
  · intro v
    simpa only [binaryLiftVector_inner J word,binaryLiftVector_norm_sq] using h.mgf (binaryLiftVector v)
  · intro Q hQ
    simpa only [binaryLiftMatrix_quad J word,binaryLiftMatrix_frob] using
      h.quadratic_variance (binaryLiftMatrix Q) (binaryLiftMatrix_symm hQ)
  · intro v
    simpa only [binaryLiftVector_inner J word,binaryLiftVector_norm_sq] using hvar (binaryLiftVector v)

private theorem binaryCellCov_subtype (J : Finset M) (word : M → Fin n → Bool) (s t : Fin n) :
    binaryCellCov J word s t =
      expect (uniformPMF J) (fun m => binaryCellVector J word m s*binaryCellVector J word m t) := by
  unfold binaryCellCov centeredScalarCov
  rw [expect_cellUniform]
  exact (expect_uniform_cell_subtype J
    (fun m => binaryCenteredCellWord J word m s*binaryCenteredCellWord J word m t)).symm

theorem binaryCellCov_symm (J : Finset M) (word : M → Fin n → Bool) (s t : Fin n) :
    binaryCellCov J word s t = binaryCellCov J word t s := by
  unfold binaryCellCov centeredScalarCov
  simp only [mul_comm]

def binaryCellCovMatrix (J : Finset M) (word : M → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (binaryCellCov J word)

@[simp] theorem binaryCellCovMatrix_apply (J : Finset M) (word : M → Fin n → Bool) (s t : Fin n) :
    binaryCellCovMatrix J word s t = binaryCellCov J word s t := rfl

theorem binaryCellCov_diag (J : Finset M) (hJ : J.Nonempty)
    (word : M → Fin n → Bool) (t : Fin n) :
    binaryCellCov J word t t = cellSymbolPMF J word t true*(1-cellSymbolPMF J word t true) := by
  let a := cellSymbolPMF J word t true
  have hp := cellUniform_isPMF J hJ
  have hmean := binaryCenteredCellWord_mean J hJ word t
  change expect (cellUniform J) (fun m => binaryValue (word m t)-a) = 0 at hmean
  rw [expect_sub,expect_const hp] at hmean
  have hmean' := sub_eq_zero.mp hmean
  have he : (fun m => (binaryValue (word m t)-a)*(binaryValue (word m t)-a)) =
      (fun m => (1-2*a)*binaryValue (word m t)+a^2) := by
    funext m
    cases word m t <;> simp [binaryValue] <;> ring
  change expect (cellUniform J) (fun m => (binaryValue (word m t)-a)*(binaryValue (word m t)-a)) =
    a*(1-a)
  rw [he,expect_add,expect_const_mul,expect_const hp,hmean']
  ring

private theorem binaryCellCov_diag_nonneg (J : Finset M) (hJ : J.Nonempty)
    (word : M → Fin n → Bool) (t : Fin n) : 0 ≤ binaryCellCov J word t t := by
  rw [binaryCellCov_diag J hJ]
  have hp := cellSymbolPMF_isPMF hJ word t
  exact mul_nonneg (hp.nonneg true) (sub_nonneg.mpr (hp.le_one true))

theorem binaryCellCov_diag_le_quarter (J : Finset M) (hJ : J.Nonempty)
    (word : M → Fin n → Bool) (t : Fin n) : binaryCellCov J word t t ≤ 1/4 := by
  rw [binaryCellCov_diag J hJ]
  nlinarith only [sq_nonneg (cellSymbolPMF J word t true-1/2)]

private theorem binaryCellCov_row_energy (J : Finset M) (hJ : J.Nonempty)
    (word : M → Fin n → Bool) {b : ℝ} (hb : 0 ≤ b)
    (hm : ∀ t, expect (uniformPMF J) (fun m => binaryCellVector J word m t) = 0)
    (hv : ∀ v, variance (uniformPMF J) (fun m => ⟪v,binaryCellVector J word m⟫_ℝ) ≤ b*‖v‖^2)
    (i : Fin n) : (∑ j, (binaryCellCov J word i j)^2) ≤ b*binaryCellCov J word i i := by
  let : Nonempty J := hJ.coe_sort
  have he : finiteCovariance (uniformPMF J) (fun m t => binaryCellVector J word m t) =
      (binaryCellCov J word : Matrix (Fin n) (Fin n) ℝ) := by
    ext s t
    simp [finiteCovariance,hm,binaryCellCov_subtype J word]
  have h := covariance_column_energy (uniformPMF_isPMF : IsPMF (uniformPMF J))
    (binaryCellVector J word) hb hv i
  dsimp only at h
  rw [he] at h
  simpa only [binaryCellCov_symm J word i] using h

private theorem binaryCellCov_op_bound (J : Finset M) (hJ : J.Nonempty)
    (word : M → Fin n → Bool) {b : ℝ} (hb : 0 ≤ b)
    (hLin : ∀ u : Fin n → ℝ,
      expect (uniformPMF J) (fun m => (∑ t, u t*binaryCellVector J word m t)^2) ≤ b*∑ t, (u t)^2) :
    ‖binaryCellCovMatrix J word‖ ≤ b := by
  let : Nonempty J := hJ.coe_sort
  let A : Matrix J (Fin n) ℝ := fun m t => Real.sqrt (uniformPMF J m)*binaryCellVector J word m t
  have hp : IsPMF (uniformPMF J) := uniformPMF_isPMF
  have hnorm (v : EuclideanSpace ℝ (Fin n)) : ‖matrixImage A v‖^2 =
      expect (uniformPMF J) (fun m => (∑ t, v t*binaryCellVector J word m t)^2) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    unfold expect
    apply sum_congr rfl
    intro m _
    change (∑ t, (Real.sqrt (uniformPMF J m)*binaryCellVector J word m t)*v t)^2 = _
    have he : (∑ t, (Real.sqrt (uniformPMF J m)*binaryCellVector J word m t)*v t) =
        Real.sqrt (uniformPMF J m)*(∑ t, v t*binaryCellVector J word m t) := by
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by ring
    rw [he,mul_pow,Real.sq_sqrt (hp.nonneg m),mul_comm]
  have hA : ‖A‖ ≤ Real.sqrt b := by
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg b)
    intro v
    change ‖matrixImage A v‖ ≤ Real.sqrt b*‖v‖
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg b) (norm_nonneg _))
    rw [hnorm,mul_pow,Real.sq_sqrt hb,EuclideanSpace.real_norm_sq_eq]
    exact hLin (fun t => v t)
  have hGram : binaryCellCovMatrix J word = Aᴴ*A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext s t
    rw [binaryCellCovMatrix_apply,Matrix.mul_apply,binaryCellCov_subtype J word s t]
    unfold expect
    apply sum_congr rfl
    intro m _
    change _ = (Real.sqrt (uniformPMF J m)*binaryCellVector J word m s)*
      (Real.sqrt (uniformPMF J m)*binaryCellVector J word m t)
    rw [show (Real.sqrt (uniformPMF J m)*binaryCellVector J word m s)*
      (Real.sqrt (uniformPMF J m)*binaryCellVector J word m t) =
      (binaryCellVector J word m s*binaryCellVector J word m t)*
        (Real.sqrt (uniformPMF J m))^2 by ring,Real.sq_sqrt (hp.nonneg m)]
  rw [hGram,Matrix.l2_opNorm_conjTranspose_mul_self,← pow_two]
  exact (pow_le_pow_left₀ (norm_nonneg _) hA 2).trans_eq (Real.sq_sqrt hb)

def binaryCellOffDiag (J : Finset M) (word : M → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  binaryCellCovMatrix J word-diagonal fun t => binaryCellCov J word t t

theorem binaryCellOffDiag_apply (J : Finset M) (word : M → Fin n → Bool) (s t : Fin n) :
    binaryCellOffDiag J word s t = if s=t then 0 else binaryCellCov J word s t := by
  by_cases he : s=t
  · subst t
    simp [binaryCellOffDiag,Matrix.sub_apply]
  · simp [binaryCellOffDiag,Matrix.sub_apply,he]

/-- The moment and covariance premises used for the cubic output statistic.
Here `b` is twice the MGF constant from the indicator cell. -/
structure BinaryCellMomentBounds (J : Finset M) (word : M → Fin n → Bool) (b T : ℝ) : Prop where
  centered : ∀ t, expect (uniformPMF J) (fun m => binaryCellVector J word m t) = 0
  abs_le_one : ∀ t m, |binaryCellVector J word m t| ≤ 1
  linear_second : ∀ u : Fin n → ℝ,
    expect (uniformPMF J) (fun m => (∑ t, u t*binaryCellVector J word m t)^2) ≤ b*∑ t, (u t)^2
  linear_fourth : ∀ u : Fin n → ℝ,
    expect (uniformPMF J) (fun m => (∑ t, u t*binaryCellVector J word m t)^4) ≤ 16*b^2*(∑ t, (u t)^2)^2
  quadratic_variance : ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q.IsSymm →
    variance (uniformPMF J) (fun m => quadEval Q (binaryCellVector J word m)) ≤ T*quadFrobSq Q
  row_sq : ∀ i, (∑ j, (binaryCellCov J word i j)^2) ≤ b/4
  covariance_op : ‖binaryCellCovMatrix J word‖ ≤ b
  offDiag_op : ‖binaryCellOffDiag J word‖ ≤ 2*b

theorem binaryCellMomentBounds (J : Finset M) (hJ : J.Nonempty)
    (word : M → Fin n → Bool) (p : Fin n → Bool → ℝ) {β T : ℝ} (hβ : 0 ≤ β)
    (hmgf : CellMGF β J (centeredIndicatorStack word p))
    (hquad : quadStable T J (centeredIndicatorStack word p))
    (hcov : CellCovBound β J (centeredIndicatorStack word p)) :
    BinaryCellMomentBounds J word (2*β) T := by
  let : Nonempty J := hJ.coe_sort
  let Z := binaryCellVector J word
  let b := 2*β
  have hb : 0 ≤ b := by dsimp [b]; positivity
  obtain ⟨h,hv⟩ := binaryCellVector_bounds J hJ word p hmgf hquad hcov
  have hCenter : meanVec (uniformPMF J) Z = 0 := by
    ext i
    exact h.centered i
  have hInner (u : Fin n → ℝ) (m : J) :
      ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)), Z m⟫_ℝ = ∑ t, u t*Z m t := by
    simp [PiLp.inner_apply,RCLike.inner_apply,mul_comm]
  have hNorm (u : Fin n → ℝ) : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖^2 = ∑ t, (u t)^2 :=
    EuclideanSpace.real_norm_sq_eq _
  have hSecond (u : Fin n → ℝ) :
      expect (uniformPMF J) (fun m => (∑ t, u t*Z m t)^2) ≤ b*∑ t, (u t)^2 := by
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
    have h' := hv v
    change variance (uniformPMF J) (fun m => ⟪v,Z m⟫_ℝ) ≤ b*‖v‖^2 at h'
    unfold variance at h'
    rw [expect_innerVec,hCenter,inner_zero_right] at h'
    simpa only [sub_zero,hInner u,hNorm u,v] using h'
  have hFourth (u : Fin n → ℝ) :
      expect (uniformPMF J) (fun m => (∑ t, u t*Z m t)^4) ≤ 16*b^2*(∑ t, (u t)^2)^2 := by
    let f (m : J) := ∑ t, u t*Z m t
    have hw : 0 ≤ β*∑ t, (u t)^2 := mul_nonneg hβ (sum_nonneg fun _ _ => sq_nonneg _)
    refine (finite_fourthMoment_le_of_mgf uniformPMF_isPMF f hw ?_).trans ?_
    · intro c
      have he (m : J) : ⟪(WithLp.toLp 2 (fun t => c*u t) : EuclideanSpace ℝ (Fin n)),Z m⟫_ℝ = c*f m := by
        change _ = c*∑ t, u t*Z m t
        rw [hInner,mul_sum]
        exact sum_congr rfl fun t _ => by ring
      have hn : ‖(WithLp.toLp 2 (fun t => c*u t) : EuclideanSpace ℝ (Fin n))‖^2 =
          c^2*(∑ t, (u t)^2) := by rw [hNorm,mul_sum]; simp_rw [mul_pow]
      have hm := h.mgf (WithLp.toLp 2 (fun t => c*u t))
      change expect (uniformPMF J) (fun m => Real.exp
        ⟪(WithLp.toLp 2 (fun t => c*u t) : EuclideanSpace ℝ (Fin n)),Z m⟫_ℝ) ≤ _ at hm
      simp_rw [he] at hm
      rw [hn] at hm
      exact hm.trans_eq (by congr 1; ring)
    · dsimp [b]
      nlinarith only [sq_nonneg (β*(∑ t, (u t)^2))]
  have hRow i := binaryCellCov_row_energy J hJ word hb h.centered hv i
  have hOp := binaryCellCov_op_bound J hJ word hb hSecond
  refine ⟨h.centered,(fun t m => binaryCenteredCellWord_abs_le_one J hJ word m.val t),
    hSecond,hFourth,h.quadratic_variance,?_,hOp,?_⟩
  · intro i
    exact (hRow i).trans ((mul_le_mul_of_nonneg_left (binaryCellCov_diag_le_quarter J hJ word i) hb).trans_eq
      (by ring))
  · have hDiag : ‖(diagonal fun t => binaryCellCov J word t t : Matrix (Fin n) (Fin n) ℝ)‖ ≤ b := by
      rw [Matrix.l2_opNorm_diagonal]
      have hDiag' (i : Fin n) : ‖binaryCellCov J word i i‖ ≤ b := by
        have h₀ := binaryCellCov_diag_nonneg J hJ word i
        rw [Real.norm_eq_abs,abs_of_nonneg h₀]
        rcases h₀.eq_or_lt with hz | hz
        · rw [← hz]
          exact hb
        · have hself : (binaryCellCov J word i i)^2 ≤ ∑ j, (binaryCellCov J word i j)^2 :=
            single_le_sum (fun j _ => sq_nonneg (binaryCellCov J word i j)) (mem_univ i)
          have he := hself.trans (hRow i)
          apply le_of_mul_le_mul_right _ hz
          simpa only [pow_two] using he
      exact (pi_norm_le_iff_of_nonneg (x := fun i : Fin n => binaryCellCov J word i i) hb).2 hDiag'
    unfold binaryCellOffDiag
    calc
      _ ≤ ‖binaryCellCovMatrix J word‖ + ‖(diagonal fun t => binaryCellCov J word t t :
          Matrix (Fin n) (Fin n) ℝ)‖ := norm_sub_le _ _
      _ ≤ b+b := add_le_add hOp hDiag
      _ = 2*b := by ring

theorem binaryCellMomentBounds_of_partition [DecidableEq M]
    (P : Finpartition (univ : Finset M)) {word : M → Fin n → Bool}
    {p : Fin n → Bool → ℝ} {L : M → Fin 2 → ℝ} {KH KΦ : ℝ}
    (hP : CodebookPartitionBounds n word p L KH KΦ P) {J : Finset M} (hJ : J ∈ P.parts) :
    BinaryCellMomentBounds J word (2*rectBeta n) ((n:ℝ)^(3/4:ℝ)) :=
  binaryCellMomentBounds J (P.nonempty_of_mem_parts hJ) word p (by unfold rectBeta; positivity)
    (hP.mgf_bound J hJ) (hP.variance_bound J hJ) (hP.covariance_bound J hJ)

end
end DMMAC
