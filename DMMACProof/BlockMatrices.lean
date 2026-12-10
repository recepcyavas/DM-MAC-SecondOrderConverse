import DMMACProof.QuadraticNotation

/-! Matrix compression and the removal of diagonal time blocks in Section III-B. -/
namespace DMMAC
open Finset Matrix
open scoped BigOperators
noncomputable section

variable {T I : Type*}

/-- Keep one coordinate of each block, using the same coordinates for rows and columns. -/
def pickMatrix (Q : Matrix (T × I) (T × I) ℝ) (k : T → I) : Matrix T T ℝ :=
  Q.submatrix (fun t => (t,k t)) (fun t => (t,k t))

theorem pickMatrix_symm {Q : Matrix (T × I) (T × I) ℝ} (hQ : Q.IsSymm) (k : T → I) :
    (pickMatrix Q k).IsSymm := hQ.submatrix _

theorem pickMatrix_zero_diag {Q : Matrix (T × I) (T × I) ℝ}
    (hz : ∀ t i j, Q (t,i) (t,j) = 0) (k : T → I) (t : T) :
    pickMatrix Q k t t = 0 := hz t _ _

def timeBlock (Q : Matrix (T × I) (T × I) ℝ) (s t : T) : Matrix I I ℝ :=
  Matrix.of (fun i j => Q (s,i) (t,j))

/-- Set the entire diagonal block to zero, including distinct symbols at the same time. -/
def offBlock [DecidableEq T] (Q : Matrix (T × I) (T × I) ℝ) : Matrix (T × I) (T × I) ℝ :=
  Matrix.of (fun u v => if u.1 = v.1 then 0 else Q u v)

@[simp] theorem offBlock_same [DecidableEq T] (Q : Matrix (T × I) (T × I) ℝ) (t : T) (i j : I) :
    offBlock Q (t,i) (t,j) = 0 := by simp [offBlock]

theorem offBlock_symm [DecidableEq T] {Q : Matrix (T × I) (T × I) ℝ} (hQ : Q.IsSymm) :
    (offBlock Q).IsSymm := by
  ext a b
  by_cases h : a.1 = b.1
  · simp [offBlock, h, Matrix.transpose_apply]
  · simp [offBlock, h, Ne.symm h, Matrix.transpose_apply, hQ.apply]

variable [Fintype T] [Fintype I]

theorem pickMatrix_frobSq_le (Q : Matrix (T × I) (T × I) ℝ) (k : T → I) :
    quadFrobSq (pickMatrix Q k) ≤ quadFrobSq Q := by
  classical
  unfold quadFrobSq
  simp only [Fintype.sum_prod_type, pickMatrix, Matrix.submatrix_apply]
  apply sum_le_sum
  intro t _
  calc
    _ ≤ ∑ s, ∑ j, Q (t,k t) (s,j) ^ 2 := sum_le_sum (fun s _ =>
      single_le_sum (f := fun j => Q (t,k t) (s,j)^2) (fun j _ => sq_nonneg _) (mem_univ (k s)))
    _ ≤ ∑ i, ∑ s, ∑ j, Q (t,i) (s,j)^2 :=
      single_le_sum (f := fun i => ∑ s, ∑ j, Q (t,i) (s,j)^2)
        (fun i _ => sum_nonneg fun s _ => sum_nonneg fun j _ => sq_nonneg _) (mem_univ (k t))

private def insertCoordinates [DecidableEq I] (k : T → I) (x : EuclideanSpace ℝ T) :
    EuclideanSpace ℝ (T × I) :=
  WithLp.toLp 2 (fun p => if p.2 = k p.1 then x p.1 else 0)

private theorem insertCoordinates_norm [DecidableEq I] (k : T → I) (x : EuclideanSpace ℝ T) :
    ‖insertCoordinates k x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, insertCoordinates]
  apply sum_congr rfl
  intro t _
  simp

/-- The compression is a contraction for the Euclidean operator norm. -/
theorem pickMatrix_opNorm_le [DecidableEq T] [DecidableEq I]
    (Q : Matrix (T × I) (T × I) ℝ) (k : T → I) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (pickMatrix Q k)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖ := by
  let F := Matrix.toEuclideanCLM (𝕜 := ℝ) Q
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let y := F (insertCoordinates k x)
  have coord (t : T) : (Matrix.toEuclideanCLM (𝕜 := ℝ) (pickMatrix Q k) x) t = y (t,k t) := by
    change (∑ s, Q (t,k t) (s,k s) * x s) =
      ∑ v : T × I, Q (t,k t) v * (if v.2 = k v.1 then x v.1 else 0)
    simp [Fintype.sum_prod_type, mul_ite]
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (pickMatrix Q k) x‖ ≤ ‖y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    apply sum_le_sum
    intro t _
    rw [coord]
    exact single_le_sum (f := fun i => (y (t,i))^2) (fun _ _ => sq_nonneg _) (mem_univ (k t))
  exact hnorm.trans ((F.le_opNorm _).trans_eq (congrArg (fun z => ‖F‖ * z) (insertCoordinates_norm k x)))

theorem quadPair_offBlock_self [DecidableEq T] (Q : Matrix (T × I) (T × I) ℝ) :
    quadPair (offBlock Q) Q = quadFrobSq (offBlock Q) := by
  unfold quadPair quadFrobSq
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  by_cases h : a.1 = b.1 <;> simp [offBlock,h,pow_two]

theorem quadFrobSq_blocks (Q : Matrix (T × I) (T × I) ℝ) :
    quadFrobSq Q = ∑ s, ∑ t, quadFrobSq (timeBlock Q s t) := by
  simp only [quadFrobSq, Fintype.sum_prod_type, timeBlock, Matrix.of_apply]
  apply sum_congr rfl
  intro s _
  exact sum_comm

theorem quadFrobSq_offBlock_eq_sum [DecidableEq T] (Q : Matrix (T × I) (T × I) ℝ) :
    quadFrobSq (offBlock Q) = ∑ s, ∑ t ∈ univ.erase s, quadFrobSq (timeBlock Q s t) := by
  rw [quadFrobSq_blocks]
  apply sum_congr rfl
  intro s _
  rw [← sum_erase_add _ _ (mem_univ s)]
  have hdiag : quadFrobSq (timeBlock (offBlock Q) s s) = 0 := by
    simp [quadFrobSq,timeBlock]
  rw [hdiag,add_zero]
  apply sum_congr rfl
  intro t ht
  have hst := Ne.symm (ne_of_mem_erase ht)
  simp [timeBlock,offBlock,hst]

/-- The bilinear summand at a pair of times in (91). -/
def blockTerm (Q : Matrix (T × I) (T × I) ℝ) (x : EuclideanSpace ℝ (T × I)) (s t : T) : ℝ :=
  ∑ i, ∑ j, Q (s,i) (t,j) * (x (s,i) * x (t,j))

theorem quadEval_blocks (Q : Matrix (T × I) (T × I) ℝ) (x : EuclideanSpace ℝ (T × I)) :
    quadEval Q x = ∑ s, ∑ t, blockTerm Q x s t := by
  simp only [quadEval, quadPair, quadOuter, Matrix.of_apply, Fintype.sum_prod_type, blockTerm]
  apply sum_congr rfl
  intro s _
  exact sum_comm

theorem quadEval_offBlock_eq_sum [DecidableEq T] (Q : Matrix (T × I) (T × I) ℝ)
    (x : EuclideanSpace ℝ (T × I)) :
    quadEval (offBlock Q) x = ∑ s, ∑ t ∈ univ.erase s, blockTerm Q x s t := by
  rw [quadEval_blocks]
  apply sum_congr rfl
  intro s _
  rw [← sum_erase_add _ _ (mem_univ s)]
  have hdiag : blockTerm (offBlock Q) x s s = 0 := by simp [blockTerm]
  rw [hdiag,add_zero]
  apply sum_congr rfl
  intro t ht
  simp [blockTerm, offBlock, Ne.symm (ne_of_mem_erase ht)]

theorem quadFrobSq_offBlock_le [DecidableEq T] (Q : Matrix (T × I) (T × I) ℝ) :
    quadFrobSq (offBlock Q) ≤ quadFrobSq Q := by
  unfold quadFrobSq
  apply sum_le_sum
  rintro ⟨a,b⟩ _
  by_cases h : a.1 = b.1 <;> simp [offBlock, h, sq_nonneg]

end
end DMMAC
