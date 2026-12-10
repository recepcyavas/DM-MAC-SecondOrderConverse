import DMMACProof.ChannelRowProjection
import DMMACProof.OutputNoiseVariance

/-! Pull back the quadratic form through the channel, holding one user's word fixed. -/
namespace DMMAC
open InfoTheory Matrix
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ}

def rowMatrix (R : Fin n → X → Y → ℝ) : Matrix (Fin n × Y) (Fin n × X) ℝ :=
  Matrix.of fun i j => if i.1 = j.1 then R i.1 j.2 i.2 else 0

private def rowImage (R : Fin n → X → Y → ℝ) (z : EuclideanSpace ℝ (Fin n × X)) :
    EuclideanSpace ℝ (Fin n × Y) :=
  WithLp.toLp 2 ((rowMatrix R).mulVec (fun i => z i))

private theorem rowImage_apply (R : Fin n → X → Y → ℝ) (z : EuclideanSpace ℝ (Fin n × X))
    (i : Fin n × Y) : rowImage R z i = ∑ x, R i.1 x i.2 * z (i.1,x) := by
  unfold rowImage mulVec dotProduct
  simp [rowMatrix, Fintype.sum_prod_type, sum_ite_irrel, ite_mul]

private theorem rowMatrix_transpose_apply (R : Fin n → X → Y → ℝ)
    (v : EuclideanSpace ℝ (Fin n × Y)) (i : Fin n × X) :
    ((rowMatrix R)ᵀ.mulVec (fun a => v a)) i = rowTest R v i := by
  unfold mulVec dotProduct rowTest
  simp [rowMatrix, Fintype.sum_prod_type, sum_ite_irrel, ite_mul]

private theorem rowImage_inner (R : Fin n → X → Y → ℝ)
    (v : EuclideanSpace ℝ (Fin n × Y)) (z : EuclideanSpace ℝ (Fin n × X)) :
    ⟪v,rowImage R z⟫_ℝ = ⟪rowTest R v,z⟫_ℝ := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
  change dotProduct ((rowMatrix R).mulVec (fun a => z a)) (fun i => v i) = _
  rw [dotProduct_comm,dotProduct_mulVec]
  rw [show (fun i => v i) ᵥ* rowMatrix R = (rowMatrix R)ᵀ *ᵥ (fun i => v i) from
    by rw [← vecMul_transpose,transpose_transpose]]
  simp [dotProduct,rowMatrix_transpose_apply,mul_comm]

private theorem quadEval_rowImage (R : Fin n → X → Y → ℝ)
    (Q : Matrix (Fin n × Y) (Fin n × Y) ℝ) (z : EuclideanSpace ℝ (Fin n × X)) :
    quadEval Q (rowImage R z) = quadEval ((rowMatrix R)ᵀ * Q * rowMatrix R) z := by
  simp only [quadEval_eq_dotProduct_mulVec]
  let C := rowMatrix R
  let x : Fin n × X → ℝ := fun i => z i
  change (C.mulVec x) ⬝ᵥ (Q.mulVec (C.mulVec x)) = x ⬝ᵥ (((Cᵀ*Q)*C).mulVec x)
  calc
    _ = (x ᵥ* Cᵀ) ⬝ᵥ (Q *ᵥ (C *ᵥ x)) := by rw [vecMul_transpose]
    _ = x ⬝ᵥ (Cᵀ *ᵥ (Q *ᵥ (C *ᵥ x))) := (dotProduct_mulVec _ _ _).symm
    _ = _ := by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]


private def frobSq {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j)^2

private theorem frobSq_transpose {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) :
    frobSq Aᵀ = frobSq A := sum_comm

private theorem frobSq_mul_rows {I : Type*} [Fintype I]
    (R : Fin n → X → Y → ℝ) (hR : ∀ t x, IsPMF (R t x)) (A : Matrix I (Fin n × Y) ℝ) :
    frobSq (A * rowMatrix R) ≤ (Fintype.card X:ℝ) * frobSq A := by
  unfold frobSq
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let v : EuclideanSpace ℝ (Fin n × Y) := WithLp.toLp 2 (A i)
  have h := rowTest_norm_le R hR v
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at h
  convert h using 1
  apply sum_congr rfl
  intro j _
  congr 1
  rw [← rowMatrix_transpose_apply]
  simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm,v]

private theorem quadFrobSq_eq_frobSq {I : Type*} [Fintype I] (A : Matrix I I ℝ) :
    quadFrobSq A = frobSq A := Fintype.sum_prod_type _

private theorem quadFrobSq_pullback (R : Fin n → X → Y → ℝ) (hR : ∀ t x, IsPMF (R t x))
    (Q : Matrix (Fin n × Y) (Fin n × Y) ℝ) :
    quadFrobSq ((rowMatrix R)ᵀ * Q * rowMatrix R) ≤ (Fintype.card X:ℝ)^2 * quadFrobSq Q := by
  let C := rowMatrix R
  have hleft (A : Matrix (Fin n × Y) (Fin n × Y) ℝ) :
      frobSq (Cᵀ * A) ≤ (Fintype.card X:ℝ) * frobSq A := by
    have h := frobSq_mul_rows R hR Aᵀ
    have ht : (Cᵀ*A)ᵀ = Aᵀ*C := by rw [transpose_mul,transpose_transpose]
    rwa [← ht,frobSq_transpose,frobSq_transpose] at h
  rw [quadFrobSq_eq_frobSq,quadFrobSq_eq_frobSq]
  change frobSq ((Cᵀ*Q)*C) ≤ _ * frobSq Q
  calc
    _ ≤ (Fintype.card X:ℝ) * frobSq (Cᵀ*Q) := frobSq_mul_rows R hR _
    _ ≤ (Fintype.card X:ℝ) * ((Fintype.card X:ℝ)*frobSq Q) :=
      mul_le_mul_of_nonneg_left (hleft Q) (by positivity)
    _ = _ := by ring

variable {M : Type*} [Fintype M]

/-- The affine representation in Appendix B, with its constant given by the averaged rows. -/
private theorem centeredChannelRows_affine (J : Finset M) (hJ : J.Nonempty)
    (word : M → Fin n → X) (p : Fin n → X → ℝ) (q : Fin n → Y → ℝ)
    (R : Fin n → X → Y → ℝ) (m : M) :
    let A := centeredIndicatorStack word p
    let r := cellSymbolPMF J word
    let a := centeredChannelRows (fun t y => ∑ x, r t x * R t x y) q
    centeredChannelRows (fun t => R t (word m t)) q = a + rowImage R (A m - cellMean J A) := by
  dsimp only
  rw [centered_residual_eq _ hJ]
  ext i
  change _ = _ + rowImage R _ i
  rw [rowImage_apply]
  simp [centeredChannelRows,centeredIndicatorStack,mul_sub,mul_ite,sum_sub_distrib,mul_comm]

private theorem variance_add_const {M : Type*} [Fintype M] {p : M → ℝ}
    (hp : IsPMF p) (f : M → ℝ) (a : ℝ) :
    variance p (fun x => a + f x) = variance p f := by
  unfold variance
  rw [expect_add,expect_const hp]
  congr 1
  funext x
  ring

private theorem variance_add_le {M : Type*} [Fintype M] {p : M → ℝ}
    (hp : IsPMF p) (f g : M → ℝ) :
    variance p (fun x => f x + g x) ≤ 2*variance p f + 2*variance p g := by
  let F := fun x => (f x - expect p f)
  let G := fun x => (g x - expect p g)
  have eq : (fun x => f x + g x - expect p (fun y => f y + g y)) = fun x => F x + G x := by
    rw [expect_add]
    funext x
    dsimp [F,G]
    ring
  unfold variance
  change (expect p (fun x => ((fun y => f y + g y - expect p (fun z => f z + g z)) x)^2)) ≤ _
  rw [eq]
  calc
    _ ≤ expect p (fun x => 2*(F x)^2 + 2*(G x)^2) := expect_mono hp.nonneg
      (fun x => by nlinarith only [sq_nonneg (F x-G x)])
    _ = _ := by rw [expect_add,expect_const_mul,expect_const_mul]


/-- Conditional variance when only one user's word varies. -/
theorem channelRow_quadratic_variance (J : Finset M) (hJ : J.Nonempty)
    (word : M → Fin n → X) (p : Fin n → X → ℝ) (q : Fin n → Y → ℝ)
    (R : Fin n → X → Y → ℝ) (hR : ∀ t x, IsPMF (R t x)) (hq : ∀ t, IsPMF (q t))
    (Q : Matrix (Fin n × Y) (Fin n × Y) ℝ) (hQ : Q.IsSymm)
    {β T : ℝ} (hβ : 0 ≤ β) (hT : 0 ≤ T)
    (hc : CellCovBound β J (centeredIndicatorStack word p))
    (hv : quadStable T J (centeredIndicatorStack word p)) :
    variance (cellUniform J) (fun m => quadEval Q
      (centeredChannelRows (fun t => R t (word m t)) q)) ≤
      2*T*(Fintype.card X:ℝ)^2*quadFrobSq Q +
      32*(Fintype.card X:ℝ)*β*(n:ℝ)*‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖^2 := by
  let A := centeredIndicatorStack word p
  let Z := fun m => A m - cellMean J A
  let r := cellSymbolPMF J word
  let a := centeredChannelRows (fun t y => ∑ x, r t x * R t x y) q
  let C := rowMatrix R
  let P := Cᵀ * Q * C
  let w := Matrix.toEuclideanCLM (𝕜 := ℝ) Q a
  let u := rowTest R w
  let f := fun m => quadEval P (Z m)
  let g := fun m => 2*⟪u,Z m⟫_ℝ
  let μ := cellUniform J
  have hμ : IsPMF μ := cellUniform_isPMF J hJ
  have hs : P.IsSymm := by
    unfold Matrix.IsSymm
    rw [transpose_mul,transpose_mul,transpose_transpose,hQ.eq,← Matrix.mul_assoc]
  have hval (m : M) : quadEval Q (centeredChannelRows (fun t => R t (word m t)) q) =
      quadEval Q a + (f m + g m) := by
    have ha := centeredChannelRows_affine J hJ word p q R m
    change centeredChannelRows (fun t => R t (word m t)) q = a + rowImage R (Z m) at ha
    rw [ha]
    have h := quadEval_add_of_symm Q hQ a (rowImage R (Z m))
    change _ - _ = 2*⟪w,rowImage R (Z m)⟫_ℝ + _ at h
    rw [rowImage_inner,quadEval_rowImage] at h
    change _ - _ = g m + f m at h
    linarith only [h]
  have hf : variance μ f ≤ T*((Fintype.card X:ℝ)^2 * quadFrobSq Q) := by
    have h : variance μ f ≤ T*quadFrobSq P := by
      unfold variance
      rw [expect_cellUniform,expect_cellUniform]
      exact hv P hs
    exact h.trans (mul_le_mul_of_nonneg_left (quadFrobSq_pullback R hR Q) hT)
  have ha : ‖a‖^2 ≤ 2*(n:ℝ) := by
    apply centeredChannelRows_norm_sq_le _ hq
    intro t
    have hr := cellSymbolPMF_isPMF hJ word t
    refine ⟨fun y => sum_nonneg fun x _ => mul_nonneg (hr.nonneg _) ((hR t x).nonneg _),?_⟩
    rw [sum_comm]
    simp only [← mul_sum,(hR t _).sum_eq_one,mul_one]
    exact hr.sum_eq_one
  have hws : ‖w‖^2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖^2 * (2*(n:ℝ)) := by
    have h := (sq_le_sq₀ (norm_nonneg w) (mul_nonneg (norm_nonneg _) (norm_nonneg a))).2
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) Q).le_opNorm a)
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
  have hg : variance μ g ≤ 4*(2*β*‖u‖^2) := by
    rw [variance_eq hμ]
    apply (sub_le_self _ (sq_nonneg (expect μ g))).trans
    rw [show (fun m => (g m)^2) = fun m => 4*(centeredProj J A u m)^2 by
      funext m
      change (2*⟪u,A m-cellMean J A⟫_ℝ)^2 = _
      unfold centeredProj
      ring,expect_const_mul,expect_cellUniform]
    exact mul_le_mul_of_nonneg_left (hc u) (by norm_num)
  have hu : ‖u‖^2 ≤ (Fintype.card X:ℝ) *
      (‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖^2 * (2*(n:ℝ))) :=
    (rowTest_norm_le R hR w).trans (mul_le_mul_of_nonneg_left hws (by positivity))
  simp_rw [hval]
  rw [variance_add_const hμ]
  have hgent := mul_le_mul_of_nonneg_left hu (show 0 ≤ 8*β by positivity)
  linarith only [variance_add_le hμ f g,hf,hg,hgent]


end
end DMMAC
