import DMMACProof.BinaryDensityDecomposition
import DMMACProof.AdderFixedInteraction

/-! Two second-moment estimates for the binary interaction. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

section Tables

theorem densityTableMean_abs_diff {Y : Type*} [Fintype Y] [Nonempty Y]
    {n : ℕ} (W : Channel Bool Bool Y) (f g : Fin n → Bool → Bool → Y → ℝ)
    (t : Fin n) (a b : Bool) {D : ℝ} (h : ∀ y, |f t a b y-g t a b y| ≤ D) :
    |densityTableMean W f t a b-densityTableMean W g t a b| ≤ D := by
  let p := W.transition (a,b)
  have hp : IsPMF p := W.stochastic _
  change |expect p (f t a b)-expect p (g t a b)| ≤ D
  rw [← expect_sub,abs_le]
  constructor
  · rw [← expect_const hp (-D)]
    exact expect_mono hp.nonneg (fun y => (abs_le.mp (h y)).1)
  · rw [← expect_const hp D]
    exact expect_mono hp.nonneg (fun y => (abs_le.mp (h y)).2)

theorem binaryTableCross_abs_diff (H K : Bool → Bool → ℝ) {D : ℝ}
    (h : ∀ a b, |H a b-K a b| ≤ D) :
    |binaryTableCross H-binaryTableCross K| ≤ 4*D := by
  rw [abs_le]
  have h₁ := abs_le.mp (h true true)
  have h₂ := abs_le.mp (h true false)
  have h₃ := abs_le.mp (h false true)
  have h₄ := abs_le.mp (h false false)
  unfold binaryTableCross
  constructor <;> linarith

end Tables

section Moment
variable {A B : Type*} [Fintype A] [Fintype B] {n : ℕ}

/-- The interaction formed with a scalar contrast at each time. -/
def binaryCellBilinear (J : Finset A) (K : Finset B)
    (x : A → Fin n → Bool) (y : B → Fin n → Bool) (d : Fin n → ℝ) (m : A × B) :=
  ∑ t, d t*binaryCenteredCellWord J x m.1 t*binaryCenteredCellWord K y m.2 t

theorem binaryCellBilinear_sub (J : Finset A) (K : Finset B)
    (x : A → Fin n → Bool) (y : B → Fin n → Bool) (d e : Fin n → ℝ) (m : A × B) :
    binaryCellBilinear J K x y d m-binaryCellBilinear J K x y e m =
      binaryCellBilinear J K x y (fun t => d t-e t) m := by
  unfold binaryCellBilinear
  rw [← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem binaryCellBilinear_sq_le (J : Finset A) (K : Finset B)
    (hJ : J.Nonempty) (hK : K.Nonempty)
    (x : A → Fin n → Bool) (y : B → Fin n → Bool) (d : Fin n → ℝ)
    {b T : ℝ} (hb : 0 ≤ b) (hm : BinaryCellMomentBounds K y b T) :
    expect (prodDist (cellUniform J) (cellUniform K))
      (fun m => (binaryCellBilinear J K x y d m)^2) ≤ b*∑ t, (d t)^2 := by
  rw [expect_prod_fst]
  have hU := cellUniform_isPMF J hJ
  rw [← expect_const hU (b*∑ t, (d t)^2)]
  apply expect_mono hU.nonneg
  intro a
  let v (t : Fin n) := d t*binaryCenteredCellWord J x a t
  have h := hm.linear_second v
  rw [expect_cellUniform,← expect_uniform_cell_subtype]
  refine (le_of_eq ?_).trans (h.trans ?_)
  · apply congrArg (expect (uniformPMF K))
    funext m
    unfold binaryCellBilinear v binaryCellVector
    rfl
  · apply mul_le_mul_of_nonneg_left _ hb
    apply sum_le_sum
    intro t _
    have h := binaryCenteredCellWord_abs_le_one J hJ x a t
    have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,one_pow] at ht
    dsimp [v]
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) ht

theorem binaryCellBilinear_sq_exact (J : Finset A) (K : Finset B)
    (x : A → Fin n → Bool) (y : B → Fin n → Bool) (d : Fin n → ℝ) :
    expect (prodDist (cellUniform J) (cellUniform K))
      (fun m => (binaryCellBilinear J K x y d m)^2) =
      ∑ s, ∑ t, d s*d t*binaryCellCov J x s t*binaryCellCov K y s t := by
  simp_rw [binaryCellBilinear,pow_two,sum_mul_sum,expect_sum]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  let f (a : A) := binaryCenteredCellWord J x a s*binaryCenteredCellWord J x a t
  let g (b : B) := binaryCenteredCellWord K y b s*binaryCenteredCellWord K y b t
  have he : (fun m : A × B =>
      (d s*binaryCenteredCellWord J x m.1 s*binaryCenteredCellWord K y m.2 s)*
        (d t*binaryCenteredCellWord J x m.1 t*binaryCenteredCellWord K y m.2 t)) =
      (fun m => (d s*d t)*(f m.1*g m.2)) := by
    funext m
    dsimp [f,g]
    ring
  rw [he,expect_const_mul,expect_prod_fst]
  simp_rw [expect_const_mul]
  rw [show (fun a => f a*expect (cellUniform K) g) =
    (fun a => expect (cellUniform K) g*f a) from funext fun _ => mul_comm _ _,expect_const_mul]
  change d s*d t*(expect (cellUniform K) g*expect (cellUniform J) f) = _
  unfold binaryCellCov centeredScalarCov
  dsimp [f,g]
  ring

private theorem binaryCellCov_diag_abs_le_one {M : Type*} [Fintype M] (L : Finset M) (hL : L.Nonempty)
    (w : M → Fin n → Bool) (t : Fin n) : |binaryCellCov L w t t| ≤ 1 := by
  rw [binaryCellCov_diag L hL]
  let p := cellSymbolPMF L w t
  have hp := cellSymbolPMF_isPMF hL w t
  change |p true*(1-p true)| ≤ 1
  have hp₀ := hp.nonneg true
  have hp₁ := hp.le_one true
  have hq := sub_nonneg.mpr hp₁
  rw [abs_of_nonneg (mul_nonneg hp₀ hq)]
  exact mul_le_mul_of_nonneg_right hp₁ hq |>.trans (by linarith only [hp₀])

theorem binaryCellBilinear_sq_le_correlation (J : Finset A) (K : Finset B)
    (hJ : J.Nonempty) (hK : K.Nonempty)
    (x : A → Fin n → Bool) (y : B → Fin n → Bool) (d : Fin n → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (h : ∀ t, |d t| ≤ D) :
    expect (prodDist (cellUniform J) (cellUniform K))
      (fun m => (binaryCellBilinear J K x y d m)^2) ≤
      D^2*((n:ℝ)+∑ s, ∑ t, |binaryCellOffDiag J x s t*binaryCellOffDiag K y s t|) := by
  rw [binaryCellBilinear_sq_exact,mul_add]
  let R := fun s t => binaryCellOffDiag J x s t*binaryCellOffDiag K y s t
  have hc₁ := binaryCellCov_diag_abs_le_one J hJ x
  have hc₂ := binaryCellCov_diag_abs_le_one K hK y
  have he (s t : Fin n) :
      d s*d t*binaryCellCov J x s t*binaryCellCov K y s t ≤
        (if t=s then D^2 else 0)+D^2*|R s t| := by
    have hd : |d s| * |d t| ≤ D^2 := (mul_le_mul (h s) (h t) (abs_nonneg _) hD).trans_eq (by ring)
    by_cases hst : t=s
    · subst t
      simp only [if_pos rfl,R,binaryCellOffDiag_apply,if_true,zero_mul,abs_zero,mul_zero,add_zero]
      refine (le_abs_self _).trans ?_
      simp only [abs_mul]
      exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (abs_nonneg _)) (hc₂ s)).trans
        ((mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hc₁ s)).trans hd)
    · simp only [if_neg hst,zero_add,R,binaryCellOffDiag_apply,
        if_neg (Ne.symm hst)]
      refine (le_abs_self _).trans ?_
      rw [show d s*d t*binaryCellCov J x s t*binaryCellCov K y s t =
        (d s*d t)*(binaryCellCov J x s t*binaryCellCov K y s t) by ring,abs_mul,abs_mul (d s)]
      exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  calc
    _ ≤ ∑ s, ∑ t, ((if t=s then D^2 else 0)+D^2*|R s t|) :=
      sum_le_sum (fun s _ => sum_le_sum fun t _ => he s t)
    _ = _ := by
      simp_rw [sum_add_distrib,← mul_sum]
      simp [R,mul_comm]

end Moment
end
end DMMAC
