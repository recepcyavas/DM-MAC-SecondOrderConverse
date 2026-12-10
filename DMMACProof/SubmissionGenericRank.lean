import DMMACProof.SubmissionGenericity
import DMMACProof.SubmissionGenericRankAlgebra
import Mathlib.Data.Fintype.EquivFin

/-! Almost-everywhere rank bounds in stochastic row coordinates. -/
namespace DMMAC.Genericity
open InfoTheory MeasureTheory Matrix Finset
open scoped BigOperators
open Classical
noncomputable section

variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O]

private theorem chart_entry_analytic (i : A × B) (y : Option O) (x : Coordinates A B O) :
    AnalyticAt ℝ (fun t => entry t i y) x := by
  cases y with
  | some j => exact (ContinuousLinearMap.proj (R := ℝ) (i,j)).analyticAt x
  | none =>
    change AnalyticAt ℝ (fun t : Coordinates A B O => 1-∑ j, t (i,j)) x
    exact analyticAt_const.sub (univ.analyticAt_fun_sum fun j _ =>
      (ContinuousLinearMap.proj (R := ℝ) (i,j)).analyticAt x)

private theorem chart_determinant {I : Type*} [Fintype I] [DecidableEq I]
    (M : Coordinates A B O → Matrix I I ℝ)
    (hM : ∀ i j x, AnalyticAt ℝ (fun t => M t i j) x)
    (hw : ∃ w, M w = 1) : ∀ᵐ x ∂volume, (M x).det ≠ 0 := by
  apply Literature.mityagin
  · intro x
    simp only [Matrix.det_apply']
    exact univ.analyticAt_fun_sum (fun σ _ =>
      analyticAt_const.mul (univ.analyticAt_fun_prod fun i _ => hM (σ i) i x))
  · obtain ⟨w,hw⟩ := hw
    exact ⟨w,by simp [hw]⟩

omit [Fintype A] [Fintype B] in
/-- All real row arrays of unit mass, including signed arrays, are
represented by the omitted-coordinate chart. -/
private theorem chart_represents (T : A × B → Option O → ℝ) (hT : ∀ i, ∑ y, T i y = 1) :
    ∃ x : Coordinates A B O, entry x = T := by
  refine ⟨fun z => T z.1 z.2,?_⟩
  funext i y
  cases y with
  | some _ => rfl
  | none =>
    have h := hT i
    rw [Fintype.sum_option] at h
    change 1-(∑ o, T i (some o)) = T i none
    linarith

private def basisRow {Y : Type*} (z y : Y) : ℝ := if z = y then 1 else 0

private theorem basisRow_mass {Y : Type*} [Fintype Y] (z : Y) : ∑ y, basisRow z y = 1 := by
  simp [basisRow]

/-- For at least |A||B| outputs, one exceptional set suffices for every
input law. In these dimensions the entire transition matrix has full row rank. -/
theorem ae_channelFullRank (hcard : Fintype.card (A × B) ≤ Fintype.card (Option O)) :
    ∀ᵐ x : Coordinates A B O ∂volume, Matrix.rank (entry x) =
      Fintype.card (A × B) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_iff_card_le.mpr hcard
  let M (x : Coordinates A B O) : Matrix (A × B) (A × B) ℝ := fun i j => entry x i (e j)
  have hw := chart_represents (fun i y => basisRow (e i) y) (fun i => basisRow_mass (e i))
  obtain ⟨w,hw⟩ := hw
  have hMw : M w = 1 := by
    ext i j
    simp [M,hw,Matrix.one_apply,basisRow]
  filter_upwards [chart_determinant M (fun i j x => chart_entry_analytic i (e j) x) ⟨w,hMw⟩] with x hx
  let T : Matrix (A × B) (Option O) ℝ := entry x
  have hl := T.rank_submatrix_le id e
  change (M x).rank ≤ T.rank at hl
  rw [Matrix.rank_of_det_ne_zero hx] at hl
  exact le_antisymm T.rank_le_card_height hl

variable [Nonempty A] [Nonempty B]

theorem ae_outputRank_all_marginals (hcard : Fintype.card (A × B) ≤ Fintype.card (Option O)) :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x, ∀ {p : A → ℝ} {q : B → ℝ},
      IsPMF p → IsPMF q → outputRankCondition (channel x hx) p q := by
  filter_upwards [ae_channelFullRank hcard] with x h
  exact fun hx _ _ hp hq => outputRank_of_jointRank (channel x hx) hp hq h

private def rows (T : A × B → Option O → ℝ) (p : A → ℝ) (q : B → ℝ) :
    Matrix (A ⊕ B) (Option O) ℝ := Sum.elim
      (fun i y => ∑ j, q j*T (i,j) y)
      (fun j y => ∑ i, p i*T (i,j) y)

/-- At the sharp output threshold a fixed pair of marginals has full stacked
rank almost everywhere. The null set in this statement is allowed to depend
on the pair. -/
theorem ae_outputRank_fixed_marginals {p : A → ℝ} {q : B → ℝ}
    (hp : IsPMF p) (hq : IsPMF q)
    (hcard : Fintype.card A + Fintype.card B - 1 ≤ Fintype.card (Option O)) :
    ∀ᵐ x : Coordinates A B O ∂volume, ∀ hx : valid x, outputRankCondition (channel x hx) p q := by
  obtain ⟨b₀,hb₀⟩ : ∃ b₀, q b₀ ≠ 0 := by
    by_contra! hh
    have := hq.sum_eq_one
    simp [hh] at this
  let J := A ⊕ {b : B // b ≠ b₀}
  have hJ : Fintype.card J = Fintype.card A + Fintype.card B - 1 := by
    have hs : Fintype.card {b : B // b ≠ b₀} = Fintype.card B - 1 := by
      simp
    change Fintype.card (A ⊕ {b : B // b ≠ b₀}) = _
    rw [Fintype.card_sum,hs]
    have := Fintype.card_pos (α := B)
    omega
  obtain ⟨e⟩ : Nonempty (J ↪ Option O) :=
    Function.Embedding.nonempty_iff_card_le.mpr (hJ.trans_le hcard)
  let ι : J → A ⊕ B := Sum.elim Sum.inl (fun b => Sum.inr b.1)
  let U (a : A) := basisRow (e (Sum.inl a))
  let Q (y : Option O) := ∑ a, p a*U a y
  let V₀ (b : B) : Option O → ℝ := if h : b = b₀ then Q else basisRow (e (Sum.inr ⟨b,h⟩))
  let D (y : Option O) := Q y - ∑ b, q b*V₀ b y
  let V (b : B) (y : Option O) := V₀ b y + if b=b₀ then D y / q b₀ else 0
  let T (i : A × B) (y : Option O) := U i.1 y + V i.2 y - Q y
  have hU (a : A) : ∑ y, U a y = 1 := basisRow_mass _
  have hQ : ∑ y, Q y = 1 := by
    dsimp [Q]
    rw [sum_comm]
    simp only [← mul_sum,hU,mul_one,hp.sum_eq_one]
  have hV₀ (b : B) : ∑ y, V₀ b y = 1 := by
    by_cases h : b=b₀ <;> simp [V₀,h,hQ,basisRow_mass]
  have hD : ∑ y, D y = 0 := by
    dsimp [D]
    rw [sum_sub_distrib,hQ,sum_comm]
    simp only [← mul_sum,hV₀,mul_one,hq.sum_eq_one,sub_self]
  have hV (b : B) : ∑ y, V b y = 1 := by
    by_cases h : b=b₀ <;> simp [V,h,sum_add_distrib,hV₀,← sum_div,hD]
  have hVT (y : Option O) : ∑ b, q b * V b y = Q y := by
    simp [V,mul_add,sum_add_distrib,mul_ite,D]
    field_simp
    ring
  have hT (i : A × B) : ∑ y, T i y = 1 := by
    simp [T,sum_add_distrib,sum_sub_distrib,hU,hV,hQ]
  obtain ⟨w,hw⟩ := chart_represents T hT
  let M (x : Coordinates A B O) := (rows (entry x) p q).submatrix ι e
  have hMw : M w = 1 := by
    ext i j
    change rows (entry w) p q (ι i) (e j) = _
    rw [hw]
    cases i with
    | inl a =>
      change (∑ b, q b*(U a (e j)+V b (e j)-Q (e j))) = _
      simp [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,hq.sum_eq_one,hVT,U,
        basisRow,Matrix.one_apply]
    | inr b =>
      change (∑ a, p a*(U a (e j)+V b.1 (e j)-Q (e j))) = _
      simp [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,hp.sum_eq_one,
        ← show Q (e j) = ∑ a, p a*U a (e j) from rfl,V,V₀,b.2,basisRow,Matrix.one_apply]
  have han (i j : J) (x : Coordinates A B O) : AnalyticAt ℝ (fun t => M t i j) x := by
    cases i with
    | inl a => exact univ.analyticAt_fun_sum (fun b _ => analyticAt_const.mul (chart_entry_analytic (a,b) (e j) x))
    | inr b => exact univ.analyticAt_fun_sum (fun a _ => analyticAt_const.mul (chart_entry_analytic (a,b.1) (e j) x))
  filter_upwards [chart_determinant M han ⟨w,hMw⟩] with x hx
  intro hvalid
  let P := stackedOutput (channel x hvalid) p q
  have hl := P.rank_submatrix_le ι e
  change (M x).rank ≤ P.rank at hl
  rw [Matrix.rank_of_det_ne_zero hx,hJ] at hl
  exact le_antisymm (outputRank_upper _ hp q) hl

end
end DMMAC.Genericity

