import DMMACProof.SubmissionTwoUseCoordinates
import DMMACProof.SubmissionGenericGeometry
import DMMACProof.SubmissionConverseOptimality
import Mathlib.MeasureTheory.Constructions.Pi

/-! Projection of the normalized two-use incidence charts back to probability
coordinates. Marginals are allowed to range over their closed simplices. -/
namespace DMMAC.Genericity.TwoUse
open InfoTheory MeasureTheory Matrix Set Finset Filter
open scoped Topology BigOperators
noncomputable section

/-- Normalized real interactions satisfying the cancellation equation with
both temporal ranks at least two. -/
def badInteraction (A B E : Type*) [Fintype A] [Fintype B] [Fintype E] :
    Set (Matrix ((A ⊕ B) ⊕ E) (A × B) ℝ) :=
  {K | ∃ (R : Matrix A A ℝ) (S : Matrix B B ℝ), 2 ≤ R.rank ∧ 2 ≤ S.rank ∧
    K*Matrix.kronecker R S*Kᵀ = -Matrix.fromBlocks (Matrix.fromBlocks R 0 0 S) 0 0
      (0 : Matrix E E ℝ)}

def hasCover {D J : Type*} [Fintype D] [Fintype J] (S : Set (Matrix D J ℝ)) (k : ℕ) : Prop :=
  ∃ (U : ℕ → Set (Fin k → ℝ)) (f : ℕ → (Fin k → ℝ) → Matrix D J ℝ),
    (∀ n, IsOpen (U n) ∧ ∀ i j, ContDiffOn ℝ 1 (fun w => f n w i j) (U n)) ∧ S ⊆ ⋃ n, f n '' (U n)

variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O]
  [DecidableEq A] [DecidableEq B] [DecidableEq O]

abbrev Pad (A B O : Type*) [Fintype A] [Fintype B] [Fintype O] :=
  Fin (Fintype.card O - Fintype.card (A ⊕ B))
abbrev Out (A B O : Type*) [Fintype A] [Fintype B] [Fintype O] := (A ⊕ B) ⊕ Pad A B O
abbrev Params (A B D O : Type*) (k : ℕ) :=
  (A ⊕ B) ⊕ (O ⊕ ((D × (A ⊕ B)) ⊕ Fin k))

def marginal {I : Type*} [Fintype I] (v : I → ℝ) : Option I → ℝ
  | none => 1-∑ i,v i
  | some i => v i

theorem marginal_eq {I : Type*} [Fintype I] {p : Option I → ℝ} (hp : IsPMF p) :
    marginal (fun i => p (some i)) = p := by
  funext i
  cases i with
  | some i => rfl
  | none =>
    have h := hp.sum_eq_one
    rw [Fintype.sum_option] at h
    change 1-_=_
    linarith

private def pParam {D : Type*} {k : ℕ} (t : Params A B D O k → ℝ) :=
  marginal fun a => t (.inl (.inl a))
private def qParam {D : Type*} {k : ℕ} (t : Params A B D O k → ℝ) :=
  marginal fun b => t (.inl (.inr b))
private def rParam {D : Type*} {k : ℕ} (t : Params A B D O k → ℝ) (y : O) :=
  t (.inr (.inl y))
private def gParam {D : Type*} {k : ℕ} (t : Params A B D O k → ℝ) : Matrix D (A ⊕ B) ℝ :=
  Matrix.of fun y s => t (.inr (.inr (.inl (y,s))))
private def wParam {D : Type*} {k : ℕ} (t : Params A B D O k → ℝ) (j : Fin k) :=
  t (.inr (.inr (.inr j)))

private def pack {D : Type*} {k : ℕ} (p : Option A → ℝ) (q : Option B → ℝ)
    (r : O → ℝ) (G : Matrix D (A ⊕ B) ℝ) (w : Fin k → ℝ) : Params A B D O k → ℝ :=
  Sum.elim (Sum.elim (p ∘ some) (q ∘ some))
    (Sum.elim r (Sum.elim (fun t => G t.1 t.2) w))

def chart {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (e : ((A ⊕ B) ⊕ E) ≃ O) (f : (Fin k → ℝ) → Matrix ((A ⊕ B) ⊕ E) (A × B) ℝ)
    (t : Params A B ((A ⊕ B) ⊕ E) O k → ℝ) : UserChart A B O :=
  let G := gParam t
  restoreChart (pParam t) (qParam t) (rParam t) (G.submatrix e.symm id)
    ((completed G * f (wParam t)).submatrix e.symm id)

omit [Fintype O] [DecidableEq O] in
private theorem chart_on_pack {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (e : ((A ⊕ B) ⊕ E) ≃ O) (f : (Fin k → ℝ) → Matrix ((A ⊕ B) ⊕ E) (A × B) ℝ)
    {p : Option A → ℝ} {q : Option B → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (r : O → ℝ) (G : Matrix ((A ⊕ B) ⊕ E) (A ⊕ B) ℝ) (w : Fin k → ℝ) :
    chart e f (pack p q r G w) =
      restoreChart p q r (G.submatrix e.symm id) ((completed G*f w).submatrix e.symm id) := by
  change restoreChart (marginal (fun a => p (some a))) (marginal (fun b => q (some b))) _ _ _ = _
  rw [marginal_eq hp,marginal_eq hq]
  rfl

private theorem diffSum {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {f : I → X → ℝ} (hf : ∀ i, DifferentiableOn ℝ (f i) S) :
    DifferentiableOn ℝ (fun t => ∑ i, f i t) S := by
  exact (DifferentiableOn.sum (u := univ) (fun i _ => hf i)).congr
    (fun t _ => by simp only [Finset.sum_apply])

omit [DecidableEq O] in
private theorem differentiable_chart {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (e : ((A ⊕ B) ⊕ E) ≃ O) (U : Set (Fin k → ℝ))
    (f : (Fin k → ℝ) → Matrix ((A ⊕ B) ⊕ E) (A × B) ℝ) (hf : ∀ i j, DifferentiableOn ℝ (fun w => f w i j) U) :
    DifferentiableOn ℝ (chart e f) (wParam ⁻¹' U) := by
  let H := Params A B ((A ⊕ B) ⊕ E) O k → ℝ
  let S : Set H := wParam ⁻¹' U
  have hw : Differentiable ℝ (wParam : H → Fin k → ℝ) := by unfold wParam; fun_prop
  have hv i j : DifferentiableOn ℝ (fun t : H => f (wParam t) i j) S :=
    (hf i j).comp hw.differentiableOn (fun _ => id)
  have hp i : Differentiable ℝ (fun t : H => pParam t i) := by
    cases i <;> unfold pParam marginal <;> fun_prop
  have hq j : Differentiable ℝ (fun t : H => qParam t j) := by
    cases j <;> unfold qParam marginal <;> fun_prop
  have hg y l : Differentiable ℝ (fun t : H => gParam t y l) := by simp only [gParam,Matrix.of_apply]; fun_prop
  have hL y l : Differentiable ℝ (fun t : H => completed (gParam t) y l) := by
    cases y <;> cases l <;> first | apply hg | exact differentiable_const _
  have hK y ab : DifferentiableOn ℝ (fun t : H => (completed (gParam t)*f (wParam t)) y ab) S := by
    exact diffSum (fun l => (hL y l).differentiableOn.mul (hv l ab))
  apply differentiableOn_pi.mpr
  rintro ⟨⟨i,j⟩,y⟩
  have hpa (a : A) : DifferentiableOn ℝ (fun t : H => centered (pParam t) i a) S :=
    (differentiable_const _).differentiableOn.sub (hp (some a)).differentiableOn
  have hqb (b : B) : DifferentiableOn ℝ (fun t : H => centered (qParam t) j b) S :=
    (differentiable_const _).differentiableOn.sub (hq (some b)).differentiableOn
  have hr : DifferentiableOn ℝ (fun t : H => rParam t y) S :=
    (differentiable_apply _).differentiableOn
  exact ((hr.add (diffSum fun a => (hpa a).mul
    (hg (e.symm y) (.inl a)).differentiableOn)).add (diffSum fun b =>
    (hqb b).mul (hg (e.symm y) (.inr b)).differentiableOn)).add
    (diffSum fun a => diffSum fun b =>
      ((hpa a).mul (hqb b)).mul (hK (e.symm y) (a,b)))

/-- Strict dimension deficit after including both input laws. All coordinates
of the two simplices occur in the reconstruction through normalized marginals,
so a single null set works for all candidate laws. -/
theorem almostEvery_twoUse_of_small_cover {k : ℕ}
    (hc : hasCover (badInteraction A B (Pad A B O)) k)
    (hd : Fintype.card (Params A B (Out A B O) O k) <
      Fintype.card ((Option A × Option B) × O)) :
    ∀ᵐ x : UserChart A B O ∂volume, ∀ hx : valid x, ∀ p q, IsPMF p → IsPMF q →
      outputRankCondition (channel x hx) p q → twoUseCondition (channel x hx) p q := by
  classical
  obtain ⟨U,f,hf,hcover⟩ := hc
  let S (n : ℕ) : Set (Params A B (Out A B O) O k → ℝ) := wParam ⁻¹' U n
  have hnull (e : Out A B O ≃ O) (n : ℕ) :
      volume (chart e (f n) '' S n) = 0 :=
    image_null_of_lower_dimension _ _ (differentiable_chart e (U n) _ (fun i j => ((hf n).2 i j).differentiableOn (by norm_num))) hd
  have hn : ∀ᵐ x : UserChart A B O ∂volume, ∀ (e : Out A B O ≃ O) n, x ∉ chart e (f n) '' S n :=
    ae_all_iff.2 fun e => ae_all_iff.2 fun n => ae_iff.2 (by simpa only [not_not,Set.ofPred_mem_eq] using hnull e n)
  filter_upwards [hn] with x hxall
  intro hx p q hp hq hr
  by_contra hbad
  obtain ⟨e,R,T,K,hR,hT,heq,hx'⟩ := failed_twoUse_has_chart x hx hp hq hr hbad
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hcover ⟨R,T,hR,hT,heq⟩)
  obtain ⟨w,hw,hK⟩ := hn
  let G := (mainEffects x p q).submatrix e id
  apply hxall e n
  refine ⟨pack p q (baseOutput x p q) G w,hw,?_⟩
  rw [chart_on_pack e _ hp hq, hK]
  exact hx'

theorem twoUse_small_input (x : UserChart A B O) (hx : valid x) {p : Option A → ℝ}
    {q : Option B → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hr : outputRankCondition (channel x hx) p q)
    (hs : Fintype.card A ≤ 1 ∨ Fintype.card B ≤ 1) : twoUseCondition (channel x hx) p q := by
  by_contra hb
  obtain ⟨_,R,T,_,hR,hT,_⟩ := failed_twoUse_has_chart x hx hp hq hr hb
  rcases hs with h | h
  · have := R.rank_le_card_width; omega
  · have := T.rank_le_card_width; omega

omit [DecidableEq A] [DecidableEq B] [DecidableEq O] in
/-- Convert the codimension estimate on normalized tensors into the strict
dimension deficit for stochastic channels, except at two ternary inputs and
five output letters. -/
theorem small_cover_dimensions {k : ℕ} (ha : 2 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B)
    (hd : Fintype.card A+Fintype.card B ≤ Fintype.card O)
    (hex : ¬(Fintype.card A=2 ∧ Fintype.card B=2 ∧ Fintype.card O=4))
    (hk : k ≤ Fintype.card O*Fintype.card A*Fintype.card B -
      (4*Fintype.card O-2*(Fintype.card A+Fintype.card B)-4)) :
    Fintype.card (Params A B (Out A B O) O k) <
      Fintype.card ((Option A × Option B) × O) := by
  let a := Fintype.card A
  let b := Fintype.card B
  let d := Fintype.card O
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  change a+b ≤ d at hd
  change ¬(a=2 ∧ b=2 ∧ d=4) at hex
  let c := 4*d-2*(a+b)-4
  change k ≤ d*a*b-c at hk
  have hc : a+b < c := by dsimp [c]; omega
  have hc₀ : c ≤ d*a*b := by
    have hab : 4 ≤ a*b := by nlinarith only [Nat.mul_le_mul ha hb]
    have h := Nat.mul_le_mul_left d hab
    dsimp [c]; rw [Nat.mul_assoc]; omega
  have hK : k+c ≤ d*a*b := by omega
  have hO : Fintype.card (Out A B O) = d := by
    simp only [Out,Pad,Fintype.card_sum,Fintype.card_fin]
    change a+b+(d-(a+b))=d
    omega
  simp only [Params,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,hO]
  change a+b+(d+(d*(a+b)+k)) < ((a+1)*(b+1))*d
  nlinarith only [hc,hK]

end
end DMMAC.Genericity.TwoUse