import DMMACProof.SubmissionCanonicalCharts
import DMMACProof.SubmissionComplexSlice
import DMMACProof.SubmissionParameterDerivative
import DMMACProof.SubmissionGenericity

/-! Countable smooth image charts for the real interaction tensors on a
fixed pair of congruence block patterns. Complex derivatives are used before
restricting the interaction entries to real channels. -/
namespace DMMAC.Genericity.Congruence
open Matrix Set Finset
open scoped Matrix.Norms.Elementwise Kronecker
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
private abbrev D (A B : Type*) (z : ℕ) := (A ⊕ B) ⊕ Fin z
private abbrev I (A B : Type*) (z : ℕ) := D A B z × (A × B)
private abbrev V (p : Pattern A) (q : Pattern B) := (Slots p.tags → ℂ) × (Slots q.tags → ℂ)
private abbrev P (p : Pattern A) (q : Pattern B) := V p q × (Matrix A A ℂ × Matrix B B ℂ)

def patternInteractions (z : ℕ) (p : Pattern A) (q : Pattern B) :
    Set (I A B z → ℝ) :=
  {k | ∃ (v : Slots p.tags → ℂ) (w : Slots q.tags → ℂ) (G : Matrix A A ℂ) (J : Matrix B B ℂ),
    validSlots p.tags v ∧ validSlots q.tags w ∧ IsUnit G.det ∧ IsUnit J.det ∧
    let R := G*baseMatrix p.tags p.index v*Gᵀ
    let S := J*baseMatrix q.tags q.index w*Jᵀ
    R.rank=p.rank ∧ S.rank=q.rank ∧ equation (R ⊗ₖ S) (paddedSum R S z) (embedReal _ k) = 0}

private def firstBase (p : Pattern A) (q : Pattern B) (v : V p q) :=
  baseMatrix p.tags p.index v.1
private def secondBase (p : Pattern A) (q : Pattern B) (v : V p q) :=
  baseMatrix q.tags q.index v.2
private def RC (p : Pattern A) (q : Pattern B) :=
  pairFamily (firstBase p q) (secondBase p q)

omit [DecidableEq A] [DecidableEq B] in
private theorem firstBase_analytic (p : Pattern A) (q : Pattern B) (v : V p q) (i j : A) :
    AnalyticAt ℂ (fun x => firstBase p q x i j) v :=
  (baseMatrix_analytic p.tags p.index i j v.1).comp (f := Prod.fst) analyticAt_fst

omit [DecidableEq A] [DecidableEq B] in
private theorem secondBase_analytic (p : Pattern A) (q : Pattern B) (v : V p q) (i j : B) :
    AnalyticAt ℂ (fun x => secondBase p q x i j) v :=
  (baseMatrix_analytic q.tags q.index i j v.2).comp (f := Prod.snd) analyticAt_snd

omit [DecidableEq A] [DecidableEq B] in
private theorem RC_analytic (p : Pattern A) (q : Pattern B) (u : P p q) : AnalyticAt ℂ (RC p q) u :=
  analytic_pairFamily _ _ _ (firstBase_analytic p q _) (secondBase_analytic p q _)

private theorem entryA {T I₀ : Type*} [Fintype I₀] [NormedAddCommGroup T] [NormedSpace ℂ T]
    {C : T → Matrix I₀ I₀ ℂ} {x : T} (h : AnalyticAt ℂ C x) (i j : I₀) :
    AnalyticAt ℂ (fun t => C t i j) x := by
  let e := (flatten : Matrix I₀ I₀ ℂ ≃ₗ[ℂ] (I₀×I₀ → ℂ)).toContinuousLinearEquiv
  exact (((ContinuousLinearMap.proj (R := ℂ) (i,j)).comp e.toContinuousLinearMap).analyticAt (C x)).comp
    (f := C) h

private def complexH (z : ℕ) (p : Pattern A) (q : Pattern B) (x : P p q × (I A B z → ℂ)) :
    D A B z × D A B z → ℂ :=
  equation ((RC p q x.1).1 ⊗ₖ (RC p q x.1).2) (paddedSum (RC p q x.1).1 (RC p q x.1).2 z) x.2

private theorem total_analytic {T I₁ I₂ : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]
    [Fintype I₁] [Fintype I₂] (f : T → Matrix I₁ I₁ ℂ × Matrix I₂ I₂ ℂ) (z : ℕ)
    (x : T × (I I₁ I₂ z → ℂ)) (hf : AnalyticAt ℂ f x.1) :
    AnalyticAt ℂ (fun t : T × (I I₁ I₂ z → ℂ) =>
      equation ((f t.1).1 ⊗ₖ (f t.1).2) (paddedSum (f t.1).1 (f t.1).2 z) t.2) x := by
  let R := fun t : T × (I I₁ I₂ z → ℂ) => (f t.1).1
  let S := fun t : T × (I I₁ I₂ z → ℂ) => (f t.1).2
  have h := hf.comp (f := Prod.fst) (x := x) analyticAt_fst
  have hr : AnalyticAt ℂ R x := analyticAt_fst.comp (f := fun t : T × (I I₁ I₂ z → ℂ) => f t.1) h
  have hs : AnalyticAt ℂ S x := analyticAt_snd.comp (f := fun t : T × (I I₁ I₂ z → ℂ) => f t.1) h
  exact analytic_parameterized_incidence z x R S Prod.snd
    (fun i j => entryA hr i j) (fun i j => entryA hs i j)
    (fun a => ((ContinuousLinearMap.proj (R := ℂ) a).analyticAt x.2).comp (f := Prod.snd) analyticAt_snd)

omit [DecidableEq A] [DecidableEq B] in
private theorem complexH_analytic (z : ℕ) (p : Pattern A) (q : Pattern B)
    (x : P p q × (I A B z → ℂ)) : AnalyticAt ℂ (complexH z p q) x := by
  exact total_analytic (RC p q) z x (RC_analytic p q x.1)

private def openParams (z : ℕ) (p : Pattern A) (q : Pattern B) : Set (P p q × (I A B z → ℝ)) :=
  {x | validSlots p.tags x.1.1.1 ∧ validSlots q.tags x.1.1.2 ∧
    IsUnit x.1.2.1.det ∧ IsUnit x.1.2.2.det}

private theorem isOpen_openParams (z : ℕ) (p : Pattern A) (q : Pattern B) :
    IsOpen (openParams z p q) := by
  let T := P p q × (I A B z → ℝ)
  have h₁ : IsOpen {x : T | validSlots p.tags x.1.1.1} :=
    (validSlots_open p.tags).preimage (by fun_prop)
  have h₂ : IsOpen {x : T | validSlots q.tags x.1.1.2} :=
    (validSlots_open q.tags).preimage (by fun_prop)
  have h₃ : IsOpen {x : T | IsUnit x.1.2.1.det} := by
    simp only [isUnit_iff_ne_zero]; apply isOpen_ne_fun <;> fun_prop
  have h₄ : IsOpen {x : T | IsUnit x.1.2.2.det} := by
    simp only [isUnit_iff_ne_zero]; apply isOpen_ne_fun <;> fun_prop
  exact h₁.inter (h₂.inter (h₃.inter h₄))

private def realH (z : ℕ) (p : Pattern A) (q : Pattern B) :=
  (complexH z p q) ∘ (sliceMap (I := I A B z) (P := P p q))

private def zeros (z : ℕ) (p : Pattern A) (q : Pattern B) : Set (P p q × (I A B z → ℝ)) :=
  {x | (RC p q x.1).1.rank=p.rank ∧ (RC p q x.1).2.rank=q.rank ∧ realH z p q x = 0}

omit [DecidableEq A] [DecidableEq B] in
private theorem realH_analytic (z : ℕ) (p : Pattern A) (q : Pattern B)
    (x : P p q × (I A B z → ℝ)) : AnalyticAt ℝ (realH z p q) x :=
  ((complexH_analytic z p q (sliceMap x)).restrictScalars (𝕜 := ℝ)).comp (f := sliceMap)
    (sliceMap.analyticAt x)

private theorem zeros_analytic (z : ℕ) (p : Pattern A) (q : Pattern B) :
    AnalyticConditions.{0,0,0,0} (openParams z p q) (zeros z p q) := by
  let T := P p q × (I A B z → ℝ)
  let R : T → Matrix A A ℂ := fun x => (RC p q x.1).1
  let S : T → Matrix B B ℂ := fun x => (RC p q x.1).2
  let U := openParams z p q
  have hR (i j : A) (x : T) : AnalyticAt ℝ (fun t => R t i j) x := by
    have h₁ : AnalyticAt ℂ (fun v : P p q => (RC p q v).1) x.1 :=
      analyticAt_fst.comp (f := RC p q) (RC_analytic p q x.1)
    exact ((entryA h₁ i j).restrictScalars (𝕜 := ℝ)).comp (f := Prod.fst) analyticAt_fst
  have hS (i j : B) (x : T) : AnalyticAt ℝ (fun t => S t i j) x := by
    have h₂ : AnalyticAt ℂ (fun v : P p q => (RC p q v).2) x.1 :=
      analyticAt_snd.comp (f := RC p q) (RC_analytic p q x.1)
    exact ((entryA h₂ i j).restrictScalars (𝕜 := ℝ)).comp (f := Prod.fst) analyticAt_fst
  have h₁ : AnalyticConditions.{0,0,0,0} U {x | (R x).rank=p.rank} :=
    AnalyticConditions.rank R p.rank (fun i j x _ => hR i j x)
  have h₂ : AnalyticConditions.{0,0,0,0} U {x | (S x).rank=q.rank} :=
    AnalyticConditions.rank S q.rank (fun i j x _ => hS i j x)
  have h₃ : AnalyticConditions.{0,0,0,0} U {x | realH z p q x = 0} :=
    AnalyticConditions.zero _ (fun x _ => realH_analytic z p q x)
  exact h₁.inter (h₂.inter h₃)

private theorem projection_eq (z : ℕ) (p : Pattern A) (q : Pattern B) :
    (ContinuousLinearMap.snd ℝ (P p q) (I A B z → ℝ)) '' (openParams z p q ∩ zeros z p q) =
      patternInteractions z p q := by
  ext k
  constructor
  · rintro ⟨⟨⟨⟨v,w⟩,G,J⟩,k⟩,⟨hopen,hzero⟩,rfl⟩
    exact ⟨v,w,G,J,hopen.1,hopen.2.1,hopen.2.2.1,hopen.2.2.2,hzero⟩
  · rintro ⟨v,w,G,J,hv,hw,hG,hJ,hr,hs,hk⟩
    exact ⟨(⟨(v,w),G,J⟩,k),⟨⟨hv,hw,hG,hJ⟩,hr,hs,hk⟩,rfl⟩

private theorem projected_rank (z : ℕ) (p : Pattern A) (q : Pattern B)
    (hp : p.realizes) (hq : q.realizes) (x : P p q × (I A B z → ℝ))
    (hx : x ∈ openParams z p q) (hz : x ∈ zeros z p q) :
    let π := ContinuousLinearMap.snd ℝ (P p q) (I A B z → ℝ)
    Module.finrank ℝ ((LinearMap.ker (fderiv ℝ (realH z p q) x).toLinearMap).map π.toLinearMap) ≤
      Fintype.card (I A B z) - (4*Fintype.card (D A B z)-2*(Fintype.card A+Fintype.card B)-4) := by
  let k := embedReal (I A B z) x.2
  let H := complexH z p q
  let R := (RC p q x.1).1
  let S := (RC p q x.1).2
  let pp := x.1
  have hdiff := (complexH_analytic z p q (sliceMap x)).differentiableAt
  let DH := fderiv ℂ H (sliceMap x)
  let DP := DH.comp (ContinuousLinearMap.inl ℂ (P p q) (I A B z → ℂ))
  let DK := DH.comp (ContinuousLinearMap.inr ℂ (P p q) (I A B z → ℂ))
  let π := ContinuousLinearMap.snd ℝ (P p q) (I A B z → ℝ)
  let nP := Module.finrank ℂ DP.toLinearMap.range
  let nK := Module.finrank ℂ DK.toLinearMap.range
  let n := Module.finrank ℝ ((LinearMap.ker (fderiv ℝ (realH z p q) x).toLinearMap).map π.toLinearMap)
  have hslice : n+nK ≤ Fintype.card (I A B z)+nP := real_slice_rank H x hdiff
  have htot : HasFDerivAt H DH (pp,k) := hdiff.hasFDerivAt
  have hdK : DK = fderiv ℂ (equation (R ⊗ₖ S) (paddedSum R S z)) k := by
    exact ((htot.comp k (f := fun t => (pp,t)) (hasFDerivAt_prodMk_right (𝕜 := ℂ) pp k)).fderiv).symm
  have hdP : DP = fderiv ℂ (fun t => H (t,k)) pp := by
    exact ((htot.comp pp (f := fun t => (t,k)) (hasFDerivAt_prodMk_left (𝕜 := ℂ) pp k)).fderiv).symm
  have hk : orbitDimension (paddedSum R S z) ≤ nK := by
    dsimp only [nK]; rw [hdK]
    exact padded_orbit_le_incidence_partial R S z k hz.2.2
  have hp' : nP ≤ Module.finrank ℂ (V p q)+orbitDimension R+orbitDimension S := by
    dsimp only [nP]; rw [hdP]
    exact incidence_parameter_rank (firstBase p q) (secondBase p q) pp (firstBase_analytic p q _)
      (secondBase_analytic p q _) hx.2.2.1 hx.2.2.2 z k
  have hR : CanonicalFamily R (blocks p.tags pp.1.1) :=
    canonical_at_parameters p hp _ hx.1 _ hx.2.2.1 hz.1
  have hS : CanonicalFamily S (blocks q.tags pp.1.2) :=
    canonical_at_parameters q hq _ hx.2.1 _ hx.2.2.2 hz.2.1
  have hposR : 2 ≤ R.rank := hz.1 ▸ hp.1
  have hposS : 2 ≤ S.rank := hz.2.1 ▸ hq.1
  have hb := padded_orbit_bound R S _ _ hR hS (by omega) (by omega) z
  rw [freeSlots_count _ _ hx.1,freeSlots_count _ _ hx.2.1] at hb
  rw [show Module.finrank ℂ (V p q) = Fintype.card (Slots p.tags) + Fintype.card (Slots q.tags) by
     simp [V,Module.finrank_prod]] at hp'
  let a := Fintype.card A
  let b := Fintype.card B
  let d := Fintype.card (D A B z)
  have hd : d=a+b+z := by simp [d,a,b]
  have hc : n+a*S.rank+b*R.rank+z*(R.rank+S.rank) ≤ Fintype.card (I A B z)+R.rank*S.rank := by
    dsimp only [a,b]; omega
  have hr := R.rank_le_card_width
  have hs := S.rank_le_card_width
  change R.rank ≤ a at hr
  change S.rank ≤ b at hs
  have hlow := (DMMAC.Genericity.codimension_exceeds_marginal_dimensions
    (a := (a:ℤ)) (b := (b:ℤ)) (d := (d:ℤ)) (r := (R.rank:ℤ)) (s := (S.rank:ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1
  have hzadd : (d:ℤ)-((a:ℤ)+(b:ℤ)) = (z:ℤ) := by omega
  rw [hzadd] at hlow
  zify at hc
  change n ≤ Fintype.card (I A B z) - (4*d-2*(a+b)-4)
  omega

theorem patternInteractions_cover (z : ℕ) (p : Pattern A) (q : Pattern B)
    (hp : p.realizes) (hq : q.realizes) :
    HasChartCover (patternInteractions z p q)
      (Fintype.card (I A B z) - (4*Fintype.card (D A B z)-2*(Fintype.card A+Fintype.card B)-4)) := by
  rw [← projection_eq]
  exact analytic_incidence_cover.{0,0,0,0,0,0} _ _ (isOpen_openParams z p q) (zeros_analytic z p q)
    (realH z p q) _ (fun x _ => realH_analytic z p q x) (fun _ h => h.2.2) _
    (projected_rank z p q hp hq)

end
end DMMAC.Genericity.Congruence