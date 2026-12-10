import DMMACProof.TwoUseRecovery
import DMMACProof.OutputMessageMoments
import DMMACProof.QuadraticMoments
import DMMACProof.ProductVariance

/-! The two-use law of a pair of cells, and its covariance blocks. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {M X : Type*} [Fintype M] [Fintype X] {n : ℕ}

def cellInputPair (J : Finset M) (x : M → Fin n → X) (s t : Fin n) : X × X → ℝ :=
  InfoTheory.dist (cellUniform J) (fun m => (x m s,x m t))

theorem cellInputPair_isPMF (J : Finset M) (hJ : J.Nonempty) (x : M → Fin n → X) (s t : Fin n) :
    IsPMF (cellInputPair J x s t) := (cellUniform_isPMF J hJ).dist _

private theorem pairFirst_dist {E : Type*} [Fintype E] (p : M → ℝ) (f g : M → E) :
    pairFirst (InfoTheory.dist p (fun m => (f m,g m))) = InfoTheory.dist p f := by
  funext a
  simp only [pairFirst, pairSecond, InfoTheory.dist]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  by_cases h : f m = a <;> simp [h,InfoTheory.dist]

private theorem pairSecond_dist {E : Type*} [Fintype E] (p : M → ℝ) (f g : M → E) :
    pairSecond (InfoTheory.dist p (fun m => (f m,g m))) = InfoTheory.dist p g := by
  funext b
  simp only [pairFirst, pairSecond, InfoTheory.dist]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  by_cases h : g m = b <;> simp [h,InfoTheory.dist]

theorem cellInputPair_first (J : Finset M) (x : M → Fin n → X) (s t : Fin n) :
    pairFirst (cellInputPair J x s t) = cellSymbolPMF J x s :=
  (pairFirst_dist _ _ _).trans (dist_cellUniform_symbol J x s)

theorem cellInputPair_second (J : Finset M) (x : M → Fin n → X) (s t : Fin n) :
    pairSecond (cellInputPair J x s t) = cellSymbolPMF J x t :=
  (pairSecond_dist _ _ _).trans (dist_cellUniform_symbol J x t)

private theorem expect_pullback {E : Type*} [Fintype E] (p : M → ℝ) (L : M → E) (g : E → ℝ) :
    expect p (fun m => g (L m)) = expect (InfoTheory.dist p L) g := by
  simpa only [expect,mul_comm] using (sum_dist_mul p L g).symm

/-- The covariance of centered codeword indicators at two positions is the
signed departure of their two-symbol law from the product of its marginals. -/
theorem cellCov_block (J : Finset M) (hJ : J.Nonempty) (word : M → Fin n → X)
    (p : Fin n → X → ℝ) (s t : Fin n) (a b : X) :
    cellCov J (centeredIndicatorStack word p) (s,a) (t,b) =
      pairResidual (cellInputPair J word s t) (a,b) := by
  unfold cellCov
  simp only [Matrix.of_apply]
  have hres (m : M) := centered_residual_eq J hJ word p m
  let μ := cellUniform J
  let q := cellSymbolPMF J word
  change cellAvg J (fun m => (centeredIndicatorStack word p m-cellMean J (centeredIndicatorStack word p)) (s,a) *
    (centeredIndicatorStack word p m-cellMean J (centeredIndicatorStack word p)) (t,b)) = _
  simp_rw [hres]
  rw [← expect_cellUniform]
  change expect μ (fun m => (((if word m s = a then 1 else 0):ℝ) - q s a) *
    (((if word m t = b then 1 else 0):ℝ) - q t b)) = _
  let g : X × X → ℝ := fun z => (((if z.1 = a then 1 else 0):ℝ)-q s a)*
    (((if z.2 = b then 1 else 0):ℝ)-q t b)
  have h := expect_pullback μ (fun m => (word m s,word m t)) g
  change _ = expect (cellInputPair J word s t) g at h
  rw [h]
  let r := cellInputPair J word s t
  have hr := cellInputPair_isPMF J hJ word s t
  rw [show pairResidual r (a,b) = r (a,b) - q s a*q t b by
    change r (a,b) - pairFirst r a*pairSecond r b = _
    rw [cellInputPair_first,cellInputPair_second]]
  have he₁ : expect r (fun z => if z.1 = a then (1:ℝ) else 0) = q s a := by
    unfold expect
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ x, if x = a then pairFirst r x else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases hx : x = a <;> simp [hx,pairFirst]
      _ = _ := by simp [r,q,cellInputPair_first]
  have he₂ : expect r (fun z => if z.2 = b then (1:ℝ) else 0) = q t b := by
    have hh := congrFun (cellInputPair_second J word s t) b
    unfold expect
    rw [Fintype.sum_prod_type,sum_comm]
    simpa [pairSecond] using hh
  have he₃ : expect r (fun z => (if z.1 = a then (1:ℝ) else 0) * (if z.2 = b then 1 else 0)) = r (a,b) := by
    simp [expect,Fintype.sum_prod_type,ite_mul,mul_ite]
  have hg : g = fun z => ((if z.1 = a then (1:ℝ) else 0)*(if z.2 = b then 1 else 0)) -
      q s a*(if z.2 = b then 1 else 0) - q t b*(if z.1 = a then 1 else 0) + q s a*q t b := by
    funext z; dsimp [g]; ring
  rw [hg,expect_add,expect_sub,expect_sub,expect_const_mul,expect_const_mul,he₁,he₂,he₃,expect_const hr]
  ring

/-- Covariance of two indicators, when both are centered by fixed scalars. -/
private theorem indicatorCovariance_eq_residual {Ω E : Type*} [Fintype Ω] [Fintype E]
    {μ : Ω → ℝ} (hμ : IsPMF μ) (f g : Ω → E) (a b : E) (p q : ℝ) :
    (expect μ (fun z => (((if f z = a then (1:ℝ) else 0)-p)*((if g z = b then 1 else 0)-q)))) -
      expect μ (fun z => (if f z = a then 1 else 0)-p) *
        expect μ (fun z => (if g z = b then 1 else 0)-q) =
      pairResidual (InfoTheory.dist μ (fun z => (f z,g z))) (a,b) := by
  let F := fun z => if f z = a then (1:ℝ) else 0
  let G := fun z => if g z = b then (1:ℝ) else 0
  let I := InfoTheory.dist μ (fun z => (f z,g z))
  have hF : expect μ F = pairFirst I a := by
    rw [show I = InfoTheory.dist μ (fun z => (f z,g z)) from rfl, pairFirst_dist]
    simp [F,expect,InfoTheory.dist,ite_mul]
  have hG : expect μ G = pairSecond I b := by
    rw [show I = InfoTheory.dist μ (fun z => (f z,g z)) from rfl, pairSecond_dist]
    simp [G,expect,InfoTheory.dist,ite_mul]
  have hI : expect μ (fun z => F z * G z) = I (a,b) := by
    simp [F,G,I,expect,InfoTheory.dist,Prod.mk.injEq,ite_mul,mul_ite]
    apply sum_congr rfl
    intro z _
    by_cases hf : f z = a <;> by_cases hg : g z = b <;> simp [hf,hg]
  change expect μ (fun z => (F z-p)*(G z-q)) -
    expect μ (fun z => F z-p) * expect μ (fun z => G z-q) =
      I (a,b) - pairFirst I a*pairSecond I b
  have he : (fun z => (F z-p)*(G z-q)) = fun z => F z*G z-p*G z-q*F z + p*q := by
    funext z; ring
  rw [he,expect_add,expect_sub,expect_sub,expect_const_mul,expect_const_mul,expect_const hμ,
    expect_sub,expect_sub,expect_const hμ,expect_const hμ,hF,hG,hI]
  ring

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {M₁ M₂ : ℕ}

/-- Conditional on a pair of message cells, the observed output pair is the
two-use channel law of the two independent input pairs. -/
theorem pairCell_outputPair (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (s t : Fin n) (hst : s ≠ t) :
    InfoTheory.dist (pairCellLaw W c A B P S l) (fun z => (z.2 s,z.2 t)) =
      twoUseOutput W (cellInputPair l.1.val (fun i => c.enc₁ i.val) s t)
        (cellInputPair l.2.val (fun j => c.enc₂ j.val) s t) := by
  funext ab
  let g : (Fin n → Y) → ℝ := fun y =>
    ((if y s = ab.1 then 1 else 0):ℝ)*((if y t = ab.2 then 1 else 0):ℝ)
  have he : InfoTheory.dist (pairCellLaw W c A B P S l) (fun z => (z.2 s,z.2 t)) ab =
      expect (pairCellLaw W c A B P S l) (fun z => g z.2) := by
    unfold InfoTheory.dist expect
    apply sum_congr rfl
    intro z _
    by_cases hs : z.2 s = ab.1 <;> by_cases ht : z.2 t = ab.2 <;> simp [g,Prod.ext_iff,hs,ht]
  rw [he,pairCellLaw_eq_joint W c A B hA hB,finite_joint_expect,expect_prod_fst]
  have hs (i : A) (j : B) : expect (W.blockLaw (c.enc₁ i.val) (c.enc₂ j.val)) g =
      W.transition (c.enc₁ i.val s,c.enc₂ j.val s) ab.1 *
        W.transition (c.enc₁ i.val t,c.enc₂ j.val t) ab.2 := by
    have h := product_indicator_pair_mean
      (R := fun k => W.transition (c.enc₁ i.val k,c.enc₂ j.val k))
      (fun k => W.stochastic _) (fun _ _ => 0) (s,ab.1) (t,ab.2) hst
    change expect (prodPMF (fun k => W.transition (c.enc₁ i.val k,c.enc₂ j.val k))) g = _
    simpa [g,centeredIndicatorStack] using h
  simp_rw [hs]
  let x (i : A) := (c.enc₁ i.val s,c.enc₁ i.val t)
  let z (j : B) := (c.enc₂ j.val s,c.enc₂ j.val t)
  let f (a : X₁ × X₁) (b : X₂ × X₂) := W.transition (a.1,b.1) ab.1 * W.transition (a.2,b.2) ab.2
  change expect (cellUniform l.1.val) (fun i => expect (cellUniform l.2.val) (fun j => f (x i) (z j))) = _
  simp_rw [expect_pullback (cellUniform l.2.val) z (f _)]
  exact expect_pullback (cellUniform l.1.val) x (fun a => expect (InfoTheory.dist (cellUniform l.2.val) z) (f a))

/-- The finite comparison (111) at any pair of distinct good positions. -/
theorem pairCell_good_covariance (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (s t : Fin n) (hst : s ≠ t)
    (p : X₁ → ℝ) (q : X₂ → ℝ) (r b : ℝ)
    (h₂ : ∀ j₁ j₂, IsPMF j₁ → IsPMF j₂ →
      pmfL2Distance (pairFirst j₁) p ≤ r → pmfL2Distance (pairSecond j₁) p ≤ r →
      pmfL2Distance (pairFirst j₂) q ≤ r → pmfL2Distance (pairSecond j₂) q ≤ r →
      shiftSq (pairResidual j₁) + shiftSq (pairResidual j₂) ≤ b * shiftSq
        (twoUseOutput W j₁ j₂ - prodDist (outputLaw W (pairFirst j₁) (pairFirst j₂))
          (outputLaw W (pairSecond j₁) (pairSecond j₂))))
    (hs₁ : pmfL2Distance (cellSymbolPMF l.1.val (fun i => c.enc₁ i.val) s) p ≤ r)
    (ht₁ : pmfL2Distance (cellSymbolPMF l.1.val (fun i => c.enc₁ i.val) t) p ≤ r)
    (hs₂ : pmfL2Distance (cellSymbolPMF l.2.val (fun j => c.enc₂ j.val) s) q ≤ r)
    (ht₂ : pmfL2Distance (cellSymbolPMF l.2.val (fun j => c.enc₂ j.val) t) q ≤ r) :
    quadFrobSq (timeBlock (cellCov l.1.val (centeredIndicatorStack (fun i => c.enc₁ i.val)
        (rectInput₁ c A))) s t) +
    quadFrobSq (timeBlock (cellCov l.2.val (centeredIndicatorStack (fun j => c.enc₂ j.val)
        (rectInput₂ c B))) s t) ≤ b * quadFrobSq (timeBlock (outputOffCov W c A B P S l) s t) := by
  let m₁ := cellInputPair l.1.val (fun i => c.enc₁ i.val) s t
  let m₂ := cellInputPair l.2.val (fun j => c.enc₂ j.val) s t
  have hJ := P.nonempty_of_mem_parts l.1.property
  have hK := S.nonempty_of_mem_parts l.2.property
  have hb := h₂ m₁ m₂ (cellInputPair_isPMF _ hJ _ s t) (cellInputPair_isPMF _ hK _ s t)
    (by dsimp [m₁]; rwa [cellInputPair_first]) (by dsimp [m₁]; rwa [cellInputPair_second])
    (by dsimp [m₂]; rwa [cellInputPair_first]) (by dsimp [m₂]; rwa [cellInputPair_second])
  let μ := pairCellLaw W c A B P S l
  let j := InfoTheory.dist μ (fun z => (z.2 s,z.2 t))
  have hj : j = twoUseOutput W m₁ m₂ := pairCell_outputPair W c A B hA hB P S l s t hst
  have hw₁ : pairFirst j = outputLaw W (pairFirst m₁) (pairFirst m₂) := by
    dsimp only [j,m₁,m₂,μ]
    rw [pairFirst_dist,pairCell_output_dist W c A B hA hB P S l,
      cellInputPair_first,cellInputPair_first]
  have hw₂ : pairSecond j = outputLaw W (pairSecond m₁) (pairSecond m₂) := by
    dsimp only [j,m₁,m₂,μ]
    rw [pairSecond_dist,pairCell_output_dist W c A B hA hB P S l,
      cellInputPair_second,cellInputPair_second]
  have hF (a b : Y) : outputOffCov W c A B P S l (s,a) (t,b) = pairResidual j (a,b) := by
    simp only [outputOffCov,offBlock,Matrix.of_apply,hst,↓reduceIte,finiteCovariance]
    exact indicatorCovariance_eq_residual (pairCellLaw_isPMF W c A B hA hB P S l)
      (fun z => z.2 s) (fun z => z.2 t) a b _ _
  simp only [quadFrobSq,timeBlock,Matrix.of_apply,cellCov_block _ hJ,cellCov_block _ hK,hF]
  change shiftSq (pairResidual m₁)+shiftSq (pairResidual m₂) ≤ b*shiftSq (pairResidual j)
  unfold pairResidual at *
  rw [hw₁,hw₂,hj]
  exact hb

end
end DMMAC
