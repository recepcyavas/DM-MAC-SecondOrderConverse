import DMMACProof.MACGaussianNoise
import DMMACProof.NoiseInteractionDispersion
import DMMACProof.PartCReferenceShift
import DMMACProof.TableConcentration

/-! The projected one-use noise variance and its exact mean and concentration
on the original retained message law. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- Directional evaluation of the conditional-noise part of the dispersion. -/
def noiseDirectionalDispersion (W : Channel X₁ X₂ Y) (p : X₁ → ℝ) (q : X₂ → ℝ)
    (u : Fin 2 → ℝ) : ℝ :=
  dotProduct u ((noiseDispersion W p q (infoDensity W p q)).mulVec u)

/-- Conditional variance table for one channel use. -/
def projectedNoiseRow (W : Channel X₁ X₂ Y) (p : X₁ → ℝ) (q : X₂ → ℝ)
    (u : Fin 2 → ℝ) (a : X₁ × X₂) : ℝ :=
  let d (y : Y) (i : Fin 2) := infoDensity W p q (a,y) i
  expect (W.transition a) (fun y => (∑ i, u i*(d y i - expect (W.transition a) (fun y' => d y' i)))^2)

private theorem centered_covariance_eq {T : Type*} [Fintype T] {p : T → ℝ}
    (hp : IsPMF p) (f g : T → ℝ) :
    expect p (fun z => (f z-expect p f)*(g z-expect p g)) =
      expect p (fun z => f z*g z)-expect p f*expect p g := by
  have h : (fun z => (f z-expect p f)*(g z-expect p g)) =
      fun z => f z*g z-expect p f*g z-expect p g*f z+expect p f*expect p g := by
    funext z
    ring
  rw [h,expect_add,expect_sub,expect_sub,expect_const_mul,expect_const_mul,expect_const hp]
  ring

private theorem covariance_projected_eq {T : Type*} [Fintype T] {p : T → ℝ}
    (hp : IsPMF p) (d : T → Fin 2 → ℝ) (u : Fin 2 → ℝ) :
    expect p (fun y => (∑ i, u i*(d y i-expect p (fun z => d z i)))^2) =
      ∑ i, ∑ j, (u i*u j)*finiteCovariance p d i j := by
  have he (y : T) :
      (∑ i, u i*(d y i-expect p (fun z => d z i)))^2 =
        ∑ i, ∑ j, (u i*u j)*((d y i-expect p (fun z => d z i))*
          (d y j-expect p (fun z => d z j))) := by
    rw [pow_two, sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [he,expect_sum,expect_const_mul,centered_covariance_eq hp]
  rfl

theorem noiseDirectionalDispersion_eq_rows (W : Channel X₁ X₂ Y)
    (p : X₁ → ℝ) (q : X₂ → ℝ) (u : Fin 2 → ℝ) :
    noiseDirectionalDispersion W p q u = expect (prodDist p q) (projectedNoiseRow W p q u) := by
  have h (a : X₁ × X₂) := covariance_projected_eq (W.stochastic a)
    (fun y => infoDensity W p q (a,y)) u
  unfold projectedNoiseRow
  simp_rw [h,expect_sum,expect_const_mul]
  unfold noiseDirectionalDispersion noiseDispersion Matrix.mulVec dotProduct
  simp only [Matrix.of_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem noiseDirectionalDispersion_nonneg (W : Channel X₁ X₂ Y)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hp : IsPMF p) (hq : IsPMF q) (u : Fin 2 → ℝ) :
    0 ≤ noiseDirectionalDispersion W p q u := by
  rw [noiseDirectionalDispersion_eq_rows]
  exact expect_nonneg (hp.prodDist hq).nonneg (fun a =>
    expect_nonneg (W.stochastic a).nonneg (fun _ => sq_nonneg _))

/-- Common bound on the magnitude of the projected centered information density
for every input pair and every output symbol. -/
def projectedNoiseBound (W : Channel X₁ X₂ Y) (u : Fin 2 → ℝ) : ℝ :=
  2*densityLogBound W*(∑ k, |u k|)

theorem projectedNoiseBound_nonneg (W : Channel X₁ X₂ Y)
    (hW : ∀ a y, 0 < W.transition a y) (u : Fin 2 → ℝ) : 0 ≤ projectedNoiseBound W u := by
  unfold projectedNoiseBound
  exact mul_nonneg (mul_nonneg (by norm_num) (densityLogBound_nonneg W hW))
    (sum_nonneg fun _ _ => abs_nonneg _)

private theorem projected_centered_density_abs_le (W : Channel X₁ X₂ Y)
    (hW : ∀ a y, 0 < W.transition a y)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (u : Fin 2 → ℝ) (a : X₁ × X₂) (y : Y) :
    |∑ k, u k*(infoDensity W p q (a,y) k -
      expect (W.transition a) (fun y' => infoDensity W p q (a,y') k))| ≤ projectedNoiseBound W u := by
  let L := densityLogBound W
  let d (k : Fin 2) (z : Y) := infoDensity W p q (a,z) k
  let r := W.transition a
  have hr : IsPMF r := W.stochastic _
  have hD (k : Fin 2) (z : Y) : |d k z| ≤ L := infoDensity_abs_le W hW hp hq _ _
  have hM (k : Fin 2) : |expect r (d k)| ≤ L := by
    apply abs_le.2
    constructor
    · rw [← expect_const hr (-L)]
      exact expect_mono hr.nonneg (fun z => (abs_le.1 (hD k z)).1)
    · rw [← expect_const hr L]
      exact expect_mono hr.nonneg (fun z => (abs_le.1 (hD k z)).2)
  change |∑ k, u k*(d k y-expect r (d k))| ≤ _
  apply (abs_sum_le_sum_abs _ _).trans
  rw [projectedNoiseBound,mul_sum]
  apply sum_le_sum
  intro k _
  rw [abs_mul,mul_comm (2*L)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have ht := (abs_sub (d k y) (expect r (d k))).trans (add_le_add (hD k y) (hM k))
  linarith only [ht]

theorem projectedNoiseRow_abs_le (W : Channel X₁ X₂ Y) (hW : ∀ a y, 0 < W.transition a y)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (u : Fin 2 → ℝ) (a : X₁ × X₂) : |projectedNoiseRow W p q u a| ≤ (projectedNoiseBound W u)^2 := by
  unfold projectedNoiseRow
  rw [abs_of_nonneg (expect_nonneg (W.stochastic a).nonneg (fun _ => sq_nonneg _))]
  rw [← expect_const (W.stochastic a) ((projectedNoiseBound W u)^2)]
  apply expect_mono (W.stochastic a).nonneg
  intro y
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
    (projected_centered_density_abs_le W hW hp hq u a y) 2

theorem noiseDirectionalDispersion_abs_le (W : Channel X₁ X₂ Y) (hW : ∀ a y, 0 < W.transition a y)
    {p : X₁ → ℝ} {q : X₂ → ℝ} (hp : IsPMF p) (hq : IsPMF q) (u : Fin 2 → ℝ) :
    |noiseDirectionalDispersion W p q u| ≤ (projectedNoiseBound W u)^2 := by
  rw [abs_of_nonneg (noiseDirectionalDispersion_nonneg W hp hq u),noiseDirectionalDispersion_eq_rows]
  rw [← expect_const (hp.prodDist hq) ((projectedNoiseBound W u)^2)]
  exact expect_mono (hp.prodDist hq).nonneg (fun a =>
    (le_abs_self _).trans (projectedNoiseRow_abs_le W hW hp hq u a))

variable {n M₁ M₂ : ℕ} {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

theorem rectNoiseVariance_eq_rows (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (u : Fin 2 → ℝ) (m : A × B) :
    rectNoiseVariance W c u m =
      (∑ t, projectedNoiseRow W (rectInput₁ c A t) (rectInput₂ c B t) u
        (c.enc₁ m.1.val t,c.enc₂ m.2.val t))/(n:ℝ) := rfl

theorem rectNoiseVariance_nonneg (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (u : Fin 2 → ℝ) (m : A × B) : 0 ≤ rectNoiseVariance W c u m := by
  unfold rectNoiseVariance
  exact div_nonneg (sum_nonneg fun t _ => expect_nonneg (W.stochastic _).nonneg
    (fun _ => sq_nonneg _)) (Nat.cast_nonneg _)

/-- The unconditional mean of the conditional noise variance is the average
of the directional one-use dispersions at the retained marginals. -/
theorem rectNoiseVariance_mean (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (u : Fin 2 → ℝ) :
    expect (prodDist (uniformPMF A) (uniformPMF B)) (rectNoiseVariance W c u) =
      (∑ t, noiseDirectionalDispersion W (rectInput₁ c A t) (rectInput₂ c B t) u)/(n:ℝ) := by
  let μ := prodDist (uniformPMF A) (uniformPMF B)
  have he (t : Fin n) : expect μ (fun z : A × B =>
      projectedNoiseRow W (rectInput₁ c A t) (rectInput₂ c B t) u (c.enc₁ z.1.val t,c.enc₂ z.2.val t)) =
      noiseDirectionalDispersion W (rectInput₁ c A t) (rectInput₂ c B t) u := by
    let f := projectedNoiseRow W (rectInput₁ c A t) (rectInput₂ c B t) u
    let k := fun z : A × B => (c.enc₁ z.1.val t,c.enc₂ z.2.val t)
    have hd : InfoTheory.dist μ k = prodDist (rectInput₁ c A t) (rectInput₂ c B t) := by
      funext a
      rcases a with ⟨i,j⟩
      exact dist_prodDist_pair (uniformPMF A) (uniformPMF B)
        (fun m : A => c.enc₁ m.val t) (fun m : B => c.enc₂ m.val t) i j
    rw [noiseDirectionalDispersion_eq_rows]
    change expect μ (fun z => f (k z)) = expect (prodDist (rectInput₁ c A t) (rectInput₂ c B t)) f
    rw [← hd]
    simpa only [expect,mul_comm] using (sum_dist_mul μ k f).symm
  have hfun : rectNoiseVariance W c (A := A) (B := B) u =
      fun z => (∑ t, projectedNoiseRow W (rectInput₁ c A t) (rectInput₂ c B t) u
        (c.enc₁ z.1.val t,c.enc₂ z.2.val t))/(n:ℝ) :=
    funext (rectNoiseVariance_eq_rows W c u)
  rw [hfun]
  simp only [div_eq_inv_mul,expect_const_mul,expect_sum]
  exact congrArg (fun x => (n:ℝ)⁻¹*x) (sum_congr rfl (fun t _ => he t))

private theorem expect_div_const {T : Type*} [Fintype T] (p f : T → ℝ) (a : ℝ) :
    expect p (fun z => f z/a) = expect p f/a := by
  simp only [div_eq_inv_mul,expect_const_mul]

/-- Mean absolute fluctuation of the normalized table, using the original
uniform measures on both retained message sets. -/
theorem rectNoiseVariance_concentration (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hW : ∀ a y, 0 < W.transition a y) (hA : A.Nonempty) (hB : B.Nonempty) (hn : 0 < n)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B)) (u : Fin 2 → ℝ)
    {KH KΦ : ℝ}
    (hb₁ : CodebookPartitionBounds n (fun i : A => c.enc₁ i.val)
      (rectInput₁ c A) (codeScore₁ W c A B) KH KΦ P)
    (hb₂ : CodebookPartitionBounds n (fun i : B => c.enc₂ i.val)
      (rectInput₂ c B) (codeScore₂ W c A B) KH KΦ S)
    (hs : 0 ≤ 2*rectBeta n+KΦ*rectDelta n) :
    let μ := prodDist (uniformPMF A) (uniformPMF B)
    let V := rectNoiseVariance W c (A := A) (B := B) u
    let d := (Fintype.card X₁:ℝ)+Fintype.card X₂
    expect μ (fun m => |V m-expect μ V|) ≤
      Real.sqrt ((d*(2*rectBeta n+KΦ*rectDelta n))*(projectedNoiseBound W u)^4/(n:ℝ)) := by
  intro μ V d
  let : Nonempty A := hA.coe_sort
  let : Nonempty B := hB.coe_sort
  let ψ (t : Fin n) (a : X₁) (b : X₂) :=
    projectedNoiseRow W (rectInput₁ c A t) (rectInput₂ c B t) u (a,b)
  let B₀ := projectedNoiseBound W u
  let F (m : A × B) := ∑ t, ψ t (c.enc₁ m.1.val t) (c.enc₂ m.2.val t)
  have hf (m : A × B) : V m = F m/(n:ℝ) := rectNoiseVariance_eq_rows W c u m
  have htable (dA : DecidableEq A) (dB : DecidableEq B) :
      letI : DecidableEq A := dA
      letI : DecidableEq B := dB
      ∀ (P' : Finpartition (univ : Finset A)) (S' : Finpartition (univ : Finset B)),
        CodebookPartitionBounds n (fun i : A => c.enc₁ i.val)
          (rectInput₁ c A) (codeScore₁ W c A B) KH KΦ P' →
        CodebookPartitionBounds n (fun j : B => c.enc₂ j.val)
          (rectInput₂ c B) (codeScore₂ W c A B) KH KΦ S' →
        expect μ (fun m => |F m-expect μ F|) ≤
          Real.sqrt ((d*(2*rectBeta n+KΦ*rectDelta n))*∑ _t : Fin n, (B₀^2)^2) := by
    have hdA : dA = Classical.decEq A := Subsingleton.elim _ _
    have hdB : dB = Classical.decEq B := Subsingleton.elim _ _
    subst dA
    subst dB
    intro P' S' hP hS
    exact codebook_table_concentration P' S' (fun i : A => c.enc₁ i.val) (fun j : B => c.enc₂ j.val)
      (rectInput₁ c A) (rectInput₂ c B) ψ (fun _ => B₀^2)
      (fun t a b => projectedNoiseRow_abs_le W hW (rectInput₁_isPMF c A hA t)
        (rectInput₂_isPMF c B hB t) u (a,b)) hP hS hs
  have h := htable (inferInstance : DecidableEq A) (inferInstance : DecidableEq B) P S hb₁ hb₂
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  change expect μ (fun m => |F m-expect μ F|) ≤ _ at h
  simp only [← pow_mul,show (2:ℕ)*2=4 by decide,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h
  have hfluct : expect μ (fun m => |V m-expect μ V|) =
      expect μ (fun m => |F m-expect μ F|)/(n:ℝ) := by
    rw [show V = (fun m => F m/(n:ℝ)) from funext hf,expect_div_const]
    simp only [← sub_div,abs_div,abs_of_pos hN,expect_div_const]
  rw [hfluct]
  refine (div_le_div_of_nonneg_right h hN.le).trans_eq ?_
  let D := d*(2*rectBeta n+KΦ*rectDelta n)*B₀^4
  have hD : 0 ≤ D := by dsimp [D,d]; positivity
  change Real.sqrt ((d*(2*rectBeta n+KΦ*rectDelta n))*((n:ℝ)*B₀^4))/(n:ℝ) =
    Real.sqrt (D/(n:ℝ))
  rw [show (d*(2*rectBeta n+KΦ*rectDelta n))*((n:ℝ)*B₀^4) = (n:ℝ)*D by dsimp [D]; ring,
    Real.sqrt_mul hN.le,Real.sqrt_div hD (n:ℝ)]
  have hsqrt : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hN
  apply (div_eq_div_iff hN.ne' hsqrt.ne').2
  calc
    _ = Real.sqrt D * (Real.sqrt (n:ℝ))^2 := by ring
    _ = _ := by rw [Real.sq_sqrt hN.le]

end
end DMMAC
