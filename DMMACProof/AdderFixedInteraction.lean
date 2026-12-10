import DMMACProof.AdderCubicCell
import DMMACProof.AdderConverseReduction
import DMMACProof.PositionAverages
import DMMACProof.SmoothedDensityComparison
import DMMACProof.UniformBilinearForm
import DMMACProof.CellBilinearExpectation

/-! The interaction at the optimizing input law for generalized adders. -/
namespace DMMAC

open InfoTheory Filter Topology Asymptotics
open Finset hiding expect
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def adderFixedInteractionTable (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (u : Fin 2 → ℝ) (a b : Bool) : ℝ :=
  ∑ k, u k*expect (W.transition (a,b)) (fun y => infoDensity W p q ((a,b),y) k)

def adderFixedInteractionCoefficient (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (u : Fin 2 → ℝ) : ℝ :=
  ∑ a, ∑ b, adderFixedInteractionTable W p q u a b *
    binaryIndicatorDirection a*binaryIndicatorDirection b

private def bitVariance (a : ℝ) : ℝ := a*(1-a)

private theorem categoricalCovariance_binary {p : Bool → ℝ} (hp : IsPMF p) (a b : Bool) :
    categoricalCovariance p (a,b) =
      bitVariance (p true)*binaryIndicatorDirection a*binaryIndicatorDirection b := by
  have h := hp.sum_eq_one
  rw [Fintype.sum_bool] at h
  have he : p false = 1-p true := by linarith
  cases a <;> cases b <;>
    simp [categoricalCovariance,binaryIndicatorDirection,bitVariance,he] <;> ring

/-- At fixed binary marginals, the projected interaction dispersion contains
the product of the two Bernoulli variances. -/
theorem interactionDirectionalDispersion_eq_binary (W : Channel Bool Bool Y)
    {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) (u : Fin 2 → ℝ) :
    interactionDirectionalDispersion W p q u =
      (adderFixedInteractionCoefficient W p q u)^2*(p true*(1-p true))*(q true*(1-q true)) := by
  rw [interactionDirectionalDispersion_eq_oneUse W hp hq]
  change interactionOneUseTerm (adderFixedInteractionTable W p q u) p q = _
  simp [interactionOneUseTerm,adderFixedInteractionCoefficient,Fintype.sum_prod_type,
    categoricalCovariance_binary hp,categoricalCovariance_binary hq,binaryIndicatorDirection,bitVariance] <;> ring

def adderFixedInteraction (W : Channel Bool Bool Y) (p q : Bool → ℝ) (u : Fin 2 → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B) (m : A × B) : ℝ :=
  adderFixedInteractionCoefficient W p q u *
    (∑ t, binaryCenteredCellWord J (fun i => c.enc₁ i.val) m.1 t *
      binaryCenteredCellWord K (fun j => c.enc₂ j.val) m.2 t)/Real.sqrt (n:ℝ)

def adderFixedInteractionVariance (W : Channel Bool Bool Y) (p q : Bool → ℝ) (u : Fin 2 → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B) : ℝ :=
  expect (prodDist (cellUniform J) (cellUniform K))
    (fun m => (adderFixedInteraction W p q u c J K m)^2)

theorem adderFixedInteractionVariance_nonneg (W : Channel Bool Bool Y)
    (p q : Bool → ℝ) (u : Fin 2 → ℝ) (c : Code Bool Bool Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (hJ : J.Nonempty) (hK : K.Nonempty) :
    0 ≤ adderFixedInteractionVariance W p q u c J K :=
  expect_nonneg ((cellUniform_isPMF J hJ).prodDist (cellUniform_isPMF K hK)).nonneg
    (fun _ => sq_nonneg _)

private theorem fixed_scalar_bilinear_moment {M N I : Type*} [Fintype M] [Fintype N] [Fintype I]
    (p : M → ℝ) (q : N → ℝ) (X : M → I → ℝ) (Z : N → I → ℝ) :
    expect (prodDist p q) (fun m => (∑ t, X m.1 t*Z m.2 t)^2) =
      ∑ s, ∑ t, centeredScalarCov p X s t*centeredScalarCov q Z s t := by
  simp_rw [pow_two,sum_mul_sum,expect_sum]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  let f (m : M) := X m s*X m t
  let g (m : N) := Z m s*Z m t
  have he : (fun m : M × N => (X m.1 s*Z m.2 s)*(X m.1 t*Z m.2 t)) =
      fun m => f m.1*g m.2 := by funext m; dsimp [f,g]; ring
  rw [he,expect_prod_fst]
  simp_rw [expect_const_mul]
  rw [show (fun m => f m*expect q g) = (fun m => expect q g*f m) from funext fun _ => mul_comm _ _,
    expect_const_mul]
  exact mul_comm _ _

/-- The finite binary interaction moment, including all pairs of times. -/
theorem adderFixedInteractionVariance_exact (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (u : Fin 2 → ℝ) (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B) :
    adderFixedInteractionVariance W p q u c J K =
      ((adderFixedInteractionCoefficient W p q u)^2/(n:ℝ))*
        (∑ s, ∑ t, binaryCellCov J (fun i => c.enc₁ i.val) s t*
          binaryCellCov K (fun j => c.enc₂ j.val) s t) := by
  unfold adderFixedInteractionVariance adderFixedInteraction
  let H := adderFixedInteractionCoefficient W p q u
  let X := binaryCenteredCellWord J (fun i : A => c.enc₁ i.val)
  let Z := binaryCenteredCellWord K (fun j : B => c.enc₂ j.val)
  have he : (fun m : A × B => (H*(∑ t, X m.1 t*Z m.2 t)/Real.sqrt (n:ℝ))^2) =
      fun m => (H^2/(n:ℝ))*(∑ t, X m.1 t*Z m.2 t)^2 := by
    funext m
    rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  rw [he,expect_const_mul,fixed_scalar_bilinear_moment] <;> rfl

private def adderFixedDiagonal (W : Channel Bool Bool Y) (p q : Bool → ℝ) (u : Fin 2 → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B) : ℝ :=
  ((adderFixedInteractionCoefficient W p q u)^2/(n:ℝ))*
    ∑ t, bitVariance (adderCellProb₁ c J t)*bitVariance (adderCellProb₂ c K t)

private theorem fixed_moment_diag_error (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (u : Fin 2 → ℝ) (c : Code Bool Bool Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (hJ : J.Nonempty) (hK : K.Nonempty) :
    |adderFixedInteractionVariance W p q u c J K-adderFixedDiagonal W p q u c J K| ≤
      ((adderFixedInteractionCoefficient W p q u)^2/(n:ℝ))*
        (∑ s, ∑ t, |adderCellRows₁ c J s t*adderCellRows₂ c K s t|) := by
  let X := binaryCellCov J (fun i => c.enc₁ i.val)
  let Z := binaryCellCov K (fun j => c.enc₂ j.val)
  let F (s t : Fin n) := X s t*Z s t
  let R (s t : Fin n) := adderCellRows₁ c J s t*adderCellRows₂ c K s t
  have he (s t : Fin n) : F s t = (if t=s then F s s else 0)+R s t := by
    by_cases ht : t=s
    · subst t
      simp [R,adderCellRows₁,binaryCellOffDiag_apply]
    · simp [F,R,X,Z,adderCellRows₁,adderCellRows₂,binaryCellOffDiag_apply,ht,Ne.symm ht]
  have hsplit : (∑ s, ∑ t, F s t) = (∑ s, F s s)+∑ s, ∑ t, R s t := by
    calc
      _ = ∑ s, ∑ t, ((if t=s then F s s else 0)+R s t) := by
        exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => he s t
      _ = _ := by simp_rw [sum_add_distrib]; simp
  have hdiag (t : Fin n) :
      F t t = bitVariance (adderCellProb₁ c J t)*bitVariance (adderCellProb₂ c K t) := by
    unfold F X Z
    rw [binaryCellCov_diag J hJ,binaryCellCov_diag K hK] <;> rfl
  let C := (adderFixedInteractionCoefficient W p q u)^2/(n:ℝ)
  have hFsum : (∑ s, ∑ t, X s t*Z s t) = (∑ s, ∑ t, F s t) := rfl
  rw [adderFixedInteractionVariance_exact,hFsum,hsplit]
  simp_rw [hdiag]
  change |C*((∑ t, bitVariance (adderCellProb₁ c J t)*bitVariance (adderCellProb₂ c K t))+
      ∑ s, ∑ t, R s t)-C*(∑ t, bitVariance (adderCellProb₁ c J t)*bitVariance (adderCellProb₂ c K t))| ≤ _
  have hc : 0 ≤ C := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rw [mul_add,add_sub_cancel_left,abs_mul,abs_of_nonneg hc]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun s _ => abs_sum_le_sum_abs _ _

private theorem bitVariance_nonneg_le_one {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) :
    0 ≤ bitVariance a ∧ bitVariance a ≤ 1 := by
  have h := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  unfold bitVariance at *
  exact ⟨h,by nlinarith only [h₁,sq_nonneg a]⟩

private theorem bitVariance_abs_diff {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) : |bitVariance a-bitVariance b| ≤ |a-b| := by
  have h : |1-a-b| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show bitVariance a-bitVariance b = (a-b)*(1-a-b) by unfold bitVariance; ring,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) h

private theorem bitsVariance_abs_diff {p q r s : Bool → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (hr : IsPMF r) (hs : IsPMF s) :
    |bitVariance (p true)*bitVariance (q true)-bitVariance (r true)*bitVariance (s true)| ≤
      |p true-r true|+|q true-s true| := by
  let a := bitVariance (p true)
  let b := bitVariance (q true)
  let c := bitVariance (r true)
  let d := bitVariance (s true)
  obtain ⟨hb₀,hb₁⟩ := bitVariance_nonneg_le_one (hq.nonneg true) (hq.le_one true)
  obtain ⟨hc₀,hc₁⟩ := bitVariance_nonneg_le_one (hr.nonneg true) (hr.le_one true)
  change |a*b-c*d| ≤ _
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  have h₁ := bitVariance_abs_diff (hp.nonneg true) (hp.le_one true) (hr.nonneg true) (hr.le_one true)
  have h₂ := bitVariance_abs_diff (hq.nonneg true) (hq.le_one true) (hs.nonneg true) (hs.le_one true)
  rw [abs_mul,abs_mul,abs_of_nonneg hb₀,abs_of_nonneg hc₀]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg (a-c)) hb₁).trans h₁)
    ((mul_le_of_le_one_left (abs_nonneg (b-d)) hc₁).trans h₂)

private def adderFixedRetainedDiagonal (W : Channel Bool Bool Y) (p q : Bool → ℝ) (u : Fin 2 → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) : ℝ :=
  ((adderFixedInteractionCoefficient W p q u)^2/(n:ℝ))*
    ∑ t, bitVariance (rectInput₁ c A t true)*bitVariance (rectInput₂ c B t true)

private theorem bit_pmf_l1_le (p q : Bool → ℝ) : |p true-q true| ≤ marginalL1Shift p q := by
  exact single_le_sum (f := fun x => |p x-q x|) (fun _ _ => abs_nonneg _) (mem_univ true)

private theorem fixed_diagonal_cell_deviation (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (u : Fin 2 → ℝ) (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (J : Finset A) (K : Finset B) (hJ : J.Nonempty) (hK : K.Nonempty) :
    |adderFixedDiagonal W p q u c J K-adderFixedRetainedDiagonal W p q u c A B| ≤
      ((adderFixedInteractionCoefficient W p q u)^2/(n:ℝ))*∑ t, cellShiftSize c J K t := by
  unfold adderFixedDiagonal adderFixedRetainedDiagonal
  have hc : 0 ≤ (adderFixedInteractionCoefficient W p q u)^2/(n:ℝ) :=
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  rw [← mul_sub,abs_mul,abs_of_nonneg hc,← sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ hc
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t _
  have hd := bitsVariance_abs_diff (cellInput₁_isPMF c hJ t) (cellInput₂_isPMF c hK t)
    (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)
  exact hd.trans (add_le_add (bit_pmf_l1_le _ _) (bit_pmf_l1_le _ _))

omit [Nonempty Y] in
private theorem expect_fixed_labels {L : Type*} [Fintype L]
    (μ : RectangleObservation A B Y n → ℝ) (tags : RectangleObservation A B Y n → L) (f : L → ℝ) :
    expect (InfoTheory.dist μ tags) f = expect μ (fun z => f (tags z)) := by
  simpa only [expect,mul_comm] using sum_dist_mul μ tags f

private theorem fixed_diagonal_mean_deviation (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (u : Fin 2 → ℝ) (c : Code Bool Bool Y n M₁ M₂) (hn : 0 < n)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ}
    {KH KΦ : ℝ} (hKΦ : 0 ≤ KΦ)
    (hP : CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P)
    (hS : CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S) :
    let π := InfoTheory.dist (retainedJoint W c A B) (retainedPairTags P S)
    expect π (fun l => |adderFixedDiagonal W p q u c l.1.val l.2.val-
      adderFixedRetainedDiagonal W p q u c A B|) ≤
      (adderFixedInteractionCoefficient W p q u)^2*Real.sqrt (8*KΦ*rectDelta n/(n:ℝ)) := by
  intro π
  let μ := retainedJoint W c A B
  let tags := retainedPairTags P S (Y := Y) (n := n)
  let : Nonempty A := hA.coe_sort
  let : Nonempty B := hB.coe_sort
  have hπ : IsPMF π := (retainedJoint_isPMF W c hA hB).dist tags
  let V₁ (J : Finset A) := ‖cellMean J
    (centeredIndicatorStack (fun i : A => c.enc₁ i.val) (rectInput₁ c A))‖^2
  let V₂ (K : Finset B) := ‖cellMean K
    (centeredIndicatorStack (fun j : B => c.enc₂ j.val) (rectInput₂ c B))‖^2
  have hE₁ : expect μ (fun z => V₁ (P.part z.1.1)) ≤ KΦ*rectDelta n := by
    rw [← expect_fixed_labels μ (fun z => z.1.1) (fun i => V₁ (P.part i)),firstRetainedMessage_uniform W c A B hB]
    simpa only [V₁,uniform_cell_conditional_mean] using hP.mean_le
  have hE₂ : expect μ (fun z => V₂ (S.part z.1.2)) ≤ KΦ*rectDelta n := by
    rw [← expect_fixed_labels μ (fun z => z.1.2) (fun j => V₂ (S.part j)),secondRetainedMessage_uniform W c A B hA]
    simpa only [V₂,uniform_cell_conditional_mean] using hS.mean_le
  let T (l : P.parts × S.parts) := ∑ t, cellShiftSize c l.1.val l.2.val t
  let E (l : P.parts × S.parts) := ∑ t, (cellShiftSize c l.1.val l.2.val t)^2
  let C := (adderFixedInteractionCoefficient W p q u)^2
  let K := 8*KΦ*rectDelta n
  have hC : 0 ≤ C := sq_nonneg _
  have hK : 0 ≤ K := by dsimp [K,rectDelta]; positivity
  have hE : expect π E ≤ K := by
    calc
      _ ≤ expect π (fun l => 4*(V₁ l.1.val+V₂ l.2.val)) := by
        apply expect_mono hπ.nonneg
        intro l
        have h := cellShiftSize_energy c (P.nonempty_of_mem_parts l.1.property)
          (S.nonempty_of_mem_parts l.2.property)
        simpa only [E,V₁,V₂,Fintype.card_bool,Nat.cast_ofNat,show (2:ℝ)+2=4 by norm_num] using h
      _ ≤ _ := by
        change expect (InfoTheory.dist μ tags) _ ≤ K
        rw [expect_fixed_labels μ tags,expect_const_mul]
        change 4*expect μ (fun z => V₁ (P.part z.1.1)+V₂ (S.part z.1.2)) ≤ K
        rw [expect_add]
        calc
          _ ≤ 4*(KΦ*rectDelta n+KΦ*rectDelta n) :=
            mul_le_mul_of_nonneg_left (add_le_add hE₁ hE₂) (by norm_num)
          _ = K := by dsimp [K]; ring
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have hTh (l : P.parts × S.parts) : (T l)^2 ≤ (n:ℝ)*E l := by
    simpa [T,E] using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ => (1:ℝ))
      (cellShiftSize c l.1.val l.2.val)
  have hT : expect π T ≤ Real.sqrt ((n:ℝ)*K) := by
    have h := expect_cauchy_sq π hπ.nonneg (fun _ => (1:ℝ)) T
    simp only [one_mul,one_pow,expect_const hπ] at h
    apply Real.le_sqrt_of_sq_le
    exact h.trans ((expect_mono hπ.nonneg hTh).trans (by
      rw [expect_const_mul]; exact mul_le_mul_of_nonneg_left hE hN.le))
  calc
    _ ≤ expect π (fun l => (C/(n:ℝ))*T l) := expect_mono hπ.nonneg (fun l =>
      fixed_diagonal_cell_deviation W p q u c hA hB _ _
        (P.nonempty_of_mem_parts l.1.property) (S.nonempty_of_mem_parts l.2.property))
    _ ≤ _ := by
      rw [expect_const_mul]
      refine (mul_le_mul_of_nonneg_left hT (div_nonneg hC hN.le)).trans_eq ?_
      change (C/(n:ℝ))*Real.sqrt ((n:ℝ)*K) = C*Real.sqrt (K/(n:ℝ))
      rw [show (n:ℝ)*K = (n:ℝ)^2*(K/(n:ℝ)) by field_simp,
        Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hN.le]
      field_simp

private theorem adderFixedRetainedDiagonal_tendsto (W : Channel Bool Bool Y) {p q : Bool → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (u : Fin 2 → ℝ)
    (a b : (k : ℕ) → Fin (k+1) → Bool → ℝ)
    (ha : ∀ k t, IsPMF (a k t)) (hb : ∀ k t, IsPMF (b k t))
    (hbad : ∀ ρ > 0, Tendsto (fun k => ((badPositions p q (a k) (b k) ρ).card:ℝ)/(k+1:ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => ((adderFixedInteractionCoefficient W p q u)^2/(k+1:ℝ))*
      ∑ t, bitVariance (a k t true)*bitVariance (b k t true)) atTop
      (𝓝 (interactionDirectionalDispersion W p q u)) := by
  let F (k : ℕ) (t : Fin (k+1)) := bitVariance (a k t true)*bitVariance (b k t true)
  let v := bitVariance (p true)*bitVariance (q true)
  let C := (adderFixedInteractionCoefficient W p q u)^2
  have hFn (r s : Bool → ℝ) (hr : IsPMF r) (hs : IsPMF s) :
      0 ≤ bitVariance (r true)*bitVariance (s true) ∧ bitVariance (r true)*bitVariance (s true) ≤ 1 := by
    have ⟨h₁,h₂⟩ := bitVariance_nonneg_le_one (hr.nonneg true) (hr.le_one true)
    have ⟨h₃,h₄⟩ := bitVariance_nonneg_le_one (hs.nonneg true) (hs.le_one true)
    exact ⟨mul_nonneg h₁ h₃,by simpa only [one_mul] using mul_le_mul h₂ h₄ h₃ zero_le_one⟩
  have hBound (k : ℕ) (t : Fin (k+1)) : |F k t-v| ≤ 1 := by
    have ⟨h₀,h₁⟩ := hFn _ _ (ha k t) (hb k t)
    have ⟨h₂,h₃⟩ := hFn _ _ hp hq
    change 0 ≤ F k t at h₀
    change F k t ≤ 1 at h₁
    change 0 ≤ v at h₂
    change v ≤ 1 at h₃
    exact abs_le.mpr ⟨by linarith only [h₀,h₃],by linarith only [h₁,h₂]⟩
  have hT : Tendsto (fun k => (∑ t, F k t)/(k+1:ℝ)) atTop (𝓝 v) := by
    rw [Metric.tendsto_nhds]
    intro e he
    let bad (k : ℕ) := badPositions p q (a k) (b k) (e/2)
    have hcnt := hbad (e/2) (half_pos he)
    filter_upwards [hcnt.eventually (gt_mem_nhds (half_pos he))] with k hk
    have hg (t : Fin (k+1)) (ht : t ∉ bad k) : |F k t-v| ≤ e/2 := by
      have h := bitsVariance_abs_diff (ha k t) (hb k t) hp hq
      have hd : pmfL2Distance (a k t) p+pmfL2Distance (b k t) q ≤ e/2 := by
        simpa only [bad,badPositions,mem_filter,mem_univ,true_and,not_lt] using ht
      exact h.trans ((add_le_add (pmfL2Distance_abs_le _ _ true) (pmfL2Distance_abs_le _ _ true)).trans hd)
    have h := finite_average_error (Nat.succ_pos k) (F k) v 1 (e/2) (half_pos he).le
      (bad k) (hBound k) hg
    rw [Real.dist_eq]
    have h' : |(∑ t, F k t)/(k+1:ℝ)-v| ≤ e/2+((bad k).card:ℝ)/(k+1:ℝ) := by
      simpa only [Nat.cast_succ,one_mul] using h
    linarith only [h',show ((bad k).card:ℝ)/(k+1:ℝ) < e/2 from hk]
  rw [interactionDirectionalDispersion_eq_binary W hp hq u]
  change Tendsto (fun k : ℕ => (C/(k+1:ℝ))*∑ t, F k t) atTop (𝓝 (C * bitVariance (p true)*bitVariance (q true)))
  rw [mul_assoc]
  refine (hT.const_mul C).congr ?_
  intro k
  ring

private theorem fixed_interaction_smoothed_scale_tendsto :
    Tendsto (fun k : ℕ => smoothedRectScale (k+1)/(k+1:ℝ)) atTop (𝓝 0) := by
  have h := (log_pow_over_rpow_tendsto 3 (r := 1/2) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun k : ℕ => (Real.log ((k+1:ℕ):ℝ))^3/(((k+1:ℕ):ℝ)^(1/2:ℝ))) atTop (𝓝 0) at h
  simp only [← Real.sqrt_eq_rpow] at h
  refine h.congr (fun k => ?_)
  let N : ℝ := (k+1:ℕ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  rw [← Nat.cast_succ]
  change (Real.log N)^3/Real.sqrt N = (Real.sqrt N*(Real.log N)^2*Real.log N)/N
  apply (div_eq_div_iff hs.ne' hN.ne').2
  calc
    _ = (Real.log N)^3*(Real.sqrt N)^2 := by rw [Real.sq_sqrt hN.le]
    _ = _ := by ring

variable {W : Channel Bool Bool Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- The averaged conditional variance of the fixed interaction. The only
correlation input is the off-diagonal absolute-product conclusion of Lemma 14. -/
theorem adderFixedInteraction_variance_limit {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (u : Fin 2 → ℝ) (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    {KH KΦ : ℝ} (hKΦ : 0 ≤ KΦ) (hb : AdderPartitionsGood p q c r P S KH KΦ)
    (hbad : ∀ ρ > 0, Tendsto (fun k => ((badPositions p q
      (rectInput₁ (c.code k) (r k).first) (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)/(k+1:ℝ))
      atTop (𝓝 0))
    (hOff : Tendsto (fun k => expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
      (retainedPairTags (P k) (S k))) (fun l => ∑ i, ∑ j,
        |adderCellRows₁ (c.code k) l.1.val i j*adderCellRows₂ (c.code k) l.2.val i j|)/(k+1:ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun k => expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
      (retainedPairTags (P k) (S k))) (fun l => |adderFixedInteractionVariance W p q u
        (c.code k) l.1.val l.2.val-interactionDirectionalDispersion W p q u|)) atTop (𝓝 0) := by
  let C := (adderFixedInteractionCoefficient W p q u)^2
  let a := interactionDirectionalDispersion W p q u
  let R k := adderFixedRetainedDiagonal W p q u (c.code k) (r k).first (r k).second
  let π k := InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second) (retainedPairTags (P k) (S k))
  let Qt k (l : (P k).parts × (S k).parts) := adderFixedDiagonal W p q u (c.code k) l.1.val l.2.val
  let V k (l : (P k).parts × (S k).parts) := adderFixedInteractionVariance W p q u (c.code k) l.1.val l.2.val
  let E k (l : (P k).parts × (S k).parts) := ∑ i, ∑ j,
    |adderCellRows₁ (c.code k) l.1.val i j*adderCellRows₂ (c.code k) l.2.val i j|
  have hπ k : IsPMF (π k) :=
    (retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty).dist _
  have hR : Tendsto R atTop (𝓝 a) := by
    simpa only [R,a,adderFixedRetainedDiagonal,Nat.cast_succ] using
      adderFixedRetainedDiagonal_tendsto W hp hq u
        (fun k => rectInput₁ (c.code k) (r k).first) (fun k => rectInput₂ (c.code k) (r k).second)
        (fun k t => rectInput₁_isPMF (c.code k) (r k).first (r k).first_nonempty t)
        (fun k t => rectInput₂_isPMF (c.code k) (r k).second (r k).second_nonempty t) hbad
  have hR' : Tendsto (fun k => |R k-a|) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,sub_self,abs_zero] using (hR.sub_const a).norm
  have hs : Tendsto (fun k => C*Real.sqrt (8*KΦ*smoothedRectScale (k+1)/(k+1:ℝ))) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp
      (fixed_interaction_smoothed_scale_tendsto.const_mul (8*KΦ))).const_mul C
    simpa only [Function.comp_apply,mul_zero,Real.sqrt_zero,mul_div_assoc] using h
  have ht := ((hOff.const_mul C).add hs).add hR'
  simp only [mul_zero,add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun k => expect_nonneg (hπ k).nonneg (fun _ => abs_nonneg _)
  · filter_upwards [hb] with k hk
    change expect (π k) (fun l => |V k l-a|) ≤ _
    have h₁ : expect (π k) (fun l => |V k l-Qt k l|) ≤ C*(expect (π k) (E k)/(k+1:ℝ)) := by
      calc
        _ ≤ expect (π k) (fun l => (C/((k+1:ℕ):ℝ))*E k l) := expect_mono (hπ k).nonneg (fun l =>
          fixed_moment_diag_error W p q u (c.code k) _ _
            ((P k).nonempty_of_mem_parts l.1.property) ((S k).nonempty_of_mem_parts l.2.property))
        _ = _ := by rw [expect_const_mul,Nat.cast_succ]; ring
    have hlog : 0 ≤ Real.log ((k+1:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have h₂ : expect (π k) (fun l => |Qt k l-R k|) ≤
        C*Real.sqrt (8*KΦ*smoothedRectScale (k+1)/(k+1:ℝ)) := by
      have he := fixed_diagonal_mean_deviation W p q u (c.code k) (Nat.succ_pos k)
        (r k).first_nonempty (r k).second_nonempty (P k) (S k) (mul_nonneg hKΦ hlog) hk.1 hk.2
      have hscale : 8*(KΦ*Real.log ((k+1:ℕ):ℝ))*rectDelta (k+1) =
          8*KΦ*smoothedRectScale (k+1) := by unfold smoothedRectScale; ring
      rw [hscale] at he
      simpa only [π,Qt,R,C,Nat.cast_succ] using he
    calc
      _ ≤ expect (π k) (fun l => |V k l-Qt k l|+|Qt k l-R k|+|R k-a|) := by
        apply expect_mono (hπ k).nonneg
        intro l
        rw [show V k l-a=(V k l-Qt k l)+(Qt k l-R k)+(R k-a) by ring]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = expect (π k) (fun l => |V k l-Qt k l|)+expect (π k) (fun l => |Qt k l-R k|)+|R k-a| := by
        rw [expect_add,expect_add,expect_const (hπ k)]
      _ ≤ _ := add_le_add (add_le_add h₁ h₂) le_rfl

private theorem adderFixedInteraction_eq_matrix (W : Channel Bool Bool Y)
    (p q : Bool → ℝ) (u : Fin 2 → ℝ) (c : Code Bool Bool Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (m : J × K) :
    ⟪matrixImage (Matrix.diagonal (fun _ : Fin n => adderFixedInteractionCoefficient W p q u))
      (binaryCellVector K (fun j => c.enc₂ j.val) m.2),
      binaryCellVector J (fun i => c.enc₁ i.val) m.1⟫_ℝ/Real.sqrt (n:ℝ) =
      adderFixedInteraction W p q u c J K (m.1.val,m.2.val) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,matrixImage,Matrix.mulVec_diagonal,
    WithLp.ofLp_toLp,binaryCellVector,adderFixedInteraction,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

private def fixedBilinearBound (W : Channel Bool Bool Y) (p q : Bool → ℝ) (u : Fin 2 → ℝ) : ℝ :=
  max 1 |adderFixedInteractionCoefficient W p q u|

private theorem fixedBilinearBound_ge_one (W : Channel Bool Bool Y) (p q : Bool → ℝ) (u : Fin 2 → ℝ) :
    1 ≤ fixedBilinearBound W p q u := le_max_left _ _

set_option maxHeartbeats 650000 in
private def fixedBilinearExperiment (W : Channel Bool Bool Y) (p q : Bool → ℝ) (u : Fin 2 → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (hn : 0 < n)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ v₀ : ℝ}
    (hP : CodebookPartitionBounds n (fun i => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P)
    (hS : CodebookPartitionBounds n (fun j => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S)
    (l : P.parts × S.parts) (hv : adderFixedInteractionVariance W p q u c l.1.val l.2.val ≤ v₀) :
    FiniteBilinearExperiment n (fixedBilinearBound W p q u) v₀ := by
  let J := l.1.val
  let K := l.2.val
  have hJ : J.Nonempty := P.nonempty_of_mem_parts l.1.property
  have hK : K.Nonempty := S.nonempty_of_mem_parts l.2.property
  let : Nonempty J := hJ.coe_sort
  let : Nonempty K := hK.coe_sort
  let H := adderFixedInteractionCoefficient W p q u
  let C := fixedBilinearBound W p q u
  have hC : 1 ≤ C := fixedBilinearBound_ge_one W p q u
  let U := binaryCellVector J (fun i => c.enc₁ i.val)
  let Z := binaryCellVector K (fun j => c.enc₂ j.val)
  have hU := (binaryCellVector_bounds J hJ _ (rectInput₁ c A) (hP.mgf_bound J l.1.property)
    (hP.variance_bound J l.1.property) (hP.covariance_bound J l.1.property)).1
  have hZ := (binaryCellVector_bounds K hK _ (rectInput₂ c B) (hS.mgf_bound K l.2.property)
    (hS.variance_bound K l.2.property) (hS.covariance_bound K l.2.property)).1
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hβ : rectBeta n ≤ (logScale n)^5 :=
    pow_le_pow_left₀ (Real.log_nonneg hn') (le_max_right 1 (Real.log n)) 5
  have hDim : (n:ℝ) ≤ C*n := le_mul_of_one_le_left (Nat.cast_nonneg n) hC
  refine
    { d₁ := n
      d₂ := n
      dim₁ := hDim
      dim₂ := hDim
      M := J
      N := K
      finiteM := inferInstance
      finiteN := inferInstance
      p := uniformPMF J
      q := uniformPMF K
      isPMFp := uniformPMF_isPMF
      isPMFq := uniformPMF_isPMF
      posp := uniform_cell_subtype_positive J
      U := U
      Z := Z
      H := Matrix.diagonal (fun _ => H)
      matrixNorm := ?_
      boundU := hU.mono hDim hβ le_rfl
      boundZ := hZ.mono hDim hβ le_rfl
      momentBound := ?_ }
  · rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (x := fun _ : Fin n => H) (zero_le_one.trans hC)).2
    intro i
    exact (Real.norm_eq_abs H).le.trans (le_max_right _ _)
  · change expect (prodDist (uniformPMF J) (uniformPMF K))
      (fun m => (⟪matrixImage (Matrix.diagonal (fun _ : Fin n => H)) (Z m.2),U m.1⟫_ℝ/Real.sqrt (n:ℝ))^2) ≤ v₀
    simp_rw [H,U,Z,adderFixedInteraction_eq_matrix]
    exact (expect_cell_subtypes J K (fun m => (adderFixedInteraction W p q u c J K m)^2)).trans_le hv

set_option maxHeartbeats 700000 in
private theorem fixedBilinearExperiment_error (W : Channel Bool Bool Y) (p q : Bool → ℝ) (u : Fin 2 → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (hn : 0 < n)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ v₀ : ℝ}
    (hP : CodebookPartitionBounds n (fun i => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P)
    (hS : CodebookPartitionBounds n (fun j => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S)
    (l : P.parts × S.parts) (hv : adderFixedInteractionVariance W p q u c l.1.val l.2.val ≤ v₀) :
    (fixedBilinearExperiment W p q u c hn P S hP hS l hv).error =
      ‖expectComplex (prodDist (cellUniform l.1.val) (cellUniform l.2.val))
        (fun m => cf (adderFixedInteraction W p q u c l.1.val l.2.val m)) -
          gaussianCF (adderFixedInteractionVariance W p q u c l.1.val l.2.val)‖ := by
  let J := l.1.val
  let K := l.2.val
  let E := fixedBilinearExperiment W p q u c hn P S hP hS l hv
  let F := adderFixedInteraction W p q u c J K
  have hs (m : J × K) : E.statistic m = F (m.1.val,m.2.val) :=
    adderFixedInteraction_eq_matrix W p q u c J K m
  have hv' : E.secondMoment = adderFixedInteractionVariance W p q u c J K := by
    change expect (prodDist (uniformPMF J) (uniformPMF K)) (fun m => (E.statistic m)^2) = _
    simp_rw [hs]
    exact expect_cell_subtypes J K (fun m => (F m)^2)
  change ‖expectComplex (prodDist (uniformPMF J) (uniformPMF K))
    (fun m => cf (E.statistic m))-Complex.exp (-(E.secondMoment:ℂ)/2)‖ = _
  rw [hv']
  simp_rw [hs]
  rw [expectComplex_cell_subtypes J K (fun m => cf (F m))]
  simp [F,J,K,gaussianCF,neg_div]

/-- Uniform characteristic-function error for the fixed interaction on
cells below the variance cutoff. -/
theorem adderFixedInteraction_uniform_cf
    (comp : VanHandelGaussianComparison.{0,0}) (hua : HuaGaussianDensityCoupling.{0,0})
    (tr : CaffarelliGaussianTransport.{0}) (conc : GaussianLipschitzConcentration.{0})
    (chen : ChenGaussianCumulantBound.{0}) (p q : Bool → ℝ) (u : Fin 2 → ℝ)
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    {KH KΦ v₀ : ℝ} (hv₀ : 0 ≤ v₀) (hb : AdderPartitionsGood p q c r P S KH KΦ) :
    ∃ δ : ℕ → ℝ, (∀ k, 0 ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ l : (P k).parts × (S k).parts,
        adderFixedInteractionVariance W p q u (c.code k) l.1.val l.2.val ≤ v₀ →
        ‖expectComplex (prodDist (cellUniform l.1.val) (cellUniform l.2.val))
            (fun m => cf (adderFixedInteraction W p q u (c.code k) l.1.val l.2.val m)) -
          gaussianCF (adderFixedInteractionVariance W p q u (c.code k) l.1.val l.2.val)‖ ≤ δ k := by
  obtain ⟨δ,hδ,hlim,he⟩ := FiniteBilinearExperiment.uniform_error comp hua tr conc chen
    (fixedBilinearBound W p q u) v₀ (fixedBilinearBound_ge_one W p q u) hv₀
  refine ⟨fun k => δ (k+1),fun k => hδ (k+1),hlim.comp (tendsto_add_atTop_nat 1),?_⟩
  filter_upwards [hb] with k hk
  intro l hv
  rw [← fixedBilinearExperiment_error W p q u (c.code k) (Nat.succ_pos k) (P k) (S k) hk.1 hk.2 l hv]
  exact he (k+1) _

end
end DMMAC
