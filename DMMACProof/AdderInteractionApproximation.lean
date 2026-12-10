import DMMACProof.BinaryInteractionApproximationBounds
import DMMACProof.AdderApproximationRates
import DMMACProof.AdderNoiseApproximation

/-! Approximate the cell's smoothed interaction by its fixed-optimizer counterpart. -/
namespace DMMAC
open InfoTheory Filter Topology Asymptotics
open Finset hiding expect
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {W : Channel Bool Bool Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def smoothedCellInteractionRaw (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (m : A × B) (i : Fin 2) : ℝ :=
  binaryCellBilinear J K (fun j => c.enc₁ j.val) (fun j => c.enc₂ j.val)
    (fun t => binaryTableCross (densityTableMean W
      (fun s a b y => smoothInfoDensity W n (cellInput₁ c J s) p (cellInput₂ c K s) q ((a,b),y) i) t)) m

def fixedCellInteractionRaw (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (m : A × B) (i : Fin 2) : ℝ :=
  binaryCellBilinear J K (fun j => c.enc₁ j.val) (fun j => c.enc₂ j.val)
    (fun t => binaryTableCross (densityTableMean W
      (fun _ a b y => infoDensity W p q ((a,b),y) i) t)) m

private def retainedCellInteractionRaw (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (m : A × B) (i : Fin 2) : ℝ :=
  binaryCellBilinear J K (fun j => c.enc₁ j.val) (fun j => c.enc₂ j.val)
    (fun t => binaryTableCross (densityTableMean W
      (fun s a b y => smoothedRectLetterDensity W c A B p q s ((a,b),y) i) t)) m

theorem fixedCellInteractionRaw_project (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (u : Fin 2 → ℝ) (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B) (m : A × B) :
    (∑ i, u i*fixedCellInteractionRaw W p q c J K m i)/Real.sqrt (n:ℝ) =
      adderFixedInteraction W p q u c J K m := by
  have hcoeff : adderFixedInteractionCoefficient W p q u =
      ∑ i, u i*binaryTableCross (fun a b =>
        expect (W.transition (a,b)) (fun y => infoDensity W p q ((a,b),y) i)) := by
    simp only [adderFixedInteractionCoefficient,adderFixedInteractionTable,Fintype.sum_bool,
      binaryIndicatorDirection,binaryTableCross,Fin.sum_univ_two]
    simp
    ring
  unfold fixedCellInteractionRaw binaryCellBilinear adderFixedInteraction
  rw [hcoeff]
  apply congrArg (fun a : ℝ => a/Real.sqrt (n:ℝ))
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum]
  exact sum_congr rfl (fun _ _ => by unfold densityTableMean; ring)

private theorem pairCell_expect_message (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) (l : P.parts × S.parts) (f : A × B → ℝ) :
    expect (pairCellLaw W c A B P S l) (fun z => f z.1) =
      expect (prodDist (cellUniform l.1.val) (cellUniform l.2.val)) f := by
  rw [pairCellLaw_eq_joint W c A B hA hB,finite_joint_expect]
  have he (m : A × B) : expect (W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val))
      (fun _ => f m) = f m := expect_const (W.blockLaw_isPMF _ _) _
  simp_rw [he]

private theorem cell_interaction_diff_sq_le (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) (l : P.parts × S.parts)
    (p q : Bool → ℝ) (i : Fin 2) (F : Fin n → ℝ) (hF : ∀ t, 0 ≤ F t)
    (h : ∀ t z, (smoothInfoDensity W n (cellInput₁ c l.1.val t) p (cellInput₂ c l.2.val t) q z i-
      smoothedRectLetterDensity W c A B p q t z i)^2 ≤ F t)
    (hm : BinaryCellMomentBounds l.2.val (fun j => c.enc₂ j.val) (2*rectBeta n)
      ((n:ℝ)^(3/4:ℝ))) :
    expect (pairCellLaw W c A B P S l) (fun z =>
      (smoothedCellInteractionRaw W p q c l.1.val l.2.val z.1 i-
        retainedCellInteractionRaw W p q c l.1.val l.2.val z.1 i)^2) ≤
      (32*rectBeta n)*∑ t, F t := by
  let f : Fin n → Bool → Bool → Y → ℝ := fun t a b y =>
    smoothInfoDensity W n (cellInput₁ c l.1.val t) p (cellInput₂ c l.2.val t) q ((a,b),y) i
  let g : Fin n → Bool → Bool → Y → ℝ := fun t a b y =>
    smoothedRectLetterDensity W c A B p q t ((a,b),y) i
  let d t := binaryTableCross (densityTableMean W f t)-binaryTableCross (densityTableMean W g t)
  have hd (t : Fin n) : (d t)^2 ≤ 16*F t := by
    have h₁ : |d t| ≤ 4*Real.sqrt (F t) :=
      binaryTableCross_abs_diff _ _ (fun a b => densityTableMean_abs_diff W f g t a b
        (fun y => Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using h t ((a,b),y))))
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs,mul_pow,Real.sq_sqrt (hF t)] at h₂
    norm_num at h₂ ⊢
    exact h₂
  have hβ : 0 ≤ rectBeta n := by unfold rectBeta; positivity
  rw [pairCell_expect_message c hA hB P S l (fun m =>
    (smoothedCellInteractionRaw W p q c l.1.val l.2.val m i-
      retainedCellInteractionRaw W p q c l.1.val l.2.val m i)^2)]
  unfold smoothedCellInteractionRaw retainedCellInteractionRaw
  simp_rw [binaryCellBilinear_sub]
  refine (binaryCellBilinear_sq_le l.1.val l.2.val (P.nonempty_of_mem_parts l.1.property)
    (S.nonempty_of_mem_parts l.2.property) _ _ d (by positivity) hm).trans ?_
  rw [show (32*rectBeta n)*(∑ t, F t) = (2*rectBeta n)*(∑ t, 16*F t) by rw [← mul_sum]; ring]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => hd t) (by positivity)

private theorem retained_interaction_diff_sq_le (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) (l : P.parts × S.parts)
    (p q : Bool → ℝ) (i : Fin 2) (bad : Finset (Fin n))
    {d₀ D : ℝ} (hd₀ : 0 ≤ d₀) (hD : 0 ≤ D)
    (hgood : ∀ t ∉ bad, ∀ z,
      |smoothedRectLetterDensity W c A B p q t z i-infoDensity W p q z i| ≤ d₀)
    (hbound : ∀ t z, |smoothedRectLetterDensity W c A B p q t z i-infoDensity W p q z i| ≤ D)
    (hm : BinaryCellMomentBounds l.2.val (fun j => c.enc₂ j.val) (2*rectBeta n)
      ((n:ℝ)^(3/4:ℝ))) :
    expect (pairCellLaw W c A B P S l) (fun z =>
      (retainedCellInteractionRaw W p q c l.1.val l.2.val z.1 i-
        fixedCellInteractionRaw W p q c l.1.val l.2.val z.1 i)^2) ≤
      2*((4*d₀)^2*((n:ℝ)+∑ s, ∑ t, |adderCellRows₁ c l.1.val s t*adderCellRows₂ c l.2.val s t|)+
        (2*rectBeta n)*((bad.card:ℝ)*(4*D)^2)) := by
  let J := l.1.val
  let K := l.2.val
  have hJ := P.nonempty_of_mem_parts l.1.property
  have hK := S.nonempty_of_mem_parts l.2.property
  let f : Fin n → Bool → Bool → Y → ℝ := fun t a b y =>
    smoothedRectLetterDensity W c A B p q t ((a,b),y) i
  let g : Fin n → Bool → Bool → Y → ℝ := fun _ a b y => infoDensity W p q ((a,b),y) i
  let d t := binaryTableCross (densityTableMean W f t)-binaryTableCross (densityTableMean W g t)
  let u t := if t ∈ bad then 0 else d t
  let v t := if t ∈ bad then d t else 0
  let H e := binaryCellBilinear J K (fun j => c.enc₁ j.val) (fun j => c.enc₂ j.val) e
  let law := prodDist (cellUniform J) (cellUniform K)
  have hpmf := (cellUniform_isPMF J hJ).prodDist (cellUniform_isPMF K hK)
  have hβ : 0 ≤ rectBeta n := by unfold rectBeta; positivity
  have hdu (t : Fin n) : |u t| ≤ 4*d₀ := by
    by_cases ht : t ∈ bad
    · simp only [u,if_pos ht,abs_zero]; positivity
    · simpa only [u,if_neg ht] using (binaryTableCross_abs_diff (densityTableMean W f t)
        (densityTableMean W g t) (fun a b => densityTableMean_abs_diff W f g t a b
          (fun y => hgood t ht ((a,b),y))))
  have hdv (t : Fin n) : (v t)^2 ≤ (if t ∈ bad then (4*D)^2 else 0) := by
    by_cases ht : t ∈ bad
    · have hb : |d t| ≤ 4*D := binaryTableCross_abs_diff _ _ (fun a b =>
        densityTableMean_abs_diff W f g t a b (fun y => hbound t ((a,b),y)))
      simpa only [v,if_pos ht,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
    · simp [v,ht]
  have hu := binaryCellBilinear_sq_le_correlation J K hJ hK
    (fun j => c.enc₁ j.val) (fun j => c.enc₂ j.val) u (by positivity) hdu
  have hv : expect law (fun m => (H v m)^2) ≤ (2*rectBeta n)*((bad.card:ℝ)*(4*D)^2) := by
    refine (binaryCellBilinear_sq_le J K hJ hK _ _ v (by positivity) hm).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∑ t, (if t ∈ bad then (4*D)^2 else 0) := sum_le_sum fun t _ => hdv t
      _ = _ := by rw [← sum_filter]; simp
  have he (m : A × B) : H d m = H u m+H v m := by
    unfold H binaryCellBilinear
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases ht : t ∈ bad <;> simp [u,v,ht]
  rw [pairCell_expect_message c hA hB P S l (fun m =>
    (retainedCellInteractionRaw W p q c l.1.val l.2.val m i-
      fixedCellInteractionRaw W p q c l.1.val l.2.val m i)^2)]
  unfold retainedCellInteractionRaw fixedCellInteractionRaw
  simp_rw [binaryCellBilinear_sub]
  change expect law (fun m => (H d m)^2) ≤ _
  simp_rw [he]
  calc
    _ ≤ expect law (fun m => 2*((H u m)^2+(H v m)^2)) :=
      expect_mono hpmf.nonneg (fun m => by nlinarith only [sq_nonneg (H u m-H v m)])
    _ ≤ _ := by
      rw [expect_const_mul,expect_add]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ hv) (by norm_num)
      exact hu

private theorem interaction_approximation_sq_bound {X : Type*} [Fintype X]
    {μ : X → ℝ} (hμ : IsPMF μ) (a b d : X → ℝ) :
    expect μ (fun z => (a z-d z)^2) ≤
      2*(expect μ (fun z => (a z-b z)^2)+expect μ (fun z => (b z-d z)^2)) := by
  rw [← expect_add,← expect_const_mul]
  exact expect_mono hμ.nonneg (fun z => by nlinarith only [sq_nonneg (a z-2*b z+d z)])

private theorem interaction_pooled_le (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B))
    (g : P.parts × S.parts → RectangleObservation A B Y n → ℝ)
    (R : P.parts × S.parts → ℝ)
    (h : ∀ l, expect (pairCellLaw W c A B P S l) (g l) ≤ R l) :
    let μ := retainedJoint W c A B
    let tag := retainedPairTags P S (Y := Y) (n := n)
    expect μ (fun z => g (tag z) z) ≤ expect (InfoTheory.dist μ tag) R := by
  intro μ tag
  have hμ : IsPMF μ := retainedJoint_isPMF W c hA hB
  have hh := expect_label_rows hμ tag id g
  simp only [id_eq] at hh
  change expect μ (fun z => g (tag z) z) =
    ∑ l, InfoTheory.dist μ tag l * expect (pairCellLaw W c A B P S l) (g l) at hh
  rw [hh]
  apply sum_le_sum
  intro l _
  simpa only [expect,mul_comm] using mul_le_mul_of_nonneg_left (h l) ((hμ.dist tag).nonneg l)

/-- The smoothed and fixed interaction variables differ by a term with
vanishing normalized mean square under the actual retained law. -/
theorem adder_interaction_approximation
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (hf₁ : FullSupport p) (hf₂ : FullSupport q)
    {KH KΦ : ℝ} (hKΦ : 0 ≤ KΦ) (hb : AdderPartitionsGood p q c r P S KH KΦ)
    (hbad : ∀ ρ > 0, (fun k => ((badPositions p q (rectInput₁ (c.code k) (r k).first)
      (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)) =O[atTop] (fun k => smoothedRectScale (k+1)))
    (hOff : Tendsto (fun k => expect (InfoTheory.dist (retainedJoint W (c.code k) (r k).first (r k).second)
      (retainedPairTags (P k) (S k))) (fun l => ∑ s, ∑ t,
        |adderCellRows₁ (c.code k) l.1.val s t*adderCellRows₂ (c.code k) l.2.val s t|)/(k+1:ℝ))
      atTop (𝓝 0)) (i : Fin 2) :
    let μ (k : ℕ) := retainedJoint W (c.code k) (r k).first (r k).second
    let tag (k : ℕ) := retainedPairTags (P k) (S k) (Y := Y) (n := k+1)
    Tendsto (fun k => expect (μ k) (fun z =>
      ((smoothedCellInteractionRaw W p q (c.code k) (tag k z).1.val (tag k z).2.val z.1 i-
        fixedCellInteractionRaw W p q (c.code k) (tag k z).1.val (tag k z).2.val z.1 i)/
          Real.sqrt ((k+1:ℕ):ℝ))^2)) atTop (𝓝 0) := by
  intro μ tag
  let sc k z := smoothedCellInteractionRaw W p q (c.code k) (tag k z).1.val (tag k z).2.val z.1 i
  let rc k z := retainedCellInteractionRaw W p q (c.code k) (tag k z).1.val (tag k z).2.val z.1 i
  let fx k z := fixedCellInteractionRaw W p q (c.code k) (tag k z).1.val (tag k z).2.val z.1 i
  let ν k := InfoTheory.dist (μ k) (tag k)
  have hμ (k : ℕ) : IsPMF (μ k) :=
    retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty
  have hν (k : ℕ) : IsPMF (ν k) := (hμ k).dist _
  have hnonneg (a b : ∀ k, RectangleObservation (r k).first (r k).second Y (k+1) → ℝ) (k : ℕ) :
      0 ≤ expect (μ k) (fun z => (a k z-b k z)^2)/((k+1:ℕ):ℝ) :=
    div_nonneg (expect_nonneg (hμ k).nonneg (fun _ => sq_nonneg _)) (Nat.cast_nonneg _)
  let Bad (ρ : ℝ) (k : ℕ) := badPositions p q (rectInput₁ (c.code k) (r k).first)
    (rectInput₂ (c.code k) (r k).second) ρ
  have hB (ρ : ℝ) (hρ : 0 < ρ) :
      Tendsto (fun k => rectBeta (k+1)*(Real.log (k+1:ℕ))^2*((Bad ρ k).card:ℝ)/((k+1:ℕ):ℝ))
        atTop (𝓝 0) := by
    have h := adder_beta_log_normalized_of_isBigO (.of_forall fun k => Nat.cast_nonneg (Bad ρ k).card)
      (hbad ρ hρ) 1 2
    simpa only [pow_one] using h
  have hCR : Tendsto (fun k => expect (μ k) (fun z =>
      (sc k z-rc k z)^2)/((k+1:ℕ):ℝ)) atTop (𝓝 0) := by
    obtain ⟨ρ,L,D,hρ,hL,hD,hEnv⟩ := averaged_smoothedCellRectDensity_envelope W hp hq hf₁ hf₂
    let E (k : ℕ) := 2*KΦ*smoothedRectScale (k+1)
    let U (k : ℕ) := (32*rectBeta (k+1))*(2*L^2*E k+
      (2*D*Real.log (k+1:ℕ))^2*(2*((Bad (ρ/4) k).card:ℝ)+(16/ρ^2)*E k))/((k+1:ℕ):ℝ)
    have hs := ((adder_beta_log_budget_normalized 1 0).comp (tendsto_add_atTop_nat 1)).const_mul
      (32*(2*L^2)*(2*KΦ))
    have ht := ((adder_beta_log_budget_normalized 1 2).comp (tendsto_add_atTop_nat 1)).const_mul
      (32*(2*D)^2*(16/ρ^2)*(2*KΦ))
    have hu := (hB (ρ/4) (by positivity)).const_mul (32*(2*D)^2*2)
    have hU : Tendsto U atTop (𝓝 0) := by
      have h := (hs.add ht).add hu
      simp only [mul_zero,add_zero] at h
      exact h.congr (fun k => by simp only [U,E,Function.comp_apply,pow_zero,pow_one,mul_one]; ring)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
      (.of_forall (hnonneg sc rc)) ?_
    filter_upwards [hb,eventually_ge_atTop 2] with k hk hlen
    have hn : 3 ≤ k+1 := by omega
    let hA := (r k).first_nonempty
    let hB := (r k).second_nonempty
    obtain ⟨F,hF,hacc,havg⟩ := hEnv (c.code k) hn hA hB (P k) (S k) hk.1 hk.2
    have h := interaction_pooled_le (c.code k) hA hB (P k) (S k)
      (fun l z => (smoothedCellInteractionRaw W p q (c.code k) l.1.val l.2.val z.1 i-
        retainedCellInteractionRaw W p q (c.code k) l.1.val l.2.val z.1 i)^2)
      (fun l => (32*rectBeta (k+1))*∑ t, F l t)
      (fun l => cell_interaction_diff_sq_le (c.code k) hA hB (P k) (S k) l p q i (F l)
        (hF l) (fun t z => hacc l t z i) (binaryCellMomentBounds_of_partition _ hk.2 l.2.property))
    change expect (μ k) (fun z => (sc k z-rc k z)^2) ≤
      expect (ν k) (fun l => (32*rectBeta (k+1))*∑ t,F l t) at h
    rw [expect_const_mul] at h
    have havg' : expect (ν k) (fun l => ∑ t,F l t) ≤
        2*L^2*E k+(2*D*Real.log (k+1:ℕ))^2*(2*((Bad (ρ/4) k).card:ℝ)+(16/ρ^2)*E k) := by
      refine havg.trans_eq ?_
      simp only [E,smoothedRectScale,Bad]
      ring
    have hβ : 0 ≤ rectBeta (k+1) := by unfold rectBeta; positivity
    exact div_le_div_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left havg' (by positivity))) (by positivity)
  have hRF : Tendsto (fun k => expect (μ k) (fun z =>
      (rc k z-fx k z)^2)/((k+1:ℕ):ℝ)) atTop (𝓝 0) := by
    obtain ⟨D,hD,hGlobal⟩ := uniform_smoothInfoDensity_log_bound W hp hq hf₁ hf₂
    let G := ∑ z : (Bool × Bool) × Y, |infoDensity W p q z i|
    have hG : 0 ≤ G := sum_nonneg (fun _ _ => abs_nonneg _)
    have hg (z : (Bool × Bool) × Y) : |infoDensity W p q z i| ≤ G :=
      single_le_sum (fun z _ => abs_nonneg (infoDensity W p q z i)) (mem_univ z)
    apply tendsto_order.2
    constructor
    · intro x hx
      exact .of_forall fun k => hx.trans_le (hnonneg rc fx k)
    · intro x hx
      let η := min 1 (x/128)
      have hη : 0 < η := lt_min zero_lt_one (by positivity)
      have hη₁ : η ≤ 1 := min_le_left ..
      have hη₂ : η ≤ x/128 := min_le_right ..
      have hsmall : 2*(4*η)^2 < x := by
        nlinarith only [hη₂,hx,mul_nonneg hη.le (sub_nonneg.2 hη₁)]
      obtain ⟨ρ,hρ,hNear⟩ := smoothInfoDensity_approx_optimizer W hp hq hf₁ hf₂ hη
      let O k := expect (ν k) (fun l => ∑ s, ∑ t,
        |adderCellRows₁ (c.code k) l.1.val s t*adderCellRows₂ (c.code k) l.2.val s t|)
      let U (k : ℕ) :=
        2*(4*η)^2*(1+O k/((k+1:ℕ):ℝ))+
          (4*(4*(D+G))^2)*(rectBeta (k+1)*(Real.log (k+1:ℕ))^2*((Bad ρ k).card:ℝ)/((k+1:ℕ):ℝ))
      have hO : Tendsto (fun k => O k/((k+1:ℕ):ℝ)) atTop (𝓝 0) := by
        simpa only [O,ν,μ,tag,Nat.cast_add,Nat.cast_one] using hOff
      have hU : Tendsto U atTop (𝓝 (2*(4*η)^2)) := by
        have ha := (hO.const_add 1).const_mul (2*(4*η)^2)
        have hh := ha.add ((hB ρ hρ).const_mul (4*(4*(D+G))^2))
        simpa only [U,add_zero,mul_one,mul_zero] using hh
      filter_upwards [hb,eventually_ge_atTop 2,hU.eventually_lt_const hsmall] with k hk hlen hUk
      have hn : 3 ≤ k+1 := by omega
      have hlog : 1 ≤ Real.log ((k+1:ℕ):ℝ) :=
        (Real.le_log_iff_exp_le (by exact_mod_cast (Nat.succ_pos k))).2
          (Real.exp_one_lt_three.le.trans (by exact_mod_cast hn))
      let hA := (r k).first_nonempty
      let hB := (r k).second_nonempty
      let L := (D+G)*Real.log (k+1:ℕ)
      have hLg : 0 ≤ L := by dsimp [L]; positivity
      have hgood (t : Fin (k+1)) (ht : t ∉ Bad ρ k) (z : (Bool × Bool) × Y) :
          |smoothedRectLetterDensity W (c.code k) (r k).first (r k).second p q t z i-
            infoDensity W p q z i| ≤ η := by
        have he : pmfL2Distance (rectInput₁ (c.code k) (r k).first t) p+
            pmfL2Distance (rectInput₂ (c.code k) (r k).second t) q ≤ ρ := by
          simpa [Bad,badPositions] using ht
        exact hNear (Nat.succ_pos k) (rectInput₁_isPMF _ _ hA _) (rectInput₂_isPMF _ _ hB _) he z i
      have hbound (t : Fin (k+1)) (z : (Bool × Bool) × Y) :
          |smoothedRectLetterDensity W (c.code k) (r k).first (r k).second p q t z i-
            infoDensity W p q z i| ≤ L := by
        have htri : |smoothedRectLetterDensity W (c.code k) (r k).first (r k).second p q t z i -
            infoDensity W p q z i| ≤
            |smoothedRectLetterDensity W (c.code k) (r k).first (r k).second p q t z i| +
              |infoDensity W p q z i| := by
          simpa only [sub_zero,zero_sub,abs_neg] using
            abs_sub_le (smoothedRectLetterDensity W (c.code k) (r k).first (r k).second p q t z i)
              0 (infoDensity W p q z i)
        have h := htri.trans (add_le_add
          (hGlobal hn (rectInput₁_isPMF _ _ hA t) (rectInput₂_isPMF _ _ hB t) z i) (hg z))
        refine h.trans ?_
        dsimp [L]
        nlinarith only [mul_nonneg hG (sub_nonneg.2 hlog)]
      let C (l : (P k).parts × (S k).parts) := ∑ s, ∑ t,
        |adderCellRows₁ (c.code k) l.1.val s t*adderCellRows₂ (c.code k) l.2.val s t|
      let R (l : (P k).parts × (S k).parts) :=
        2*((4*η)^2*(((k+1:ℕ):ℝ)+C l)+(2*rectBeta (k+1))*(((Bad ρ k).card:ℝ)*(4*L)^2))
      have h := interaction_pooled_le (c.code k) hA hB (P k) (S k)
        (fun l z => (retainedCellInteractionRaw W p q (c.code k) l.1.val l.2.val z.1 i-
          fixedCellInteractionRaw W p q (c.code k) l.1.val l.2.val z.1 i)^2) R
        (fun l => retained_interaction_diff_sq_le (c.code k) hA hB (P k) (S k) l p q i
          (Bad ρ k) hη.le hLg hgood hbound (binaryCellMomentBounds_of_partition _ hk.2 l.2.property))
      have hR : expect (ν k) R/((k+1:ℕ):ℝ) = U k := by
        simp only [R,expect_const_mul,expect_add,expect_const (hν k),U,L,O]
        change 2*((4*η)^2*(((k+1:ℕ):ℝ)+O k)+
          (2*rectBeta (k+1))*(((Bad ρ k).card:ℝ)*(4*((D+G)*Real.log (k+1:ℕ)))^2))/((k+1:ℕ):ℝ) = _
        have hkne : ((k+1:ℕ):ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        field_simp <;> ring
      exact (div_le_div_of_nonneg_right h (by positivity)).trans_lt (hR ▸ hUk)
  have hBoth := (hCR.add hRF).const_mul 2
  simp only [add_zero,mul_zero] at hBoth
  have hFinal : Tendsto (fun k => expect (μ k) (fun z =>
      (sc k z-fx k z)^2)/((k+1:ℕ):ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBoth
      (.of_forall (hnonneg sc fx)) (.of_forall fun k => ?_)
    rw [← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (interaction_approximation_sq_bound (hμ k) (sc k) (rc k) (fx k))
      (by positivity)
  refine hFinal.congr (fun k => ?_)
  simp_rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg (k+1)),div_eq_mul_inv,
    mul_comm _ (((k+1:ℕ):ℝ)⁻¹),expect_const_mul]
  rfl

end
end DMMAC
