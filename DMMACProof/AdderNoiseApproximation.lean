import DMMACProof.AdderFixedNoise
import DMMACProof.SmoothedRectangleDensity
import DMMACProof.CubicNoiseVariance

/-! Noise-only comparison for the smoothed cell Gaussian approximation. -/
namespace DMMAC
open InfoTheory Filter Topology Asymptotics
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y]
variable {W : Channel Bool Bool Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}
variable {n M₁ M₂ : ℕ} {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def smoothedCellNoiseRaw (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (z : RectangleObservation A B Y n) (i : Fin 2) : ℝ :=
  ∑ t, let a := (c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t)
    let f := fun y => smoothInfoDensity W n (cellInput₁ c J t) p (cellInput₂ c K t) q (a,y) i
    f (z.2 t)-expect (W.transition a) f

private theorem expect_word_eval {p : Fin n → Y → ℝ} (hp : ∀ t, IsPMF (p t))
    (t : Fin n) (g : Y → ℝ) :
    expect (prodPMF p) (fun ys => g (ys t)) = expect (p t) g := by
  simpa only [expect,mul_comm] using sum_prodPMF_mul_eval hp t g

private theorem pairCell_noise_diff_sq_le (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (i : Fin 2) (F G : Fin n → ℝ)
    (hF : ∀ t z,
        (smoothInfoDensity W n (cellInput₁ c l.1.val t) p (cellInput₂ c l.2.val t) q z i -
          smoothedRectLetterDensity W c A B p q t z i)^2 ≤ F t)
    (hG : ∀ t z,
        (smoothedRectLetterDensity W c A B p q t z i-infoDensity W p q z i)^2 ≤ G t) :
    expect (pairCellLaw W c A B P S l) (fun z =>
      (smoothedCellNoiseRaw W p q c l.1.val l.2.val z i-fixedRectNoiseRaw W p q c z i)^2) ≤
        2*(∑ t,F t)+2*(∑ t,G t) := by
  let μ := prodDist (cellUniform l.1.val) (cellUniform l.2.val)
  have hμ : IsPMF μ := (cellUniform_isPMF _ (P.nonempty_of_mem_parts l.1.property)).prodDist
    (cellUniform_isPMF _ (S.nonempty_of_mem_parts l.2.property))
  rw [pairCellLaw_eq_joint W c A B hA hB,finite_joint_expect]
  apply (expect_mono hμ.nonneg (g := fun _ => 2*(∑ t,F t)+2*(∑ t,G t)) ?_).trans_eq
    (expect_const hμ _)
  intro m
  let a (t : Fin n) := (c.enc₁ m.1.val t,c.enc₂ m.2.val t)
  let b (t : Fin n) := W.transition (a t)
  have hb (t : Fin n) : IsPMF (b t) := W.stochastic (a t)
  let fs (t : Fin n) (y : Y) := smoothInfoDensity W n (cellInput₁ c l.1.val t) p
    (cellInput₂ c l.2.val t) q (a t,y) i
  let fo (t : Fin n) (y : Y) := infoDensity W p q (a t,y) i
  let d (t : Fin n) (y : Y) := fs t y-fo t y
  let g (ys : Fin n → Y) := ∑ t, d t (ys t)
  have hword : W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val) = prodPMF b := by
    funext ys
    exact W.blockLaw_eq_prod _ _ ys
  have hmean (t : Fin n) : expect (prodPMF b) (fun ys => d t (ys t)) = expect (b t) (d t) :=
    expect_word_eval hb t _
  have hcenter (ys : Fin n → Y) :
      smoothedCellNoiseRaw W p q c l.1.val l.2.val (m,ys) i -
        fixedRectNoiseRaw W p q c (m,ys) i = g ys - expect (prodPMF b) g := by
    change (∑ t,(fs t (ys t)-expect (b t) (fs t))) -
      (∑ t,(fo t (ys t)-expect (b t) (fo t))) =
        (∑ t,d t (ys t))-expect (prodPMF b) (fun ys => ∑ t,d t (ys t))
    rw [expect_sum]
    simp_rw [hmean,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    unfold d
    rw [expect_sub]
    ring
  rw [hword]
  simp_rw [hcenter]
  change variance (prodPMF b) g ≤ _
  rw [product_linear_variance hb d]
  calc
    _ ≤ ∑ t, expect (b t) (fun y => (d t y)^2) := by
      apply sum_le_sum
      intro t _
      rw [variance_eq (hb t)]
      exact sub_le_self _ (sq_nonneg _)
    _ ≤ ∑ t, (2*F t+2*G t) := by
      apply sum_le_sum
      intro t _
      rw [← expect_const (hb t) (2*F t+2*G t)]
      apply expect_mono (hb t).nonneg
      intro y
      have hf := hF t (a t,y)
      have hg := hG t (a t,y)
      let R := smoothedRectLetterDensity W c A B p q t (a t,y) i
      change (fs t y-R)^2 ≤ F t at hf
      change (R-fo t y)^2 ≤ G t at hg
      change (fs t y-fo t y)^2 ≤ _
      nlinarith only [hf,hg,sq_nonneg ((fs t y-R)-(R-fo t y))]
    _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum]

theorem retained_cell_mean_energy_le (W : Channel Bool Bool Y) (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B))
    {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ : ℝ}
    (h₁ : CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P)
    (h₂ : CodebookPartitionBounds n (fun i : B => c.enc₂ i.val) (rectInput₂ c B) L₂ KH KΦ S) :
    let μ := retainedJoint W c A B
    let tags := retainedPairTags P S (Y := Y) (n := n)
    let E := fun l : P.parts × S.parts =>
      ‖cellMean l.1.val (centeredIndicatorStack (fun j : A => c.enc₁ j.val) (rectInput₁ c A))‖^2 +
        ‖cellMean l.2.val (centeredIndicatorStack (fun j : B => c.enc₂ j.val) (rectInput₂ c B))‖^2
    expect (InfoTheory.dist μ tags) E ≤ 2*KΦ*rectDelta n := by
  intro μ tags E
  let : Nonempty A := hA.coe_sort
  let : Nonempty B := hB.coe_sort
  let g₁ (i : A) := ‖cellMean (P.part i) (centeredIndicatorStack (fun j : A => c.enc₁ j.val)
    (rectInput₁ c A))‖^2
  let g₂ (i : B) := ‖cellMean (S.part i) (centeredIndicatorStack (fun j : B => c.enc₂ j.val)
    (rectInput₂ c B))‖^2
  have ha : expect μ (fun z => g₁ z.1.1) ≤ KΦ*rectDelta n := by
    have h : expect μ (fun z => g₁ z.1.1) = expect (InfoTheory.dist μ (fun z => z.1.1)) g₁ := by
      simpa only [expect,mul_comm] using (sum_dist_mul μ (fun z => z.1.1) g₁).symm
    rw [h,firstRetainedMessage_uniform W c A B hB]
    simpa only [g₁,uniform_cell_conditional_mean] using h₁.mean_le
  have hb : expect μ (fun z => g₂ z.1.2) ≤ KΦ*rectDelta n := by
    have h : expect μ (fun z => g₂ z.1.2) = expect (InfoTheory.dist μ (fun z => z.1.2)) g₂ := by
      simpa only [expect,mul_comm] using (sum_dist_mul μ (fun z => z.1.2) g₂).symm
    rw [h,secondRetainedMessage_uniform W c A B hA]
    simpa only [g₂,uniform_cell_conditional_mean] using h₂.mean_le
  have h : expect (InfoTheory.dist μ tags) E = expect μ (fun z => E (tags z)) := by
    simpa only [expect,mul_comm] using (sum_dist_mul μ tags E)
  rw [h]
  change expect μ (fun z => g₁ z.1.1+g₂ z.1.2) ≤ _
  rw [expect_add]
  linarith only [ha,hb]

/-- Choose the one-letter error bounds for the actual cells and average
their sums under the retained label law. -/
theorem averaged_smoothedCellRectDensity_envelope (W : Channel Bool Bool Y) {p q : Bool → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (hf₁ : ∀ x, 0 < p x) (hf₂ : ∀ x, 0 < q x) :
    ∃ ρ L D : ℝ, 0 < ρ ∧ 0 ≤ L ∧ 0 ≤ D ∧
      ∀ {n M₁ M₂ : ℕ} (c : Code Bool Bool Y n M₁ M₂) (hn : 3 ≤ n)
        {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}, A.Nonempty → B.Nonempty →
        ∀ (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
          {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ} {KH KΦ : ℝ},
          CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P →
          CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S →
          let μ := retainedJoint W c A B
          let tags := retainedPairTags P S (Y := Y) (n := n)
          let E := 2*KΦ*rectDelta n
          let Bad := badPositions p q (rectInput₁ c A) (rectInput₂ c B) (ρ/4)
          ∃ F : (P.parts × S.parts) → Fin n → ℝ, (∀ l t, 0 ≤ F l t) ∧
            (∀ l t z i,
              (smoothInfoDensity W n (cellInput₁ c l.1.val t) p (cellInput₂ c l.2.val t) q z i -
                smoothedRectLetterDensity W c A B p q t z i)^2 ≤ F l t) ∧
            expect (InfoTheory.dist μ tags) (fun l => ∑ t,F l t) ≤
              2*L^2*E + (2*D*Real.log n)^2*(2*(Bad.card:ℝ)+(16/ρ^2)*E) := by
  obtain ⟨ρ,L,D,hρ,hL,hD,hF⟩ := smoothedCellRectDensity_square_envelope W hp hq hf₁ hf₂
  refine ⟨ρ,L,D,hρ,hL,hD,?_⟩
  intro n M₁ M₂ c hn A B hA hB P S L₁ L₂ KH KΦ hb₁ hb₂ μ tags E Bad
  let H (l : P.parts × S.parts) :=
    ‖cellMean l.1.val (centeredIndicatorStack (fun j : A => c.enc₁ j.val) (rectInput₁ c A))‖^2 +
      ‖cellMean l.2.val (centeredIndicatorStack (fun j : B => c.enc₂ j.val) (rectInput₂ c B))‖^2
  let C := (2*D*Real.log n)^2
  let ν := InfoTheory.dist μ tags
  have hν : IsPMF ν := (retainedJoint_isPMF W c hA hB).dist tags
  have hE : expect ν H ≤ E := retained_cell_mean_energy_le W c hA hB P S hb₁ hb₂
  have h (l : P.parts × S.parts) := hF c hn hA hB l.1.val l.2.val
    (P.nonempty_of_mem_parts l.1.property) (S.nonempty_of_mem_parts l.2.property)
  choose F hnonneg hpt hsum using h
  refine ⟨F,hnonneg,hpt,?_⟩
  have hweigh : expect ν (fun l => ∑ t,F l t) ≤
      expect ν (fun l => 2*L^2*H l+C*(2*(Bad.card:ℝ)+(16/ρ^2)*H l)) :=
    expect_mono hν.nonneg hsum
  have hsv : expect ν (fun l => 2*(Bad.card:ℝ)+(16/ρ^2)*H l) =
      2*(Bad.card:ℝ)+(16/ρ^2)*expect ν H := by
    rw [expect_add,expect_const hν,expect_const_mul]
  rw [expect_add,expect_const_mul,expect_const_mul,hsv] at hweigh
  exact hweigh.trans (add_le_add (mul_le_mul_of_nonneg_left hE (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by positivity))) (sq_nonneg _)))

private theorem retained_noise_sq_of_cell_bounds (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (i : Fin 2) (R : P.parts × S.parts → ℝ)
    (h : ∀ l, expect (pairCellLaw W c A B P S l) (fun z =>
      (smoothedCellNoiseRaw W p q c l.1.val l.2.val z i - fixedRectNoiseRaw W p q c z i)^2) ≤ R l) :
    let μ := retainedJoint W c A B
    let tags := retainedPairTags P S (Y := Y) (n := n)
    expect μ (fun z => (smoothedCellNoiseRaw W p q c (tags z).1.val (tags z).2.val z i -
      fixedRectNoiseRaw W p q c z i)^2) ≤ expect (InfoTheory.dist μ tags) R := by
  intro μ tags
  have hμ := retainedJoint_isPMF W c hA hB
  change expect μ (fun z => (smoothedCellNoiseRaw W p q c (tags z).1.val (tags z).2.val (id z) i -
    fixedRectNoiseRaw W p q c (id z) i)^2) ≤ _
  rw [expect_label_rows hμ tags id (fun l z =>
    (smoothedCellNoiseRaw W p q c l.1.val l.2.val z i-fixedRectNoiseRaw W p q c z i)^2)]
  unfold expect
  apply sum_le_sum
  intro l _
  rw [mul_comm (R l)]
  exact mul_le_mul_of_nonneg_left (h l) ((hμ.dist tags).nonneg l)

private theorem retained_fixed_density_sq_envelope (W : Channel Bool Bool Y) {p q : Bool → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (hf₁ : ∀ x, 0 < p x) (hf₂ : ∀ x, 0 < q x)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ D : ℝ, 0 < ρ ∧ 0 ≤ D ∧
      ∀ {n M₁ M₂ : ℕ} (c : Code Bool Bool Y n M₁ M₂) (hn : 3 ≤ n)
        {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}, A.Nonempty → B.Nonempty →
        let Bad := badPositions p q (rectInput₁ c A) (rectInput₂ c B) ρ
        ∃ G : Fin n → ℝ,
          (∀ t z i,
            (smoothedRectLetterDensity W c A B p q t z i-infoDensity W p q z i)^2 ≤ G t) ∧
          (∑ t,G t) ≤ (n:ℝ)*η^2+(2*D*Real.log n)^2*(Bad.card:ℝ) := by
  obtain ⟨ρ,hρ,hnear⟩ := smoothInfoDensity_approx_optimizer W hp hq hf₁ hf₂ hη
  obtain ⟨D,hD,hbound⟩ := uniform_smoothInfoDensity_log_bound W hp hq hf₁ hf₂
  refine ⟨ρ,D,hρ,hD,?_⟩
  intro n M₁ M₂ c hn A B hA hB Bad
  let L := (2*D*Real.log n)^2
  let G (t : Fin n) := η^2 + if t ∈ Bad then L else 0
  refine ⟨G,?_,?_⟩
  · intro t z i
    have hp' := rectInput₁_isPMF c A hA t
    have hq' := rectInput₂_isPMF c B hB t
    let U := smoothedRectLetterDensity W c A B p q t z i
    let V := infoDensity W p q z i
    change (U-V)^2 ≤ G t
    by_cases ht : t ∈ Bad
    · have hU : |U| ≤ D*Real.log n := hbound hn hp' hq' z i
      have hV : |V| ≤ D*Real.log n := by
        rw [show V = smoothInfoDensity W n p p q q z i from (smoothInfoDensity_at_optimizer W n p q z i).symm]
        exact hbound hn hp hq z i
      have h := (abs_sub U V).trans (add_le_add hU hV)
      have hs := pow_le_pow_left₀ (abs_nonneg _) (h.trans_eq (by ring : _ = 2*D*Real.log n)) 2
      rw [sq_abs] at hs
      dsimp [G]
      rw [if_pos ht]
      exact hs.trans (le_add_of_nonneg_left (sq_nonneg η))
    · have hpos : pmfL2Distance (rectInput₁ c A t) p+pmfL2Distance (rectInput₂ c B t) q ≤ ρ := by
        simpa only [Bad,badPositions,mem_filter,mem_univ,true_and,not_lt] using ht
      have h : |U-V| ≤ η := hnear (by omega : 0 < n) hp' hq' hpos z i
      dsimp [G]
      rw [if_neg ht,add_zero]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  · unfold G
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
    dsimp [L]
    rw [mul_comm (Bad.card:ℝ)]

private theorem log_sq_smoothedRectScale_ratio_tendsto :
    Tendsto (fun k : ℕ => (Real.log (k+1:ℕ))^2*smoothedRectScale (k+1)/(k+1:ℝ)) atTop (𝓝 0) := by
  have h := (log_pow_over_rpow_tendsto 5 (r := 1/2) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun k : ℕ => (Real.log ((k+1:ℕ):ℝ))^5/(((k+1:ℕ):ℝ)^(1/2:ℝ))) atTop (𝓝 0) at h
  simp only [← Real.sqrt_eq_rpow] at h
  refine h.congr (fun k => ?_)
  let N : ℝ := (k+1:ℕ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hcast : (k+1:ℝ) = N := by simp [N]
  rw [hcast]
  change (Real.log N)^5/Real.sqrt N = ((Real.log N)^2*(Real.sqrt N*(Real.log N)^2*Real.log N))/N
  apply (div_eq_div_iff hs.ne' hN.ne').2
  calc
    _ = (Real.log N)^5*(Real.sqrt N)^2 := by rw [Real.sq_sqrt hN.le]
    _ = _ := by ring

private theorem log_sq_retained_bad_ratio
    (p q : Bool → ℝ) (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (ρ : ℝ)
    (h : (fun k => ((badPositions p q (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)) =O[atTop]
          (fun k => smoothedRectScale (k+1))) :
    Tendsto (fun k => (Real.log (k+1:ℕ))^2*((badPositions p q (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)/(k+1:ℝ)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := isBigO_iff.1 h
  let b (k : ℕ) := ((badPositions p q (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)
  have ht : Tendsto (fun k : ℕ => C*((Real.log (k+1:ℕ))^2*smoothedRectScale (k+1)/(k+1:ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using log_sq_smoothedRectScale_ratio_tendsto.const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun k => by positivity
  · filter_upwards [hC] with k hk
    change ‖b k‖ ≤ C*‖smoothedRectScale (k+1)‖ at hk
    have hb : 0 ≤ b k := Nat.cast_nonneg _
    simp only [Real.norm_eq_abs,abs_of_nonneg (smoothedRectScale_nonneg _),abs_of_nonneg hb] at hk
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk (sq_nonneg _))
      (by positivity : (0:ℝ) ≤ k+1)).trans_eq (by ring)

set_option maxHeartbeats 1500000 in
private theorem adder_noise_approximation_coordinate
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hf₁ : ∀ x, 0 < p x) (hf₂ : ∀ x, 0 < q x)
    {KH KΦ : ℝ} (hKΦ : 0 ≤ KΦ) (hb : AdderPartitionsGood p q c r P S KH KΦ)
    (hbad : ∀ ρ > 0, (fun k => ((badPositions p q (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)) =O[atTop]
          (fun k => smoothedRectScale (k+1))) (i : Fin 2) :
    Tendsto (fun k => expect (retainedJoint W (c.code k) (r k).first (r k).second) (fun z =>
      let l := retainedPairTags (P k) (S k) z
      ((smoothedCellNoiseRaw W p q (c.code k) l.1.val l.2.val z i -
        fixedRectNoiseRaw W p q (c.code k) z i)/sqrtBlock k)^2)) atTop (𝓝 0) := by
  obtain ⟨ρ,L,D,hρ,hL,hD,hF⟩ := averaged_smoothedCellRectDensity_envelope W hp hq hf₁ hf₂
  rw [Metric.tendsto_nhds]
  intro e he
  let η := Real.sqrt (e/8)
  have hη : 0 < η := Real.sqrt_pos.2 (by positivity)
  have hηsq : η^2 = e/8 := Real.sq_sqrt (by positivity)
  obtain ⟨s,C,hs,hC,hG⟩ := retained_fixed_density_sq_envelope W hp hq hf₁ hf₂ hη
  let fBad (k : ℕ) := (badPositions p q (rectInput₁ (c.code k) (r k).first)
    (rectInput₂ (c.code k) (r k).second) (ρ/4)).card
  let gBad (k : ℕ) := (badPositions p q (rectInput₁ (c.code k) (r k).first)
    (rectInput₂ (c.code k) (r k).second) s).card
  let U (k : ℕ) :=
    (4*L^2*(2*KΦ))*(smoothedRectScale (k+1)/(k+1:ℝ)) +
    (4*(2*D)^2)*((Real.log (k+1:ℕ))^2*(fBad k:ℝ)/(k+1:ℝ)) +
    (2*(2*D)^2*(16/ρ^2)*(2*KΦ))*((Real.log (k+1:ℕ))^2*smoothedRectScale (k+1)/(k+1:ℝ)) +
    (2*(2*C)^2)*((Real.log (k+1:ℕ))^2*(gBad k:ℝ)/(k+1:ℝ))
  have hu : Tendsto U atTop (𝓝 0) := by
    have h₁ := log_sq_retained_bad_ratio p q c r (ρ/4) (hbad _ (by positivity))
    have h₂ := log_sq_retained_bad_ratio p q c r s (hbad _ hs)
    simpa only [U,fBad,gBad,mul_zero,add_zero] using
      (((smoothedRectScale_ratio_tendsto.const_mul (4*L^2*(2*KΦ))).add
        (h₁.const_mul (4*(2*D)^2))).add
        (log_sq_smoothedRectScale_ratio_tendsto.const_mul (2*(2*D)^2*(16/ρ^2)*(2*KΦ)))).add
        (h₂.const_mul (2*(2*C)^2))
  filter_upwards [hb,eventually_ge_atTop 2,hu.eventually (gt_mem_nhds (half_pos he))] with k hk hlen hu'
  let c₀ := c.code k
  let A := (r k).first
  let B := (r k).second
  let μ := retainedJoint W c₀ A B
  let tags := retainedPairTags (P k) (S k) (Y := Y) (n := k+1)
  let N : ℝ := (k+1:ℕ)
  let g (z : RectangleObservation A B Y (k+1)) :=
    smoothedCellNoiseRaw W p q c₀ (tags z).1.val (tags z).2.val z i -
      fixedRectNoiseRaw W p q c₀ z i
  have hn : 3 ≤ k+1 := by omega
  have hA : A.Nonempty := (r k).first_nonempty
  have hB : B.Nonempty := (r k).second_nonempty
  have hμ := retainedJoint_isPMF W c₀ hA hB
  obtain ⟨F,_,hFpt,hFavg⟩ := hF c₀ hn hA hB (P k) (S k) hk.1 hk.2
  obtain ⟨G,hGpt,hGsum⟩ := hG c₀ hn hA hB
  let R (l : (P k).parts × (S k).parts) := 2*(∑ t,F l t)+2*(∑ t,G t)
  have hc (l : (P k).parts × (S k).parts) :=
    pairCell_noise_diff_sq_le W p q c₀ hA hB (P k) (S k) l i (F l) G
      (fun t z => hFpt l t z i) (fun t z => hGpt t z i)
  have h := retained_noise_sq_of_cell_bounds W p q c₀ hA hB (P k) (S k) i R hc
  change expect μ (fun z => (g z)^2) ≤ expect (InfoTheory.dist μ tags) R at h
  unfold R at h
  rw [expect_add,expect_const_mul,expect_const (hμ.dist tags)] at h
  have hscale : 2*(KΦ*Real.log (k+1:ℕ))*rectDelta (k+1) = 2*KΦ*smoothedRectScale (k+1) := by
    unfold smoothedRectScale
    ring
  rw [hscale] at hFavg
  have hraw := h.trans
    (add_le_add (mul_le_mul_of_nonneg_left hFavg (by norm_num)) (mul_le_mul_of_nonneg_left hGsum (by norm_num)))
  have hnorm : expect μ (fun z => (g z/sqrtBlock k)^2) = expect μ (fun z => (g z)^2)/N := by
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have hs : (sqrtBlock k)^2 = N := Real.sq_sqrt hN
    simp_rw [div_pow,hs,div_eq_inv_mul,expect_const_mul]
  have hnormalized : expect μ (fun z => (g z/sqrtBlock k)^2) ≤ 2*η^2+U k := by
    rw [hnorm]
    refine (div_le_div_of_nonneg_right hraw (Nat.cast_nonneg _)).trans_eq ?_
    have hN : (0:ℝ) < N := by dsimp [N]; positivity
    have hcast : (k+1:ℝ) = N := by simp [N]
    dsimp only [U,fBad,gBad,c₀,A,B]
    rw [hcast]
    field_simp [hN.ne',hρ.ne'] <;> ring
  change Dist.dist (expect μ (fun z => (g z/sqrtBlock k)^2)) 0 < e
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (expect_nonneg hμ.nonneg (fun _ => sq_nonneg _))]
  linarith only [hnormalized,hu',hηsq,he]

/-- Under the retained law, the normalized smoothed cell noise approaches
the normalized fixed optimizer noise in mean square. -/
theorem adder_noise_approximation
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    {p q : Bool → ℝ} (hp : IsPMF p) (hq : IsPMF q) (hf₁ : ∀ x, 0 < p x) (hf₂ : ∀ x, 0 < q x)
    {KH KΦ : ℝ} (hKΦ : 0 ≤ KΦ) (hb : AdderPartitionsGood p q c r P S KH KΦ)
    (hbad : ∀ ρ > 0, (fun k => ((badPositions p q (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)) =O[atTop]
          (fun k => smoothedRectScale (k+1))) :
    Tendsto (fun k => expect (retainedJoint W (c.code k) (r k).first (r k).second) (fun z =>
      let l := retainedPairTags (P k) (S k) z
      ∑ i : Fin 2, ((smoothedCellNoiseRaw W p q (c.code k) l.1.val l.2.val z i -
        fixedRectNoiseRaw W p q (c.code k) z i)/sqrtBlock k)^2)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (s := (univ : Finset (Fin 2))) (fun i _ =>
    adder_noise_approximation_coordinate c r P S hp hq hf₁ hf₂ hKΦ hb hbad i)
  simp only [sum_const_zero] at h
  have he (k : ℕ) :
      expect (retainedJoint W (c.code k) (r k).first (r k).second) (fun z =>
        let l := retainedPairTags (P k) (S k) z
        ∑ i : Fin 2, ((smoothedCellNoiseRaw W p q (c.code k) l.1.val l.2.val z i -
          fixedRectNoiseRaw W p q (c.code k) z i)/sqrtBlock k)^2) =
      ∑ i : Fin 2, expect (retainedJoint W (c.code k) (r k).first (r k).second) (fun z =>
        let l := retainedPairTags (P k) (S k) z
        ((smoothedCellNoiseRaw W p q (c.code k) l.1.val l.2.val z i -
          fixedRectNoiseRaw W p q (c.code k) z i)/sqrtBlock k)^2) := by
    dsimp only
    rw [expect_sum]
  simpa only [he] using h

end
end DMMAC

