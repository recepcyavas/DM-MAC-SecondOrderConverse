import DMMACProof.OutputMessageMoments
import DMMACProof.OffBlockOperator

/-! The contribution of channel noise to (96). All expectations are at fixed messages. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section
variable {Y : Type*} [Fintype Y] {n : ℕ}

private def noise (R : Fin n → Y → ℝ) (i : Fin n × Y) (a : Y) : ℝ :=
  (if a = i.2 then 1 else 0) - R i.1 i.2

private theorem noise_mean {R : Fin n → Y → ℝ} (hR : ∀ t, IsPMF (R t)) (i : Fin n × Y) :
    (∑ a, R i.1 a * noise R i a) = 0 := by
  simp [noise,mul_sub,mul_ite,sum_sub_distrib,← sum_mul,(hR i.1).sum_eq_one]

/-- If one time occurs once in a product of centered factors, the expectation vanishes. -/
private theorem expect_noise_product_zero {R : Fin n → Y → ℝ} (hR : ∀ t, IsPMF (R t))
    {K : Type*} [Fintype K] (ix : K → Fin n × Y) (k : K)
    (hk : ∀ j, j ≠ k → (ix j).1 ≠ (ix k).1) :
    expect (prodPMF R) (fun y => ∏ j, noise R (ix j) (y (ix j).1)) = 0 := by
  let φ (t : Fin n) (a : Y) := ∏ j : K, if (ix j).1 = t then noise R (ix j) a else 1
  have hφ (y : Fin n → Y) : (∏ t, φ t (y t)) = ∏ j, noise R (ix j) (y (ix j).1) := by
    unfold φ
    rw [prod_comm]
    apply prod_congr rfl
    intro j _
    simp [prod_ite_eq]
  unfold expect
  simp_rw [← hφ]
  conv_lhs => arg 2; ext y; rw [mul_comm]
  change (∑ y : Fin n → Y, (∏ t, R t (y t)) * ∏ t, φ t (y t)) = 0
  rw [sum_prod_mul_prod]
  apply prod_eq_zero (mem_univ (ix k).1)
  have he (a : Y) : φ (ix k).1 a = noise R (ix k) a := by
    unfold φ
    rw [prod_eq_single k]
    · simp
    · intro j _ hj
      simp [hk j hj]
    · simp
  simpa only [he] using noise_mean hR (ix k)

private theorem noise_cross_zero {R : Fin n → Y → ℝ} (hR : ∀ t, IsPMF (R t))
    (i j k l : Fin n × Y) (h : i.1 ≠ j.1) (h' : k.1 ≠ l.1)
    (hne : ¬((i.1 = k.1 ∧ j.1 = l.1) ∨ (i.1 = l.1 ∧ j.1 = k.1))) :
    expect (prodPMF R) (fun y => (noise R i (y i.1) * noise R j (y j.1)) *
      (noise R k (y k.1) * noise R l (y l.1))) = 0 := by
  let u : Fin 4 → Fin n × Y := ![i,j,k,l]
  have p (v : Fin 4) (hv : ∀ w, w ≠ v → (u w).1 ≠ (u v).1) :
      expect (prodPMF R) (fun y => (noise R i (y i.1) * noise R j (y j.1)) *
        (noise R k (y k.1) * noise R l (y l.1))) = 0 := by
    have h₀ := expect_noise_product_zero hR u v hv
    simpa [u, Fin.prod_univ_four, mul_assoc] using h₀
  by_cases hik : i.1 = k.1
  · apply p 1
    have hjl : j.1 ≠ l.1 := fun e => hne (Or.inl ⟨hik,e⟩)
    intro w hw
    fin_cases w <;> simp_all [u]
    all_goals exact Ne.symm (by assumption)
  · by_cases hil : i.1 = l.1
    · apply p 1
      have hjk : j.1 ≠ k.1 := fun e => hne (Or.inr ⟨hil,e⟩)
      intro w hw
      fin_cases w <;> simp_all [u]
      all_goals exact Ne.symm (by assumption)
    · apply p 0
      intro w hw
      fin_cases w <;> simp_all [u]
      all_goals exact Ne.symm (by assumption)

private def noiseWord (R : Fin n → Y → ℝ) (y : Fin n → Y) :
    EuclideanSpace ℝ (Fin n × Y) :=
  centeredIndicatorStack id R y

private theorem expect_mul_sums {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J]
    (p : Ω → ℝ) (f : I → Ω → ℝ) (g : J → Ω → ℝ) :
    expect p (fun y => (∑ i, f i y) * (∑ j, g j y)) =
      ∑ i, ∑ j, expect p (fun y => f i y * g j y) := by
  simp_rw [sum_mul, mul_sum, expect_sum]

private theorem blockTerm_noise_cross {R : Fin n → Y → ℝ} (hR : ∀ t, IsPMF (R t))
    (Q : Matrix (Fin n × Y) (Fin n × Y) ℝ)
    (s t u v : Fin n) (hst : s ≠ t) (huv : u ≠ v)
    (h : ¬((s = u ∧ t = v) ∨ (s = v ∧ t = u))) :
    expect (prodPMF R) (fun y => blockTerm Q (noiseWord R y) s t * blockTerm Q (noiseWord R y) u v) = 0 := by
  unfold blockTerm
  rw [expect_mul_sums]
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro c _
  rw [expect_mul_sums]
  apply sum_eq_zero
  intro b _
  apply sum_eq_zero
  intro d _
  have h₀ := noise_cross_zero hR (s,a) (t,b) (u,c) (v,d) hst huv h
  rw [← mul_zero (Q (s,a) (t,b) * Q (u,c) (v,d)), ← h₀, ← expect_const_mul]
  congr 1
  funext y
  change Q (s,a) (t,b) * (noise R (s,a) (y s) * noise R (t,b) (y t)) *
    (Q (u,c) (v,d) * (noise R (u,c) (y u) * noise R (v,d) (y v))) = _
  ring

private theorem blockTerm_noise_sq_le {R : Fin n → Y → ℝ} (hR : ∀ t, IsPMF (R t))
    (Q : Matrix (Fin n × Y) (Fin n × Y) ℝ) (y : Fin n → Y) (s t : Fin n) :
    (blockTerm Q (noiseWord R y) s t)^2 ≤ 4 * quadFrobSq (timeBlock Q s t) := by
  let d (t : Fin n) (a : Y) := noise R (t,a) (y t)
  have hd (t : Fin n) : ∑ a, (d t a)^2 ≤ 2 := by
    have hp : IsPMF (fun a : Y => if y t = a then 1 else 0) :=
      ⟨fun _ => by split_ifs <;> norm_num, by simp⟩
    exact pmfShiftSq_le_two hp (hR t)
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Y × Y))
    (fun e => Q (s,e.1) (t,e.2)) (fun e => d s e.1 * d t e.2)
  have hprod : ∑ e : Y × Y, (d s e.1 * d t e.2)^2 ≤ 4 := by
    simp only [mul_pow, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
    nlinarith only [hd s,hd t,sum_nonneg (fun a (_ : a ∈ univ) => sq_nonneg (d s a)),
      mul_le_mul (hd s) (hd t) (sum_nonneg fun a _ => sq_nonneg (d t a)) (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ quadFrobSq (timeBlock Q s t) * ∑ e : Y × Y, (d s e.1 * d t e.2)^2 := by
      change (∑ a, ∑ b, Q (s,a) (t,b) * (d s a * d t b))^2 ≤ _
      simpa only [quadFrobSq,timeBlock,Matrix.of_apply,Fintype.sum_prod_type] using h
    _ ≤ _ := by
      rw [mul_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left hprod (quadFrobSq_nonneg _)

private theorem blockTerm_swap {Q : Matrix (Fin n × Y) (Fin n × Y) ℝ} (hQ : Q.IsSymm)
    (x : EuclideanSpace ℝ (Fin n × Y)) (s t : Fin n) :
    blockTerm Q x t s = blockTerm Q x s t := by
  unfold blockTerm
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [hQ.apply (t,b) (s,a),mul_comm (x (t,b))]

/-- The centered quadratic output noise has second moment at most eight times
the squared Frobenius norm. Only equal or reversed pairs of times contribute. -/
theorem quadratic_output_noise_secondMoment {R : Fin n → Y → ℝ} (hR : ∀ t, IsPMF (R t))
    (Q : Matrix (Fin n × Y) (Fin n × Y) ℝ) (hQ : Q.IsSymm)
    (hz : ∀ t a b, Q (t,a) (t,b) = 0) :
    expect (prodPMF R) (fun y => (quadEval Q (centeredIndicatorStack id R y))^2) ≤ 8 * quadFrobSq Q := by
  let f (i : Fin n × Fin n) (y : Fin n → Y) := blockTerm Q (noiseWord R y) i.1 i.2
  let μ := prodPMF R
  have hμ : IsPMF μ := prodPMF_isPMF hR
  have he (y : Fin n → Y) : quadEval Q (noiseWord R y) = ∑ i, f i y := by
    rw [quadEval_blocks, Fintype.sum_prod_type]
  simp_rw [show centeredIndicatorStack id R = noiseWord R from rfl, he, pow_two, expect_mul_sums]
  have hsum (i : Fin n × Fin n) :
      (∑ j, expect μ (fun y => f i y * f j y)) ≤ 8 * quadFrobSq (timeBlock Q i.1 i.2) := by
    by_cases hi : i.1 = i.2
    · simp [f,blockTerm,hi,hz,quadFrobSq,timeBlock,expect_const hμ]
    have hb : expect μ (fun y => f i y * f i y) ≤ 4 * quadFrobSq (timeBlock Q i.1 i.2) := by
      rw [← expect_const hμ (4 * quadFrobSq (timeBlock Q i.1 i.2))]
      exact expect_mono hμ.nonneg (fun y => by simpa only [pow_two] using blockTerm_noise_sq_le hR Q y i.1 i.2)
    have hmatch (j : Fin n × Fin n) :
        expect μ (fun y => f i y * f j y) =
          (if j = i then expect μ (fun y => f i y * f i y) else 0) +
          (if j = i.swap then expect μ (fun y => f i y * f i y) else 0) := by
      have hds : i ≠ i.swap := fun e => hi (congrArg Prod.fst e)
      by_cases hj : j = i
      · subst j; simp [hds]
      by_cases hs : j = i.swap
      · subst j
        simp only [Ne.symm hds, ↓reduceIte, zero_add]
        simp only [f, Prod.fst_swap, Prod.snd_swap, blockTerm_swap hQ _ i.1 i.2]
      simp only [hj,hs,↓reduceIte,add_zero]
      by_cases hj' : j.1 = j.2
      · simp [f, blockTerm, hj', hz,expect_const hμ]
      exact blockTerm_noise_cross hR Q _ _ _ _ hi hj' (by
        rintro (⟨a,b⟩ | ⟨a,b⟩)
        · exact hj (Prod.ext a.symm b.symm)
        · exact hs (Prod.ext b.symm a.symm))
    rw [sum_congr rfl (fun j _ => hmatch j)]
    rw [sum_add_distrib]
    simp only [sum_ite_eq',mem_univ,ite_true]
    linarith only [hb]
  have hblocks := (Fintype.sum_prod_type (f := fun p : Fin n × Fin n => quadFrobSq (timeBlock Q p.1 p.2))).symm
  rw [quadFrobSq_blocks,hblocks,mul_sum]
  exact sum_le_sum fun i _ => hsum i

private theorem noise_linear_second {R : Fin n → Y → ℝ} (hR : ∀ t, IsPMF (R t))
    (v : EuclideanSpace ℝ (Fin n × Y)) :
    expect (prodPMF R) (fun y => ⟪v,noiseWord R y⟫_ℝ^2) ≤ ‖v‖^2 := by
  let f (t : Fin n) (a : Y) := v (t,a)
  let u (t : Fin n) (a : Y) := f t a - expect (R t) (f t)
  have he (y : Fin n → Y) : ⟪v, noiseWord R y⟫_ℝ = ∑ t, u t (y t) := by
    simp [f,u,noiseWord,centeredIndicatorStack,PiLp.inner_apply,RCLike.inner_apply,
      Fintype.sum_prod_type, sub_mul, sum_sub_distrib, ite_mul, expect, mul_comm]
  have h0 (t : Fin n) : ∑ a, R t a * u t a = 0 := by
    calc
      _ = expect (R t) (u t) := sum_congr rfl (fun a _ => mul_comm _ _)
      _ = 0 := by simp [u,expect_sub,expect_const (hR t)]
  have hdiag (t : Fin n) : (∑ a, R t a * (u t a * u t a)) ≤ ∑ a, (v (t,a))^2 := by
    calc
      _ = variance (R t) (f t) := by
        unfold variance expect
        apply sum_congr rfl
        intro a _
        change R t a * (u t a * u t a) = (u t a)^2 * R t a
        ring
      _ ≤ expect (R t) (fun a => (f t a)^2) := by
        rw [variance_eq (hR t)]; exact sub_le_self _ (sq_nonneg _)
      _ ≤ _ := sum_le_sum fun a _ => mul_le_of_le_one_right (sq_nonneg _) ((hR t).le_one a)
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  simp_rw [he,pow_two,expect_mul_sums]
  apply sum_le_sum
  intro t _
  have hp (j : Fin n) : expect (prodPMF R) (fun y => u t (y t) * u j (y j)) =
      if t = j then ∑ a, R t a * (u t a * u t a) else 0 := by
    calc
      _ = ∑ y : Fin n → Y, (∏ k, R k (y k)) * (u t (y t) * u j (y j)) :=
        sum_congr rfl (fun y _ => mul_comm _ _)
      _ = _ := by
        rw [sum_prod_mul_apply_mul_apply hR]
        split_ifs with h
        · subst j; rfl
        · rw [h0,zero_mul]
  simp_rw [hp]
  simpa [pow_two] using hdiag t

theorem quadEval_add_of_symm {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsSymm) (a b : EuclideanSpace ℝ I) :
    quadEval Q (a+b) - quadEval Q a = 2*⟪Matrix.toEuclideanCLM (𝕜 := ℝ) Q a,b⟫_ℝ + quadEval Q b := by
  have hswap : (∑ i : I, ∑ j : I, Q i j * (a i * b j)) =
      ∑ i : I, ∑ j : I, Q i j * (b i * a j) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hQ.apply j i,mul_comm (a j)]
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  unfold quadEval quadPair quadOuter
  simp only [Matrix.of_apply,Fintype.sum_prod_type]
  change (∑ i, ∑ j, Q i j * ((a i + b i) * (a j + b j))) -
    (∑ i, ∑ j, Q i j * (a i * a j)) =
      2 * dotProduct (fun i => b i) (Q.mulVec (fun j => a j)) +
        ∑ i, ∑ j, Q i j * (b i * b j)
  simp_rw [add_mul,mul_add, sum_add_distrib]
  have hdot : (dotProduct (fun i => b i) (Q.mulVec (fun j => a j))) =
      ∑ i, ∑ j, Q i j * (b i * a j) := by
    simp only [dotProduct,Matrix.mulVec, mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [hdot,hswap]
  ring

/-- The conditional variance at fixed messages, with absolute constants sufficient
for (96). The bound allows arbitrary row probabilities, including zeros. -/
theorem product_output_quadratic_variance {R q : Fin n → Y → ℝ}
    (hR : ∀ t, IsPMF (R t)) (hq : ∀ t, IsPMF (q t))
    (Q : Matrix (Fin n × Y) (Fin n × Y) ℝ) (hQ : Q.IsSymm)
    (hz : ∀ t a b, Q (t,a) (t,b) = 0) :
    variance (prodPMF R) (fun y => quadEval Q (centeredIndicatorStack id q y)) ≤
      16 * (n:ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖^2 + 16 * quadFrobSq Q := by
  let a : EuclideanSpace ℝ (Fin n × Y) := WithLp.toLp 2 fun i => R i.1 i.2 - q i.1 i.2
  let v := Matrix.toEuclideanCLM (𝕜 := ℝ) Q a
  let μ := prodPMF R
  have hμ : IsPMF μ := prodPMF_isPMF hR
  have hm := product_mean_quad_offBlock hR q Q hz
  have he (y : Fin n → Y) : centeredIndicatorStack id q y = a + noiseWord R y := by
    ext i
    change (if y i.1 = i.2 then (1:ℝ) else 0) - q i.1 i.2 =
      (R i.1 i.2 - q i.1 i.2) + ((if y i.1 = i.2 then (1:ℝ) else 0) - R i.1 i.2)
    ring
  rw [variance,hm]
  change expect μ (fun y => (quadEval Q (centeredIndicatorStack id q y) - quadEval Q a)^2) ≤ _
  simp_rw [he,quadEval_add_of_symm Q hQ]
  have hnorm : ‖a‖^2 ≤ 2*(n:ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
    calc _ ≤ ∑ _t : Fin n, (2:ℝ) := sum_le_sum fun t _ => pmfShiftSq_le_two (hR t) (hq t)
         _ = _ := by simp [mul_comm]
  have hv : ‖v‖^2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Q‖^2 * (2*(n:ℝ)) := by
    have h := (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (norm_nonneg _) (norm_nonneg a))).2
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) Q).le_opNorm a)
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hnorm (sq_nonneg _))
  calc
    _ ≤ expect μ (fun y => 8 * ⟪v,noiseWord R y⟫_ℝ^2 + 2 * (quadEval Q (noiseWord R y))^2) := by
      apply expect_mono hμ.nonneg
      intro y
      change (2*⟪v,noiseWord R y⟫_ℝ + quadEval Q (noiseWord R y))^2 ≤ _
      nlinarith only [sq_nonneg (2*⟪v,noiseWord R y⟫_ℝ - quadEval Q (noiseWord R y))]
    _ ≤ _ := by
      rw [expect_add,expect_const_mul,expect_const_mul]
      have hl := (noise_linear_second hR v).trans hv
      have hq' := quadratic_output_noise_secondMoment hR Q hQ hz
      change expect μ (fun y => (quadEval Q (noiseWord R y))^2) ≤ _ at hq'
      linarith only [hl,hq']


theorem variance_joint_eq {M T : Type*} [Fintype M] [Fintype T]
    {p : M → ℝ} {K : M → T → ℝ} (hp : IsPMF p) (hK : IsChannel K) (g : T → ℝ) :
    variance (jointOf p K) (fun z => g z.2) =
      expect p (fun m => variance (K m) g) + variance p (fun m => expect (K m) g) := by
  rw [variance_eq (jointOf_isPMF hp hK), finite_joint_expect, finite_joint_expect, variance_eq hp]
  simp_rw [variance_eq (hK _), expect_sub]
  ring

end
end DMMAC
