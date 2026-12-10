import DMMACProof.CovarianceColumnEnergy

/-! Finite-moment bounds preserved by the compensated exponential recurrence. -/
namespace DMMAC
open InfoTheory Filter Topology
open Finset hiding expect
noncomputable section

variable {M : ℕ → Type*} [∀ n, Fintype (M n)]

/-- Every fixed absolute moment is bounded by a power of the scale. -/
def MomentGrowth (p : ∀ n, M n → ℝ) (s : ℕ → ℝ) (X : ∀ n, M n → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ j : ℕ, ∀ᶠ n : ℕ in atTop,
    expect (p n) (fun m => |X n m|^k) ≤ C*(s n)^j

/-- Every positive absolute moment vanishes even after a fixed power of the scale. -/
def VanishingWeightedMoments (p : ∀ n, M n → ℝ) (s : ℕ → ℝ) (X : ∀ n, M n → ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ j : ℕ,
    Tendsto (fun n => (s n)^j*expect (p n) (fun m => |X n m|^k)) atTop (𝓝 0)

variable {p : ∀ n, M n → ℝ} {s : ℕ → ℝ} {X Y : ∀ n, M n → ℝ}

private theorem abs_add_pow_le (x y : ℝ) (k : ℕ) :
    |x+y|^k ≤ (2:ℝ)^k*(|x|^k+|y|^k) := by
  have hn : 0 ≤ max |x| |y| := (abs_nonneg _).trans (le_max_left _ _)
  have h : |x+y| ≤ 2*max |x| |y| :=
    (abs_add_le _ _).trans (by linarith only [le_max_left |x| |y|,le_max_right |x| |y|])
  have hs : (max |x| |y|)^k ≤ |x|^k+|y|^k := by
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h]
      linarith only [pow_nonneg (abs_nonneg x) k]
    · rw [max_eq_left h]
      linarith only [pow_nonneg (abs_nonneg y) k]
  exact (pow_le_pow_left₀ (abs_nonneg _) h _).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs (by positivity))

private theorem moment_sum_bound (hp : ∀ n, IsPMF (p n))
    (X Y : ∀ n, M n → ℝ) (n k : ℕ) :
    expect (p n) (fun m => |X n m+Y n m|^k) ≤
      (2:ℝ)^k*(expect (p n) (fun m => |X n m|^k)+expect (p n) (fun m => |Y n m|^k)) := by
  refine (expect_mono (hp n).nonneg (fun m => abs_add_pow_le (X n m) (Y n m) k)).trans_eq ?_
  rw [expect_const_mul,expect_add]

private theorem moment_mul_bound (hp : ∀ n, IsPMF (p n))
    (X Y : ∀ n, M n → ℝ) (n k : ℕ) :
    expect (p n) (fun m => |X n m*Y n m|^k) ≤
      (expect (p n) (fun m => |X n m|^(2*k))+
       expect (p n) (fun m => |Y n m|^(2*k)))/2 := by
  have he (m : M n) : |X n m*Y n m|^k ≤ (|X n m|^(2*k)+|Y n m|^(2*k))/2 := by
    rw [abs_mul,mul_pow,show 2*k=k*2 by omega,pow_mul |X n m| k 2,pow_mul |Y n m| k 2]
    nlinarith only [sq_nonneg (|X n m|^k-|Y n m|^k)]
  refine (expect_mono (hp n).nonneg he).trans_eq ?_
  simp_rw [div_eq_inv_mul,expect_const_mul,expect_add]

theorem momentGrowth_const (hp : ∀ n, IsPMF (p n)) (c : ℝ) :
    MomentGrowth p s (fun _ _ => c) := by
  intro k
  exact ⟨|c|^k,pow_nonneg (abs_nonneg _) _,0,Eventually.of_forall (fun n => by
    rw [expect_const (hp n),pow_zero,mul_one])⟩

theorem momentGrowth_add (hp : ∀ n, IsPMF (p n)) (hs : ∀ n, 1 ≤ s n)
    (hx : MomentGrowth p s X) (hy : MomentGrowth p s Y) :
    MomentGrowth p s (fun n m => X n m+Y n m) := by
  intro k
  obtain ⟨C,hC,i,hxi⟩ := hx k
  obtain ⟨D,hD,j,hyj⟩ := hy k
  refine ⟨(2:ℝ)^k*(C+D),by positivity,max i j,?_⟩
  filter_upwards [hxi,hyj] with n h₁ h₂
  have ha := pow_le_pow_right₀ (hs n) (le_max_left i j)
  have hb := pow_le_pow_right₀ (hs n) (le_max_right i j)
  calc
    _ ≤ (2:ℝ)^k*((C+D)*(s n)^(max i j)) :=
      (moment_sum_bound hp X Y n k).trans (mul_le_mul_of_nonneg_left
        ((add_le_add h₁ h₂).trans (by rw [add_mul]; gcongr))
        (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k))
    _ = _ := by ring

theorem momentGrowth_mul (hp : ∀ n, IsPMF (p n)) (hs : ∀ n, 1 ≤ s n)
    (hx : MomentGrowth p s X) (hy : MomentGrowth p s Y) :
    MomentGrowth p s (fun n m => X n m*Y n m) := by
  intro k
  obtain ⟨C,hC,i,hxi⟩ := hx (2*k)
  obtain ⟨D,hD,j,hyj⟩ := hy (2*k)
  refine ⟨(C+D)/2,by positivity,max i j,?_⟩
  filter_upwards [hxi,hyj] with n h₁ h₂
  have ha := pow_le_pow_right₀ (hs n) (le_max_left i j)
  have hb := pow_le_pow_right₀ (hs n) (le_max_right i j)
  refine (moment_mul_bound hp X Y n k).trans ?_
  calc
    _ ≤ (C*(s n)^i+D*(s n)^j)/2 := div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,add_mul]
      gcongr

theorem vanishingWeightedMoments_add (hp : ∀ n, IsPMF (p n)) (hs : ∀ n, 1 ≤ s n)
    (hx : VanishingWeightedMoments p s X) (hy : VanishingWeightedMoments p s Y) :
    VanishingWeightedMoments p s (fun n m => X n m+Y n m) := by
  intro k hk j
  have ht := ((hx k hk j).add (hy k hk j)).const_mul ((2:ℝ)^k)
  have hz : Tendsto (fun n => (2:ℝ)^k*((s n)^j*expect (p n) (fun m => |X n m|^k)+
      (s n)^j*expect (p n) (fun m => |Y n m|^k))) atTop (𝓝 0) := by simpa using ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun n => mul_nonneg (pow_nonneg (zero_le_one.trans (hs n)) _) (expect_nonneg (hp n).nonneg
      (fun _ => pow_nonneg (abs_nonneg _) _))) (fun n => ?_)
  have he := mul_le_mul_of_nonneg_left (moment_sum_bound hp X Y n k)
    (pow_nonneg (zero_le_one.trans (hs n)) j)
  exact he.trans_eq (by ring)

theorem vanishingWeightedMoments_mul (hp : ∀ n, IsPMF (p n)) (hs : ∀ n, 1 ≤ s n)
    (hx : VanishingWeightedMoments p s X) (hy : MomentGrowth p s Y) :
    VanishingWeightedMoments p s (fun n m => X n m*Y n m) := by
  intro k hk j
  obtain ⟨C,hC,i,hY⟩ := hy (2*k)
  have h0 := (hx (2*k) (by omega) (2*j+i)).const_mul C
  have hlim : Tendsto (fun n => Real.sqrt (C*((s n)^(2*j+i)*
      expect (p n) (fun m => |X n m|^(2*k))))) atTop (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero,Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun n => mul_nonneg (pow_nonneg (zero_le_one.trans (hs n)) _)
      (expect_nonneg (hp n).nonneg (fun _ => pow_nonneg (abs_nonneg _) _))
  · filter_upwards [hY] with n h
    let U := expect (p n) (fun m => |X n m|^(2*k))
    let V := expect (p n) (fun m => |Y n m|^(2*k))
    have hU : 0 ≤ U := expect_nonneg (hp n).nonneg (fun _ => pow_nonneg (abs_nonneg _) _)
    have hV : 0 ≤ V := expect_nonneg (hp n).nonneg (fun _ => pow_nonneg (abs_nonneg _) _)
    have hs' := zero_le_one.trans (hs n)
    have he := expect_cauchy_sq (p n) (hp n).nonneg
      (fun m => |X n m|^k) (fun m => |Y n m|^k)
    simp only [← mul_pow,← abs_mul,← pow_mul,Nat.mul_comm k 2] at he
    change (expect (p n) (fun m => |X n m*Y n m|^k))^2 ≤ U*V at he
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,← pow_mul, Nat.mul_comm j 2,pow_add]
    calc
      _ ≤ (s n)^(2*j)*(U*V) := mul_le_mul_of_nonneg_left he (pow_nonneg hs' _)
      _ ≤ (s n)^(2*j)*(U*(C*(s n)^i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hU) (pow_nonneg hs' _)
      _ = _ := by ring

end
end DMMAC
