import DMMACProof.CompensatedMomentGrowth
import DMMACProof.CompensatedDerivativeRecurrence

/-! Stability of compensated exponential derivatives under small moment errors. -/
namespace DMMAC
open InfoTheory Filter Topology
open Finset hiding expect
open Classical
noncomputable section
variable {M : ℕ → Type*} [∀ n, Fintype (M n)]
variable {p : ∀ n, M n → ℝ} {s : ℕ → ℝ}

theorem vanishing_zero :
    VanishingWeightedMoments p s (fun _ _ => 0) := by
  intro k hk j
  simpa [InfoTheory.expect,zero_pow hk.ne'] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

private theorem growth_finset_sum {ι : Type*} (hp : ∀ n, IsPMF (p n)) (hs : ∀ n, 1 ≤ s n)
    (B : Finset ι) (F : ι → ∀ n, M n → ℝ) (hF : ∀ i ∈ B, MomentGrowth p s (F i)) :
    MomentGrowth p s (fun n m => ∑ i ∈ B, F i n m) := by
  classical
  induction B using Finset.induction_on with
  | empty => simpa using momentGrowth_const (s := s) hp 0
  | insert i B hi ih =>
      have h₁ := hF i (mem_insert_self i B)
      have hB := ih (fun j hj => hF j (mem_insert_of_mem hj))
      simpa only [sum_insert hi] using momentGrowth_add hp hs h₁ hB

private theorem vanishing_finset_sum {ι : Type*} (hp : ∀ n, IsPMF (p n)) (hs : ∀ n, 1 ≤ s n)
    (B : Finset ι) (F : ι → ∀ n, M n → ℝ) (hF : ∀ i ∈ B, VanishingWeightedMoments p s (F i)) :
    VanishingWeightedMoments p s (fun n m => ∑ i ∈ B, F i n m) := by
  classical
  induction B using Finset.induction_on with
  | empty => simpa using (vanishing_zero (p := p) (s := s))
  | insert i B hi ih =>
      have h₁ := hF i (mem_insert_self i B)
      have hB := ih (fun j hj => hF j (mem_insert_of_mem hj))
      simpa only [sum_insert hi] using vanishingWeightedMoments_add hp hs h₁ hB

private theorem vanishing_product_difference (hp : ∀ n, IsPMF (p n)) (hs : ∀ n, 1 ≤ s n)
    {X Y U V : ∀ n, M n → ℝ}
    (hx : MomentGrowth p s X) (hv : MomentGrowth p s V)
    (hxy : VanishingWeightedMoments p s (fun n m => X n m-Y n m))
    (huv : VanishingWeightedMoments p s (fun n m => U n m-V n m)) :
    VanishingWeightedMoments p s (fun n m => X n m*U n m-Y n m*V n m) := by
  have h₁ := vanishingWeightedMoments_mul hp hs huv hx
  have h₂ := vanishingWeightedMoments_mul hp hs hxy hv
  have ht := vanishingWeightedMoments_add hp hs h₁ h₂
  have he : (fun n m => (U n m-V n m)*X n m+(X n m-Y n m)*V n m) =
      (fun n m => X n m*U n m-Y n m*V n m) := by funext n m; ring
  rwa [he] at ht

/-- If the derivatives of two compensated exponents differ by terms small in
weighted moments, the derivatives of their exponentials have the same property. -/
theorem compensated_exponential_moment_stability
    (hp : ∀ n, IsPMF (p n)) (hs : ∀ n, 1 ≤ s n)
    (F G : ∀ n, M n → ℝ → ℝ)
    (hF : ∀ n m, AnalyticAt ℝ (F n m) 0) (hG : ∀ n m, AnalyticAt ℝ (G n m) 0)
    (hF0 : ∀ n m, F n m 0 = 0) (hG0 : ∀ n m, G n m 0 = 0)
    (hFM : ∀ k, MomentGrowth p s (fun n m => iteratedDeriv k (F n m) 0))
    (hGM : ∀ k, MomentGrowth p s (fun n m => iteratedDeriv k (G n m) 0))
    (hFG : ∀ k, VanishingWeightedMoments p s
      (fun n m => iteratedDeriv k (F n m) 0-iteratedDeriv k (G n m) 0)) :
    ∀ k, let f := fun n m => iteratedDeriv k (fun t => Real.exp (F n m t)) 0
          let g := fun n m => iteratedDeriv k (fun t => Real.exp (G n m t)) 0
          MomentGrowth p s f ∧ MomentGrowth p s g ∧
            VanishingWeightedMoments p s (fun n m => f n m-g n m) := by
  let U (k : ℕ) (n : ℕ) (m : M n) := iteratedDeriv k (fun t => Real.exp (F n m t)) 0
  let V (k : ℕ) (n : ℕ) (m : M n) := iteratedDeriv k (fun t => Real.exp (G n m t)) 0
  change ∀ k, MomentGrowth p s (U k) ∧ MomentGrowth p s (V k) ∧
    VanishingWeightedMoments p s (fun n m => U k n m-V k n m)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [U,V,iteratedDeriv_zero,hF0,hG0,Real.exp_zero,sub_self]
      exact ⟨momentGrowth_const hp 1,momentGrowth_const hp 1,vanishing_zero⟩
    | succ k =>
      let f (i n : ℕ) (m : M n) :=
        (k.choose i:ℝ)*U i n m*iteratedDeriv (k+1-i) (F n m) 0
      let g (i n : ℕ) (m : M n) :=
        (k.choose i:ℝ)*V i n m*iteratedDeriv (k+1-i) (G n m) 0
      have hU : U (k+1) = fun n m => ∑ i ∈ range (k+1), f i n m := by
        funext n m
        exact iteratedDeriv_exp_recurrence (hF n m) k
      have hV : V (k+1) = fun n m => ∑ i ∈ range (k+1), g i n m := by
        funext n m
        exact iteratedDeriv_exp_recurrence (hG n m) k
      have hFM' (i : ℕ) (hi : i ∈ range (k+1)) : MomentGrowth p s (f i) :=
        momentGrowth_mul hp hs (momentGrowth_mul hp hs (momentGrowth_const hp (k.choose i))
          (ih i (mem_range.mp hi)).1) (hFM _)
      have hGM' (i : ℕ) (hi : i ∈ range (k+1)) : MomentGrowth p s (g i) :=
        momentGrowth_mul hp hs (momentGrowth_mul hp hs (momentGrowth_const hp (k.choose i))
          (ih i (mem_range.mp hi)).2.1) (hGM _)
      have he (i : ℕ) (hi : i ∈ range (k+1)) :
          VanishingWeightedMoments p s (fun n m => f i n m-g i n m) := by
        have ht := vanishing_product_difference hp hs (ih i (mem_range.mp hi)).1 (hGM (k+1-i))
          (ih i (mem_range.mp hi)).2.2 (hFG (k+1-i))
        have h := vanishingWeightedMoments_mul hp hs ht (momentGrowth_const hp (k.choose i))
        have heq : (fun n m =>
            (U i n m*iteratedDeriv (k+1-i) (F n m) 0 -
              V i n m*iteratedDeriv (k+1-i) (G n m) 0)*(k.choose i:ℝ)) =
            (fun n m => f i n m-g i n m) := by
          funext n m
          dsimp [f,g]
          ring
        rwa [heq] at h
      rw [hU,hV]
      exact ⟨growth_finset_sum hp hs _ f hFM',growth_finset_sum hp hs _ g hGM',by
        simp_rw [← sum_sub_distrib]
        exact vanishing_finset_sum hp hs _ _ he⟩

end
end DMMAC
