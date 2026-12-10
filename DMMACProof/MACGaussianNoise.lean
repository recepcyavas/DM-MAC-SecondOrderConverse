import DMMACProof.NoiseCharacteristic
import DMMACProof.PartCReference

/-! The fixed-message Gaussian comparison for the actual noise in (106). -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def rectScalarNoiseLetter (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (u : Fin 2 → ℝ) (m : A × B) (t : Fin n) (y : Y) : ℝ :=
  ∑ k, u k *
    (infoDensity W (rectInput₁ c A t) (rectInput₂ c B t)
      ((c.enc₁ m.1.val t,c.enc₂ m.2.val t),y) k -
     rectDensityMean W c A B t (c.enc₁ m.1.val t) (c.enc₂ m.2.val t) k)

theorem rectScalarNoiseLetter_mean (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (u : Fin 2 → ℝ) (m : A × B) (t : Fin n) :
    expect (W.transition (c.enc₁ m.1.val t,c.enc₂ m.2.val t))
      (rectScalarNoiseLetter W c u m t) = 0 := by
  unfold rectScalarNoiseLetter
  rw [expect_sum]
  apply sum_eq_zero
  intro k _
  rw [expect_const_mul,expect_sub,expect_const (W.stochastic _)]
  dsimp [rectDensityMean]
  ring

/-- The variance of the normalized projected noise given the two messages. -/
def rectNoiseVariance (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (u : Fin 2 → ℝ) (m : A × B) : ℝ :=
  (∑ t, expect (W.transition (c.enc₁ m.1.val t,c.enc₂ m.2.val t))
    (fun y => (rectScalarNoiseLetter W c u m t y)^2))/(n:ℝ)

private theorem rectScalarNoiseLetter_abs_le (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hW : ∀ x y, 0 < W.transition x y) (hA : A.Nonempty) (hB : B.Nonempty)
    (u : Fin 2 → ℝ) (m : A × B) (t : Fin n) (y : Y) :
    |rectScalarNoiseLetter W c u m t y| ≤ 2*densityLogBound W * (∑ k, |u k|) := by
  let x := (c.enc₁ m.1.val t,c.enc₂ m.2.val t)
  let p := W.transition x
  let L := densityLogBound W
  let d (k : Fin 2) (z : Y) := infoDensity W (rectInput₁ c A t) (rectInput₂ c B t) (x,z) k
  have hp : IsPMF p := W.stochastic _
  have hD (k : Fin 2) (z : Y) : |d k z| ≤ L :=
    infoDensity_abs_le W hW (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t) _ _
  have hM (k : Fin 2) : |expect p (d k)| ≤ L := by
    apply abs_le.2
    constructor
    · rw [← expect_const hp (-L)]
      exact expect_mono hp.nonneg (fun z => (abs_le.1 (hD k z)).1)
    · rw [← expect_const hp L]
      exact expect_mono hp.nonneg (fun z => (abs_le.1 (hD k z)).2)
  change |∑ k, u k*(d k y-expect p (d k))| ≤ _
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [abs_mul,mul_comm (2*L)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := abs_sub_le (d k y) 0 (expect p (d k))
  simp only [sub_zero,zero_sub,abs_neg] at h
  exact h.trans (by linarith only [hD k y,hM k])

theorem rect_noise_fixed_message_cf (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hW : ∀ x y, 0 < W.transition x y) (hA : A.Nonempty) (hB : B.Nonempty) (hn : 0 < n)
    (u : Fin 2 → ℝ) (m : A × B)
    (hsize : 2*densityLogBound W*(∑ k, |u k|) ≤ Real.sqrt (n:ℝ)) :
    ‖expectComplex (W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val))
        (fun y => cf ((∑ k, u k*rectNoiseRaw W c (m,y) k)/Real.sqrt (n:ℝ))) -
      Complex.exp (-(rectNoiseVariance W c u m:ℂ)/2)‖ ≤
      (2*Real.exp 1*(2*densityLogBound W*(∑ k, |u k|))^3)/Real.sqrt (n:ℝ) := by
  let p (t : Fin n) := W.transition (c.enc₁ m.1.val t,c.enc₂ m.2.val t)
  have he (y : Fin n → Y) : (∑ k, u k*rectNoiseRaw W c (m,y) k) =
      ∑ t, rectScalarNoiseLetter W c u m t (y t) := by
    simp only [rectNoiseRaw,rectScalarNoiseLetter,mul_sum]
    rw [sum_comm]
    rfl
  simp_rw [he]
  exact normalized_noise_char hn p (fun _ => W.stochastic _) (rectScalarNoiseLetter W c u m)
    (rectScalarNoiseLetter_mean W c u m)
    (mul_nonneg (mul_nonneg (by norm_num) (densityLogBound_nonneg W hW)) (sum_nonneg fun _ _ => abs_nonneg _))
    hsize (rectScalarNoiseLetter_abs_le W c hW hA hB u m)

end
end DMMAC
