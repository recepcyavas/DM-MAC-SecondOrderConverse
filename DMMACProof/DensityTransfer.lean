import DMMACProof.Transfer
import DMMACProof.RetainedLetters
import DMMACProof.Pentagon
import InfoTheoryLib.Network.MACConverse

/-! The one-letter marginal distributions and the density estimate in Lemma 2. -/
namespace DMMAC
open InfoTheory Finset
open scoped BigOperators
noncomputable section
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

/-- Distribution of (X₁ₜ,X₂ₜ,Yₜ) before conditioning on successful decoding. -/
theorem retainedJoint_letter_dist (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (t : Fin n) :
    InfoTheory.dist (retainedJoint W c A B)
      (fun z => ((c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t),z.2 t)) =
        macJoint (rectInput₁ c A t) (rectInput₂ c B t) W.transition := by
  let q := prodDist (uniformPMF A) (uniformPMF B)
  let xs := fun (m : A × B) => zipSeq (c.enc₁ m.1.val) (c.enc₂ m.2.val)
  let F := fun m : A × B => (c.enc₁ m.1.val t,c.enc₂ m.2.val t)
  funext z
  rcases z with ⟨⟨a,b⟩,y⟩
  have h := dist_codeLaw_letter (ν := q) (x := xs) W.stochastic F id t (fun _ => rfl) (a,b) y
  rw [dist_codeLaw_comp_fst W.stochastic] at h
  change _ = InfoTheory.dist q F (a,b) * W.transition (a,b) y at h
  calc
    _ = InfoTheory.dist q F (a,b) * W.transition (a,b) y := h
    _ = _ := by
      dsimp only [q,F]
      exact congrArg (fun s => s * W.transition (a,b) y)
        (dist_prodDist_pair (uniformPMF A) (uniformPMF B)
          (fun i : A => c.enc₁ i.val t) (fun j : B => c.enc₂ j.val t) a b)

private theorem retained_density_mean (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (t : Fin n) (j : Fin 2) :
    InfoTheory.expect (retainedJoint W c A B) (fun z => rectDensity W c A B t z j) =
      ∑ xy, macJoint (rectInput₁ c A t) (rectInput₂ c B t) W.transition xy *
        infoDensity W (rectInput₁ c A t) (rectInput₂ c B t) xy j := by
  let obs := fun z : RectangleObservation A B Y n =>
    ((c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t),z.2 t)
  let g := fun xy => infoDensity W (rectInput₁ c A t) (rectInput₂ c B t) xy j
  let μ := retainedJoint W c A B
  calc
    _ = ∑ z, μ z * g (obs z) := sum_congr rfl (fun z _ => mul_comm _ _)
    _ = ∑ xy, InfoTheory.dist μ obs xy * g xy := (sum_dist_mul μ obs g).symm
    _ = _ := by
      change ∑ xy, InfoTheory.dist (retainedJoint W c A B) _ xy * g xy = _
      rw [retainedJoint_letter_dist W c A B t]

/-- Under the retained product message law the weighted information sum has mean
equal to the sum of the weighted mutual informations of its coordinate laws. -/
theorem rectWeightedDensity_mean (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (α : ℝ) {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    InfoTheory.expect (retainedJoint W c A B) (rectWeightedDensitySum W c A B α) =
    ∑ t, productObjective W α (rectInput₁ c A t) (rectInput₂ c B t) := by
  unfold rectWeightedDensitySum
  rw [expect_sum]
  apply sum_congr rfl
  intro t _
  rw [expect_add, expect_const_mul, expect_const_mul, retained_density_mean,
    retained_density_mean, mean_infoDensity_zero W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t),
    mean_infoDensity_one W (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t)]
  rfl

/-- The same two weights combine the two success-conditioned density sums. -/
theorem rectWeighted_eventMean_eq (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (α : ℝ) :
    let μ := retainedJoint W c A B
    let S := retainedSuccess c A B
    eventMean μ S (rectWeightedDensitySum W c A B α) =
      (1-α) * eventMean μ S (rectDensitySum W c A B 0) +
        α * eventMean μ S (rectDensitySum W c A B 1) := by
  intro μ S
  have heq : rectWeightedDensitySum W c A B α = fun z =>
      (1-α) * rectDensitySum W c A B 0 z + α * rectDensitySum W c A B 1 z := by
    funext z
    simp only [rectWeightedDensitySum, rectDensitySum, sum_add_distrib, mul_sum]
  rw [heq, ← expect_eventLaw, expect_add, expect_const_mul, expect_const_mul,
    expect_eventLaw, expect_eventLaw]

/-- Equation (transfer_I). The harmless extra 1 in the normalization permits a
singleton output alphabet (when the exact log bound is zero). -/
theorem rectDensityTransfer (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (α : Set.Ioc (0:ℝ) 1) (hW : ∀ x y, 0 < W.transition x y) (hn : 3 ≤ n)
    {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hp : 0 < rectSuccess W c A B) (ht : rectProductTestBound W c A B (rectEta n)) :
    |eventMean (retainedJoint W c A B) (retainedSuccess c A B) (rectWeightedDensitySum W c A B α.1) -
      ∑ t, productObjective W α.1 (rectInput₁ c A t) (rectInput₂ c B t)| ≤
        (1+densityLogBound W) * ((4*(Fintype.card X₂:ℝ)+1)/rectSuccess W c A B*rectDelta n) := by
  let L := 1 + densityLogBound W
  have hL : 0 < L := by dsimp [L]; linarith [densityLogBound_nonneg W hW]
  let F := fun (t : Fin n) (i : A) (x : X₂) (y : Y) =>
    let D := infoDensity W (rectInput₁ c A t) (rectInput₂ c B t) ((c.enc₁ i.val t,x),y)
    (1-α.1)*D 0 + α.1*D 1
  have bound (t : Fin n) (i : A) (x : X₂) (y : Y) : |F t i x y| ≤ densityLogBound W := by
    let D := infoDensity W (rectInput₁ c A t) (rectInput₂ c B t) ((c.enc₁ i.val t,x),y)
    have hb (k : Fin 2) : |D k| ≤ densityLogBound W :=
      infoDensity_abs_le W hW (rectInput₁_isPMF c A hA t) (rectInput₂_isPMF c B hB t) _ k
    calc
      _ ≤ |(1-α.1)*D 0| + |α.1*D 1| := abs_add_le _ _
      _ ≤ (1-α.1)*densityLogBound W + α.1*densityLogBound W := by
        rw [abs_mul,abs_mul, abs_of_nonneg (sub_nonneg.mpr α.2.2), abs_of_nonneg α.2.1.le]
        exact add_le_add (mul_le_mul_of_nonneg_left (hb 0) (sub_nonneg.mpr α.2.2))
          (mul_le_mul_of_nonneg_left (hb 1) α.2.1.le)
      _ = _ := by ring
  have hscaled (t : Fin n) (i : A) (x : X₂) (y : Y) : |F t i x y / L| ≤ 1 := by
    rw [abs_div, abs_of_pos hL, div_le_one hL]
    dsimp [L]
    linarith [bound t i x y]
  have h := transfer_first W c hn hA hB hp ht (fun t i x y => F t i x y / L) hscaled
  have heq : (fun z : RectangleObservation A B Y n => ∑ t, F t z.1.1 (c.enc₂ z.1.2.val t) (z.2 t) / L) =
      fun z => L⁻¹ * rectWeightedDensitySum W c A B α.1 z := by
    funext z
    rw [← sum_div, div_eq_inv_mul]
    rfl
  dsimp only at h
  rw [heq, ← expect_eventLaw, expect_const_mul, expect_const_mul, expect_eventLaw, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hL), ← div_eq_inv_mul, div_le_iff₀ hL] at h
  rw [← rectWeightedDensity_mean W c α.1 hA hB]
  exact h.trans_eq (mul_comm _ _)

end
end DMMAC
