import DMMACProof.OutputCorrelation

/-! The conditional Jensen step in the variance of the compensated covariance. -/
namespace DMMAC
open InfoTheory
noncomputable section

variable {M I : Type*} [Fintype M] [Fintype I]

private theorem variance_diff_le {p : M → ℝ} (hp : IsPMF p) (f g : M → ℝ) :
    variance p (fun m => f m-g m) ≤ 2*variance p f+2*variance p g := by
  let F (m : M) := f m-expect p f
  let G (m : M) := g m-expect p g
  have he : (fun m => f m-g m-expect p (fun j => f j-g j)) = fun m => F m-G m := by
    rw [expect_sub]
    funext m
    dsimp [F,G]
    ring
  unfold variance
  change expect p (fun m => ((fun m' => f m'-g m'-expect p (fun j => f j-g j)) m)^2) ≤ _
  rw [he]
  calc
    _ ≤ expect p (fun m => 2*(F m)^2+2*(G m)^2) := expect_mono hp.nonneg fun m => by
      nlinarith only [sq_nonneg (F m+G m)]
    _ = _ := by rw [expect_add,expect_const_mul,expect_const_mul]

private theorem variance_add_fixed {p : M → ℝ} (hp : IsPMF p) (c : ℝ) (g : M → ℝ) :
    variance p (fun m => c+g m) = variance p g := by
  unfold variance
  rw [expect_add,expect_const hp]
  congr 1
  funext m
  ring

/-- If the Gaussian conditional quadratic means have the correct first and second
moment averages, the variance over the cell labels is bounded by the Gaussian
quadratic variance and the Part A quadratic estimate. -/
theorem compensated_trace_variance {p : M → ℝ} (hp : IsPMF p)
    (A : M → Matrix I I ℝ) (Z : M → EuclideanSpace ℝ I)
    (Q : Matrix I I ℝ) (g g₂ : M → ℝ) (c T G : ℝ)
    (hTrace : ∀ m, quadPair Q (A m) = c + (quadEval Q (Z m)-g m))
    (hJensen : ∀ m, (g m)^2 ≤ g₂ m)
    (hGauss : expect p g₂ - (expect p g)^2 ≤ G * quadFrobSq Q)
    (hQuad : variance p (fun m => quadEval Q (Z m)) ≤ T * quadFrobSq Q) :
    variance p (fun m => quadPair Q (A m)) ≤ (2*T+2*G)*quadFrobSq Q := by
  have hg : variance p g ≤ G*quadFrobSq Q := by
    rw [variance_eq hp]
    have hm := expect_mono hp.nonneg hJensen
    linarith only [hm,hGauss]
  simp_rw [hTrace]
  rw [variance_add_fixed hp]
  have h := variance_diff_le hp (fun m => quadEval Q (Z m)) g
  linarith only [h,hQuad,hg]

end
end DMMAC
