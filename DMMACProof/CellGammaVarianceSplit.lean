import DMMACProof.OutputNoiseVariance
import DMMACProof.ChannelRowProjection

/-! The variance split in Appendix B for the actual conditional experiment. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

/-- Total variance and the two-user Efron–Stein bound, with the channel-noise
contribution evaluated. Both message variances are over the opposite user's cell. -/
theorem cellGamma_variance_split (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) :
    let F := outputOffCov W c A B P S l
    let q := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
    let g := fun m : A × B => quadEval F
      (centeredChannelRows (fun t => W.transition (c.enc₁ m.1.val t,c.enc₂ m.2.val t)) q)
    let p := cellUniform l.1.val
    let r := cellUniform l.2.val
    variance (pairCellLaw W c A B P S l) (fun z => outputGamma W c A B P S l z.2) ≤
      (16*(n:ℝ)*‖Matrix.toEuclideanCLM (𝕜 := ℝ) F‖^2 + 16*quadFrobSq F) +
      (expect p (fun i => variance r (fun j => g (i,j))) +
       expect r (fun j => variance p (fun i => g (i,j)))) := by
  intro F q g p r
  let K := fun m : A × B => W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val)
  have hp : IsPMF p := cellUniform_isPMF _ (P.nonempty_of_mem_parts l.1.property)
  have hr : IsPMF r := cellUniform_isPMF _ (S.nonempty_of_mem_parts l.2.property)
  have hK : IsChannel K := fun m => W.blockLaw_isPMF (c.enc₁ m.1.val) (c.enc₂ m.2.val)
  have hq (t : Fin n) : IsPMF (q t) :=
    outputLaw_isPMF W (rectInput₁_isPMF _ _ hA _) (rectInput₂_isPMF _ _ hB _)
  let C := 16*(n:ℝ)*‖Matrix.toEuclideanCLM (𝕜 := ℝ) F‖^2 + 16*quadFrobSq F
  have hnoise (m : A × B) : variance (K m) (outputGamma W c A B P S l) ≤ C :=
    product_output_quadratic_variance (R := fun t => W.transition (c.enc₁ m.1.val t,c.enc₂ m.2.val t))
      (fun _ => W.stochastic _) hq F (outputOffCov_symm W c A B P S l) (fun t a b => offBlock_same _ t a b)
  have hmean : (fun m => expect (K m) (outputGamma W c A B P S l)) = g :=
    funext (cellGamma_messageMean W c A B P S l)
  rw [pairCellLaw_eq_joint W c A B hA hB,variance_joint_eq (hp.prodDist hr) hK,hmean]
  apply add_le_add
  · calc
      _ ≤ expect (prodDist p r) (fun _ => C) := expect_mono (hp.prodDist hr).nonneg hnoise
      _ = _ := expect_const (hp.prodDist hr) _
  · exact variance_prod_le_cond hp hr g

end
end DMMAC
