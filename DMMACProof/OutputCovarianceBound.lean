import DMMACProof.OutputMessageMoments
import DMMACProof.ChannelRowProjection
import DMMACProof.OffBlockOperator

/-! The two bounds (95) for the actual off-diagonal output covariance in a pair of cells. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section
variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}

/-- The projection variance of the random channel rows in two independent cells. -/
theorem product_rowProjection_variance_le {M N : Type*} [Fintype M] [Fintype N]
    (W : Channel X₁ X₂ Y) (J : Finset M) (K : Finset N) (hJ : J.Nonempty) (hK : K.Nonempty)
    (a : M → Fin n → X₁) (b : N → Fin n → X₂) (p : Fin n → X₁ → ℝ) (r : Fin n → X₂ → ℝ)
    (q : Fin n → Y → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (h₁ : CellCovBound β J (centeredIndicatorStack a p))
    (h₂ : CellCovBound β K (centeredIndicatorStack b r)) (v : EuclideanSpace ℝ (Fin n × Y)) :
    variance (prodDist (cellUniform J) (cellUniform K))
        (fun m : M × N => ⟪v,centeredChannelRows (fun t => W.transition (a m.1 t,b m.2 t)) q⟫_ℝ) ≤
      (2*((Fintype.card X₁:ℝ)+Fintype.card X₂)*β)*‖v‖^2 := by
  let f := fun m : M × N => ⟪v,centeredChannelRows (fun t => W.transition (a m.1 t,b m.2 t)) q⟫_ℝ
  let μ := cellUniform J
  let ν := cellUniform K
  have hμ : IsPMF μ := cellUniform_isPMF J hJ
  have hν : IsPMF ν := cellUniform_isPMF K hK
  calc
    variance (prodDist μ ν) f ≤ _ := variance_prod_le_cond hμ hν f
    _ ≤ expect μ (fun _ => 2*β*((Fintype.card X₂:ℝ)*‖v‖^2)) +
        expect ν (fun _ => 2*β*((Fintype.card X₁:ℝ)*‖v‖^2)) := by
      apply add_le_add
      · exact expect_mono hμ.nonneg fun i => rowProjection_variance_le K hK b r q
          (fun t x => W.transition (a i t,x)) (fun t x => W.stochastic _) hβ h₂ v
      · exact expect_mono hν.nonneg fun j => rowProjection_variance_le J hJ a p q
          (fun t x => W.transition (x,b j t)) (fun t x => W.stochastic _) hβ h₁ v
    _ = _ := by rw [expect_const hμ,expect_const hν]; ring

/-- Lemma 6, (95), with c₄ = 2(|X₁|+|X₂|). -/
theorem outputOffCov_norms (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) {β : ℝ} (hβ : 0 ≤ β)
    (h₁ : CellCovBound β l.1.val (centeredIndicatorStack (fun i : A => c.enc₁ i.val) (rectInput₁ c A)))
    (h₂ : CellCovBound β l.2.val (centeredIndicatorStack (fun j : B => c.enc₂ j.val) (rectInput₂ c B))) :
    let c₄ := 2*((Fintype.card X₁:ℝ)+Fintype.card X₂)
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (outputOffCov W c A B P S l)‖ ≤ c₄*β ∧
      quadFrobSq (outputOffCov W c A B P S l) ≤ 2*c₄*β*n := by
  let cap := 2*((Fintype.card X₁:ℝ)+Fintype.card X₂)*β
  let p := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
  let Z := fun m : A × B => centeredChannelRows (fun t => W.transition (c.enc₁ m.1.val t,c.enc₂ m.2.val t)) p
  let μ := prodDist (cellUniform l.1.val) (cellUniform l.2.val)
  let V := finiteCovariance μ (fun m i => Z m i)
  have hJ := P.nonempty_of_mem_parts l.1.property
  have hK := S.nonempty_of_mem_parts l.2.property
  have hμ : IsPMF μ := (cellUniform_isPMF _ hJ).prodDist (cellUniform_isPMF _ hK)
  have hcap0 : 0 ≤ cap := by dsimp [cap]; positivity
  have hcap (v : EuclideanSpace ℝ (Fin n × Y)) :
      variance μ (fun m => ⟪v,Z m⟫_ℝ) ≤ cap*‖v‖^2 :=
    product_rowProjection_variance_le W _ _ hJ hK _ _ _ _ p hβ h₁ h₂ v
  have hV : outputOffCov W c A B P S l = offBlock V :=
    outputOffCov_eq_message_covariance W c A B hA hB P S l
  have hsym : V.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, V, finiteCovariance, Matrix.of_apply]
    simp_rw [mul_comm]
  rw [hV]
  constructor
  · apply offBlock_opNorm_le hsym hcap0
    · intro v
      exact (quadEval_finiteCovariance hμ Z v).symm ▸ variance_nonneg hμ.nonneg _
    · intro v
      exact (quadEval_finiteCovariance hμ Z v).trans_le (hcap v)
  · have hn (m : A × B) : ‖Z m‖^2 ≤ 2*(n:ℝ) :=
      centeredChannelRows_norm_sq_le (fun t => W.stochastic _) (fun t => outputLaw_isPMF W
        (rectInput₁_isPMF _ _ hA _) (rectInput₂_isPMF _ _ hB _))
    calc
      quadFrobSq (offBlock V) ≤ quadFrobSq V := quadFrobSq_offBlock_le _
      _ ≤ cap * expect μ (fun m => ‖Z m‖^2) := quadFrobSq_finiteCovariance_le hμ Z hcap0 hcap
      _ ≤ cap * expect μ (fun _ => 2*(n:ℝ)) := mul_le_mul_of_nonneg_left (expect_mono hμ.nonneg hn) hcap0
      _ = _ := by rw [expect_const hμ]; dsimp [cap]; ring

end
end DMMAC
