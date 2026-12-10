import DMMACProof.PartBUniformCellBilinearData
import DMMACProof.BilinearSequenceFromLiterature
import DMMACProof.GaussianQuadraticVariance
import DMMACProof.UniformErrorMajorant
import DMMACProof.RectangleSequence

/-! Uniform characteristic approximation over cells below the variance cutoff. -/
namespace DMMAC
open InfoTheory Filter Topology ProbabilityTheory
open Finset hiding expect
open scoped InnerProductSpace Matrix.Norms.L2Operator
open Classical
noncomputable section
universe u
variable {X₁ X₂ : Type u} [Fintype X₁] [Fintype X₂]

private theorem gaussianCF_eq_exp (v : ℝ) :
    gaussianCF v = Complex.exp (-(v:ℂ)/2) := by
  unfold gaussianCF
  push_cast
  congr 1
  ring

set_option maxHeartbeats 1200000 in
/-- Every selection from a family of good experiments satisfies the
characteristic-function limit, even when some blocklengths admit no selection. -/
private theorem selected_cell_bilinear_limit
    (comp : VanHandelGaussianComparison.{u,0}) (hua : HuaGaussianDensityCoupling.{u,0})
    (tr : CaffarelliGaussianTransport.{u}) (conc : GaussianLipschitzConcentration.{u})
    (chen : ChenGaussianCumulantBound.{u}) {cH v₀ : ℝ} (hcH : 1 ≤ cH) (hv₀ : 0 ≤ v₀)
    {G : ℕ → Type} (E : ∀ k, G k → CellBilinearExperiment X₁ X₂ (k+1) cH v₀)
    (g : ∀ k, Option (G k)) :
    Tendsto (fun k => (g k).elim 0 (fun x => (E k x).error)) atTop (𝓝 0) := by
  let F : ∀ n, CellBilinearExperiment X₁ X₂ n cH v₀
    | 0 => CellBilinearExperiment.zero 0 (zero_le_one.trans hcH) hv₀
    | k+1 => (g k).elim (CellBilinearExperiment.zero (k+1) (zero_le_one.trans hcH) hv₀) (E k)
  have hGauss (n : ℕ) (Q : Matrix (Fin n × X₁) (Fin n × X₁) ℝ) (hQ : Q.IsSymm) :
      Var[quadEval Q; stdGaussian (GaussianVector (Fin n × X₁))] = 2*quadFrobSq Q := by
    simpa using stdGaussian_quadratic_variance Q hQ 1
  have hD (n : ℕ) : (Fintype.card (Fin n × X₁):ℝ) ≤ (Fintype.card X₁:ℝ)*n := by
    simp [Fintype.card_prod,mul_comm]
  have H := rectangular_bilinear_sequence_limit
    (M := fun n => (F n).Left) (N := fun n => (F n).Right)
    (D := fun n => Fin n × X₁) (D₂ := fun n => Fin n × X₂)
    comp hua tr conc chen hGauss
    (fun n => uniformPMF (F n).Left) (fun n => uniformPMF (F n).Right)
    (fun _ => uniformPMF_isPMF) (fun _ => uniformPMF_isPMF)
    (fun n m => by
      have h : 0 < Fintype.card (F n).Left := Fintype.card_pos
      unfold uniformPMF
      positivity)
    (fun n => (F n).U) (fun n => (F n).Z) (fun n => (F n).H)
    cH (Fintype.card X₁:ℝ) 2 1 1 1 v₀ hcH (by positivity)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun n => (F n).matrixNorm) hD
    (fun n => by simpa only [one_mul] using (F n).leftBounds)
    (fun n => by simpa only [one_mul] using (F n).rightBounds)
    (fun n => by simpa only [one_mul] using (F n).covariance)
    (fun n => (F n).momentBound)
  have hF : Tendsto (fun n => (F n).error) atTop (𝓝 0) := by
    simpa only [CellBilinearExperiment.error,CellBilinearExperiment.secondMoment,
      CellBilinearExperiment.statistic,gaussianCF_eq_exp] using H
  refine (hF.comp (tendsto_add_atTop_nat 1)).congr (fun k => ?_)
  change (F (k+1)).error = (g k).elim 0 (fun x => (E k x).error)
  cases h : g k with
  | none =>
    simp only [F,h,Option.elim]
    exact CellBilinearExperiment.zero_error _ _ _
  | some x => simp [F,h]

theorem uniform_cell_bilinear_experiment_error
    (comp : VanHandelGaussianComparison.{u,0}) (hua : HuaGaussianDensityCoupling.{u,0})
    (tr : CaffarelliGaussianTransport.{u}) (conc : GaussianLipschitzConcentration.{u})
    (chen : ChenGaussianCumulantBound.{u}) {cH v₀ : ℝ} (hcH : 1 ≤ cH) (hv₀ : 0 ≤ v₀)
    {G : ℕ → Type} (E : ∀ k, G k → CellBilinearExperiment X₁ X₂ (k+1) cH v₀) :
    ∃ δ : ℕ → ℝ, (∀ k, 0 ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧ ∀ k x, (E k x).error ≤ δ k := by
  obtain ⟨δ,hδ,hE⟩ := uniform_error_majorant (fun k x => (E k x).error) 2 (by norm_num)
    (fun k x => (E k x).error_bounds) (selected_cell_bilinear_limit comp hua tr conc chen hcH hv₀ E)
  exact ⟨fun k => max 0 (δ k),fun _ => le_max_left _ _,hδ.max_right,
    fun k x => (hE k x).trans (le_max_right _ _)⟩

variable {Y : Type*} [Fintype Y] [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
  {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

set_option maxHeartbeats 1200000 in
/-- The uniform error bound for the actual cell laws of a retained sequence. -/
theorem uniform_cell_interaction_gaussian_approximation
    (comp : VanHandelGaussianComparison.{u,0}) (hua : HuaGaussianDensityCoupling.{u,0})
    (tr : CaffarelliGaussianTransport.{u}) (conc : GaussianLipschitzConcentration.{u})
    (chen : ChenGaussianCumulantBound.{u}) (hW : ∀ x y, 0 < W.transition x y)
    (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (P : ∀ k, Finpartition (univ : Finset (r k).first))
    (S : ∀ k, Finpartition (univ : Finset (r k).second))
    (u : Fin 2 → ℝ) {KH KΦ v₀ : ℝ} (hv₀ : 0 ≤ v₀)
    (hb : ∀ᶠ k in atTop,
      CodebookPartitionBounds (k+1) (fun i : (r k).first => (c.code k).enc₁ i.val)
        (rectInput₁ (c.code k) (r k).first) (codeScore₁ W (c.code k) (r k).first (r k).second)
        KH KΦ (P k) ∧
      CodebookPartitionBounds (k+1) (fun i : (r k).second => (c.code k).enc₂ i.val)
        (rectInput₂ (c.code k) (r k).second) (codeScore₂ W (c.code k) (r k).first (r k).second)
        KH KΦ (S k)) :
    ∃ δ : ℕ → ℝ, (∀ k, 0 ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ l : (P k).parts × (S k).parts,
        interactionCellVariance W (c.code k) l.1.val l.2.val u ≤ v₀ →
          cellBilinearError W (c.code k) l.1.val l.2.val u ≤ δ k := by
  let G (k : ℕ) := {l : (P k).parts × (S k).parts //
    CodebookPartitionBounds (k+1) (fun i : (r k).first => (c.code k).enc₁ i.val)
      (rectInput₁ (c.code k) (r k).first) (codeScore₁ W (c.code k) (r k).first (r k).second)
      KH KΦ (P k) ∧
    CodebookPartitionBounds (k+1) (fun i : (r k).second => (c.code k).enc₂ i.val)
      (rectInput₂ (c.code k) (r k).second) (codeScore₂ W (c.code k) (r k).first (r k).second)
      KH KΦ (S k) ∧
    interactionCellVariance W (c.code k) l.1.val l.2.val u ≤ v₀}
  let E (k : ℕ) (l : G k) := cellBilinearExperiment W (c.code k) hW (Nat.succ_pos k)
    (r k).first_nonempty (r k).second_nonempty (P k) (S k) l.property.1 l.property.2.1
    l.val u l.property.2.2
  obtain ⟨δ,hδ,hlim,hE⟩ := uniform_cell_bilinear_experiment_error comp hua tr conc chen
    (cellBilinearMatrixBound_ge_one W u) hv₀ E
  refine ⟨δ,hδ,hlim,?_⟩
  filter_upwards [hb] with k hk
  intro l hv
  let g : G k := ⟨l,hk.1,hk.2,hv⟩
  exact (cellBilinearExperiment_error_eq W (c.code k) hW (Nat.succ_pos k)
    (r k).first_nonempty (r k).second_nonempty (P k) (S k) hk.1 hk.2 l u hv).symm.trans_le (hE k g)

end
end DMMAC

