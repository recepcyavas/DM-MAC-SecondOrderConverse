import DMMACProof.PairCellObservation
import DMMACProof.WeightedCapacity

/-! Cell reference distributions and centered information sums used in Part C. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def cellInput₁ (c : Code X₁ X₂ Y n M₁ M₂) (J : Finset A) (t : Fin n) : X₁ → ℝ :=
  cellSymbolPMF J (fun i => c.enc₁ i.val) t

def cellInput₂ (c : Code X₁ X₂ Y n M₁ M₂) (K : Finset B) (t : Fin n) : X₂ → ℝ :=
  cellSymbolPMF K (fun j => c.enc₂ j.val) t

def cellInfoDensity (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (t : Fin n) (z : RectangleObservation A B Y n)
    (k : Fin 2) : ℝ :=
  infoDensity W (cellInput₁ c J t) (cellInput₂ c K t)
    ((c.enc₁ z.1.1.val t, c.enc₂ z.1.2.val t),z.2 t) k

def cellInfoDensitySum (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (z : RectangleObservation A B Y n) (k : Fin 2) : ℝ :=
  ∑ t, cellInfoDensity W c J K t z k

def cellZeta (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (z : RectangleObservation A B Y n) (k : Fin 2) : ℝ :=
  (cellInfoDensitySum W c l.1.val l.2.val z k -
    expect (pairCellLaw W c A B P S l) (fun u => cellInfoDensitySum W c l.1.val l.2.val u k)) /
    Real.sqrt (n : ℝ)

/-- The channel-conditional mean table in (104) uses the retained marginals. -/
def rectDensityMean (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (t : Fin n) (a : X₁) (b : X₂)
    (k : Fin 2) : ℝ :=
  expect (W.transition (a,b))
    (fun y => infoDensity W (rectInput₁ c A t) (rectInput₂ c B t) ((a,b),y) k)

/-- The unnormalized interaction in (105) depends only on the two messages. -/
def cellInteractionRawMessage (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (m : A × B) (k : Fin 2) : ℝ :=
  ∑ t, ∑ a : X₁, ∑ b : X₂,
    ((if c.enc₁ m.1.val t = a then 1 else 0) - cellInput₁ c J t a) *
    rectDensityMean W c A B t a b k *
    ((if c.enc₂ m.2.val t = b then 1 else 0) - cellInput₂ c K t b)

def cellInteractionRaw (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (z : RectangleObservation A B Y n) (k : Fin 2) : ℝ :=
  cellInteractionRawMessage W c J K z.1 k

/-- The unnormalized channel noise in (106). -/
def rectNoiseRaw (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (z : RectangleObservation A B Y n) (k : Fin 2) : ℝ :=
  ∑ t, (rectDensity W c A B t z k -
    rectDensityMean W c A B t (c.enc₁ z.1.1.val t) (c.enc₂ z.1.2.val t) k)

theorem cellInput₁_isPMF (c : Code X₁ X₂ Y n M₁ M₂) {J : Finset A}
    (hJ : J.Nonempty) (t : Fin n) : IsPMF (cellInput₁ c J t) :=
  cellSymbolPMF_isPMF hJ _ t

theorem cellInput₂_isPMF (c : Code X₁ X₂ Y n M₁ M₂) {K : Finset B}
    (hK : K.Nonempty) (t : Fin n) : IsPMF (cellInput₂ c K t) :=
  cellSymbolPMF_isPMF hK _ t

/-- The three symbols within a cell pair have the MAC law at the cell marginals. -/
theorem pairCell_letter_dist (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (t : Fin n) :
    InfoTheory.dist (pairCellLaw W c A B P S l)
      (fun z => ((c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t),z.2 t)) =
        macJoint (cellInput₁ c l.1.val t) (cellInput₂ c l.2.val t) W.transition := by
  rw [pairCellLaw_eq_joint W c A B hA hB]
  let q := prodDist (cellUniform l.1.val) (cellUniform l.2.val)
  let xs := fun (m : A × B) => zipSeq (c.enc₁ m.1.val) (c.enc₂ m.2.val)
  let F := fun m : A × B => (c.enc₁ m.1.val t,c.enc₂ m.2.val t)
  funext z
  rcases z with ⟨⟨a,b⟩,y⟩
  have h := dist_codeLaw_letter (ν := q) (x := xs) W.stochastic F id t (fun _ => rfl) (a,b) y
  rw [dist_codeLaw_comp_fst W.stochastic] at h
  change _ = InfoTheory.dist q F (a,b) * W.transition (a,b) y at h
  change InfoTheory.dist (codeLaw q W.transition xs)
    (fun z => (F z.1,z.2 t)) ((a,b),y) = _
  refine h.trans ?_
  unfold cellInput₁ cellInput₂
  exact congrArg (fun u => u * W.transition (a,b) y)
    ((dist_prodDist_pair (cellUniform l.1.val) (cellUniform l.2.val)
       (fun i : A => c.enc₁ i.val t) (fun j : B => c.enc₂ j.val t) a b).trans
      (by rw [dist_cellUniform_symbol,dist_cellUniform_symbol]; rfl))

private theorem cellInfoDensity_mean (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (t : Fin n) (k : Fin 2) :
    expect (pairCellLaw W c A B P S l) (fun z => cellInfoDensity W c l.1.val l.2.val t z k) =
      ∑ xy, macJoint (cellInput₁ c l.1.val t) (cellInput₂ c l.2.val t) W.transition xy *
        infoDensity W (cellInput₁ c l.1.val t) (cellInput₂ c l.2.val t) xy k := by
  let obs := fun z : RectangleObservation A B Y n =>
    ((c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t),z.2 t)
  let g := fun xy => infoDensity W (cellInput₁ c l.1.val t) (cellInput₂ c l.2.val t) xy k
  let μ := pairCellLaw W c A B P S l
  calc
    _ = ∑ z, μ z * g (obs z) := sum_congr rfl (fun z _ => mul_comm _ _)
    _ = ∑ xy, InfoTheory.dist μ obs xy * g xy := (sum_dist_mul μ obs g).symm
    _ = _ := by
      change ∑ xy, InfoTheory.dist (pairCellLaw W c A B P S l) _ xy * g xy = _
      rw [pairCell_letter_dist W c hA hB P S l t]

/-- The two weights in Part C bound the mean at every pair of cells by capacity. -/
theorem cellInfoDensitySum_weighted_mean_le (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (α : Set.Ioc (0 : ℝ) 1) :
    let μ := pairCellLaw W c A B P S l
    (1 - α.1) * expect μ (fun z => cellInfoDensitySum W c l.1.val l.2.val z 0) +
      α.1 * expect μ (fun z => cellInfoDensitySum W c l.1.val l.2.val z 1) ≤
      (n : ℝ) * weightedCapacity W α := by
  dsimp only [cellInfoDensitySum]
  rw [expect_sum, expect_sum, mul_sum, mul_sum, ← sum_add_distrib]
  let θ := weightedCapacity W α
  have hsum : (∑ _ : Fin n, θ) = n * θ := by simp
  change _ ≤ (n : ℝ) * θ
  rw [← hsum]
  apply sum_le_sum
  intro t _
  have hp := cellInput₁_isPMF c (P.nonempty_of_mem_parts l.1.property) t
  have hq := cellInput₂_isPMF c (S.nonempty_of_mem_parts l.2.property) t
  rw [cellInfoDensity_mean W c hA hB P S l,cellInfoDensity_mean W c hA hB P S l,
      mean_infoDensity_zero W hp hq,mean_infoDensity_one W hp hq]
  exact productObjective_le_weightedCapacity W α hp hq

end
end DMMAC
