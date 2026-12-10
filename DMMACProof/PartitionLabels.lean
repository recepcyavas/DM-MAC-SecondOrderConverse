import DMMACProof.CenteredLabel
import DMMACProof.RetainedObservation
import DMMACProof.PartitionCells

/-! A partition of the retained messages is an ordinary finite label.
The uniform cell averages are the conditional means on the original
retained probability space. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section
open Classical

variable {M Ω X Γ : Type*} [Fintype M] [DecidableEq M] [Nonempty M] [Fintype Ω] [Fintype Γ] [Fintype X]
variable {n : ℕ}

def cellLabel (P : Finpartition (univ : Finset M)) (m : M) : P.parts :=
  ⟨P.part m, P.part_mem.2 (mem_univ m)⟩

omit [Nonempty M] in
theorem cellLabel_eq_iff (P : Finpartition (univ : Finset M)) (m : M) (J : P.parts) :
    cellLabel P m = J ↔ m ∈ J.val := by
  rw [Subtype.ext_iff]
  exact P.part_eq_iff_mem J.property

omit [Nonempty M] in
theorem cellLabel_mass (P : Finpartition (univ : Finset M)) (J : P.parts) :
    InfoTheory.dist (uniformPMF M) (cellLabel P) J = cellWeight univ J.val := by
  classical
  unfold InfoTheory.dist cellWeight uniformPMF
  simp_rw [cellLabel_eq_iff]
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]

omit [Nonempty M] in
theorem partition_entropy_uniform (P : Finpartition (univ : Finset M)) :
    entropyRV (uniformPMF M) (cellLabel P) = partEntropy P := by
  classical
  unfold entropyRV
  rw [entropy_eq_expect]
  unfold InfoTheory.expect partEntropy partAvg
  conv_rhs => rw [← Finset.sum_coe_sort]
  apply sum_congr rfl
  intro j _
  change Real.log (1 / InfoTheory.dist (uniformPMF M) (cellLabel P) j) *
    InfoTheory.dist (uniformPMF M) (cellLabel P) j = _
  simp only [cellLabel_mass,cellWeight,one_div,inv_div]
  ring

omit [Nonempty M] in
theorem partPhi_as_message_expect (P : Finpartition (univ : Finset M)) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : M → E) :
    partPhi P A = InfoTheory.expect (uniformPMF M) (fun m => ‖cellMean (P.part m) A‖^2) := by
  unfold partPhi partAvg InfoTheory.expect
  rw [← Finset.sum_coe_sort]
  calc
    _ = ∑ j : P.parts, InfoTheory.dist (uniformPMF M) (cellLabel P) j * ‖cellMean j.val A‖^2 := by
      apply sum_congr rfl; intro j _; rw [cellLabel_mass]
    _ = _ := by
      simpa only [cellLabel, mul_comm] using
        (sum_dist_mul (uniformPMF M) (cellLabel P) (fun j : P.parts => ‖cellMean j.val A‖^2))

theorem uniform_cell_conditional_mean (P : Finpartition (univ : Finset M))
    (word : M → Fin n → X) (Q : Fin n → X → ℝ) (m : M) :
    conditionalCenteredStack (uniformPMF M) (cellLabel P) word Q (cellLabel P m) =
      cellMean (P.part m) (centeredIndicatorStack word Q) := by
  classical
  have hJ : 0 < ((P.part m).card : ℝ) := by exact_mod_cast (P.part_nonempty.2 (mem_univ m)).card_pos
  have hM : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hnum (J : P.parts) (f : M → ℝ) :
      (∑ x, if cellLabel P x = J then uniformPMF M x * f x else 0) =
        (1 / (Fintype.card M:ℝ)) * ∑ x ∈ J.val, f x := by
    simp_rw [cellLabel_eq_iff]
    rw [← sum_filter]
    have hs : univ.filter (fun i => i ∈ J.val) = J.val := by ext x; simp
    rw [hs, mul_sum]
    simp [uniformPMF]
  ext i
  rw [cellMean_apply]
  simp only [conditionalCenteredStack,WithLp.ofLp_toLp,hnum,cellLabel_mass]
  change (1 / (Fintype.card M:ℝ) * _) / cellWeight univ (P.part m) = cellAvg (P.part m) _
  simp [cellWeight,cellAvg]
  field_simp
  rfl

theorem partition_phi_uniform (P : Finpartition (univ : Finset M))
    (word : M → Fin n → X) (Q : Fin n → X → ℝ) :
    partPhi P (centeredIndicatorStack word Q) = labelEnergy (uniformPMF M) (cellLabel P) word Q := by
  rw [partPhi_as_message_expect, ← expect_sq_conditionalCenteredStack uniformPMF_isPMF]
  congr 1
  funext m
  rw [uniform_cell_conditional_mean]

omit [Nonempty M] [DecidableEq M] in
theorem labelEnergy_pullback (μ : Ω → ℝ) (m : Ω → M) (L : M → Γ) (word : M → Fin n → X)
    (Q : Fin n → X → ℝ) :
    labelEnergy μ (L ∘ m) (word ∘ m) Q = labelEnergy (InfoTheory.dist μ m) L word Q := by
  have cond (t : Fin n) (l : Γ) (a : X) :
      condDist μ (fun z => word (m z) t) (L ∘ m) l a =
        condDist (InfoTheory.dist μ m) (fun z => word z t) L l a := by
    unfold condDist
    rw [dist_comp_eq μ m L]
    change InfoTheory.dist μ ((pair L (fun z => word z t)) ∘ m) (l,a) / _ = _
    rw [dist_comp_eq]
  unfold labelEnergy
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro l _
  rw [dist_comp_eq μ m L]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [show condDist μ (fun z => (word ∘ m) z t) (L ∘ m) l a = _ from cond t l a]

end
end DMMAC
