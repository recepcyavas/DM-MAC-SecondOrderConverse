import DMMACProof.PartitionRefinement
import DMMACProof.QuadraticSplit

/-! A quadratic split that carries no mean energy at all. -/
namespace DMMAC.QuadraticSplitExample
open Finset
open scoped BigOperators
noncomputable section

def observations (i : Fin 3) : EuclideanSpace ℝ Unit :=
  WithLp.toLp 2 fun _ => if i = 0 then -1 else if i = 1 then 0 else 1

def outer : Finset (Fin 3) := {0,2}

private theorem outer_ne : outer.Nonempty := ⟨0, by simp [outer]⟩
private theorem middle : (univ : Finset (Fin 3)) \ outer = {1} := by decide
private theorem middle_ne : ((univ : Finset (Fin 3)) \ outer).Nonempty := by simp [middle]

def partition : Finpartition (univ : Finset (Fin 3)) :=
  splitPart (subset_univ outer) outer_ne middle_ne

theorem means_zero : cellMean univ observations = 0 ∧
    cellMean outer observations = 0 ∧ cellMean ({1} : Finset (Fin 3)) observations = 0 := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> rw [cellMean_apply] <;>
    norm_num [cellAvg, observations, outer, Fin.sum_univ_three]

theorem covariance_values :
    cellCov univ observations () () = 2/3 ∧ cellCov outer observations () () = 1 ∧
      cellCov ({1} : Finset (Fin 3)) observations () () = 0 := by
  obtain ⟨a,b,c⟩ := means_zero
  refine ⟨?_,?_,?_⟩
  · rw [cellCov_eq_raw univ_nonempty, a]
    norm_num [cellAvg, observations, Fin.sum_univ_three]
  · rw [cellCov_eq_raw outer_ne, b]
    norm_num [cellAvg, observations, outer]
  · rw [cellCov_eq_raw (singleton_nonempty _), c]
    norm_num [cellAvg, observations]

def test : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1

theorem high_quadratic_values (x : Fin 3) :
    x ∈ outer ↔ 1/4 < quadXi univ observations test x := by
  unfold quadXi
  rw [cellAvg_quad_center univ_nonempty observations test, means_zero.1,sub_zero]
  fin_cases x <;> norm_num [quadPair,quadEval,quadOuter,test,observations,outer,
    covariance_values.1]

theorem variance_of_test :
    cellAvg univ (fun x => (quadXi univ observations test x)^2) = 2/9 := by
  simp only [quadXi,means_zero.1,sub_zero]
  norm_num [cellAvg,quadPair,quadEval,quadOuter,test,observations,Fin.sum_univ_three,
    covariance_values.1]

/-- Mean gain is zero and the covariance potential increases by 2/9, for
every beta. Hence a bound charging only the change of conditional means
would have no budget for the positive entropy of this split. -/
theorem potential_gain (β : ℝ) :
    partPhi partition observations - ‖cellMean univ observations‖^2 = 0 ∧
    partAvg partition (fun D => cellPsi β D observations) - cellPsi β univ observations = 2/9 := by
  obtain ⟨ha,hb,hc⟩ := means_zero
  obtain ⟨hK,hL,hM⟩ := covariance_values
  have hρ : cellWeight (univ : Finset (Fin 3)) outer = 2/3 := by norm_num [cellWeight,outer]
  constructor
  · rw [partition,split_energy_gain,middle, hb,hc]
    simp
  · rw [partition,partAvg_split,middle,hρ]
    simp [cellPsi,quadFrobSq,ha,hb,hc,hK,hL,hM]
    norm_num

theorem entropy_positive : 0 < partEntropy partition := by
  rw [partition,partEntropy_split]
  apply Real.binEntropy_pos <;> norm_num [cellWeight,outer]

end
end DMMAC.QuadraticSplitExample
