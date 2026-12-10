import DMMACProof.OutputCorrelation

/-! A noiseless repeated fair bit across two channel uses gives a nonzero output statistic. -/
namespace DMMAC.OutputExample
open DMMAC InfoTheory Finset
open Classical
noncomputable section

private abbrev Bit := Fin 2
private def word (m : Bit) (_t : Fin 2) : Bit := m
private def indicators := centeredIndicatorStack word (fun _ _ => (1:ℝ)/2)
private def F := offBlock (finiteCovariance (uniformPMF Bit) (fun m i => indicators m i))

private theorem cov_entries (s t i j : Bit) :
    F (s,i) (t,j) = if s=t then 0 else if i=j then 1/4 else -1/4 := by
  fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;>
    norm_num [F,offBlock,finiteCovariance,indicators,centeredIndicatorStack,word,
      InfoTheory.expect,uniformPMF,Fin.sum_univ_two]

/-- Total squared off-block covariance with both indicator coordinates retained. -/
theorem repeated_bit_energy : quadFrobSq F = 1/2 := by
  norm_num [quadFrobSq,Fintype.sum_prod_type,Fin.sum_univ_two,cov_entries]

/-- The quadratic statistic is one half under the repeated-bit law. -/
theorem repeated_bit_gamma (m : Fin 2) : quadEval F (indicators m) = 1/2 := by
  fin_cases m <;>
    norm_num [quadEval,quadPair,quadOuter,Fintype.sum_prod_type,Fin.sum_univ_two,
      cov_entries,indicators,centeredIndicatorStack,word]

/-- The same test matrix has mean zero under two independent fair output symbols. -/
theorem product_bit_gamma_mean :
    expect (prodDist (uniformPMF Bit) (uniformPMF Bit)) (fun z =>
      quadEval F (centeredIndicatorStack (fun v (t : Bit) => if t=0 then v.1 else v.2)
        (fun _ _ => (1:ℝ)/2) z)) = 0 := by
  norm_num [InfoTheory.expect,prodDist,uniformPMF,quadEval,quadPair,quadOuter,
    Fintype.sum_prod_type,Fin.sum_univ_two,cov_entries,centeredIndicatorStack]
end
end DMMAC.OutputExample
