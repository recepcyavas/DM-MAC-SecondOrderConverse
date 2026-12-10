import DMMACProof.PartitionEngine
import DMMACProof.PartitionRates
import DMMACProof.LinearCellBounds
import DMMACProof.QuadraticSplit

/-! Inserting the two verified splitting inequalities into finite refinement. -/
namespace DMMAC
open Finset
open scoped BigOperators
noncomputable section

variable {Ω ι : Type*} [DecidableEq Ω] [Fintype ι]

/-- The constructive partition step of Lemma 4, before the entropy-rate
absorption using the preceding codebook mean bound. The same partition carries
both estimates and refines the two initial bins. -/
theorem partition_concentration {C : Finset Ω} (hC : C.Nonempty) (P₀ : Finpartition C)
    (n : ℕ) (hn : 0 < n) (A : Ω → EuclideanSpace ℝ ι) (β c₇ : ℝ)
    (hβ : 0 < β) (hc₇ : 0 < c₇)
    (base : ∀ x, ‖A x‖^2 ≤ 2*(n:ℝ))
    (resid : ∀ J : Finset Ω, J.Nonempty → ∀ x ∈ J, ‖A x-cellMean J A‖^2 ≤ 2*(n:ℝ))
    (linearFacts : ∀ J : Finset Ω, J.Nonempty → LinearTailStable (β/c₇) J A →
      CellMGF β J A ∧ CellCovBound β J A) :
    ∃ P : Finpartition C, P ≤ P₀ ∧
      (∀ J ∈ P.parts, CellMGF β J A ∧ quadStable ((n:ℝ)^(3/4:ℝ)) J A ∧ CellCovBound β J A) ∧
      partEntropy P ≤ partEntropy P₀ + (c₇/β+2*partitionLog n/partitionLevel n)*partPhi P A +
        (partitionLog n/(partitionLevel n)^2)*(8*β*(n:ℝ)) := by
  let φ := fun J => ‖cellMean J A‖^2
  let ψ := fun J => cellPsi β J A
  let L := fun J => LinearTailStable (β/c₇) J A
  let Q := fun J => quadStable ((n:ℝ)^(3/4:ℝ)) J A
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha := partitionLevel_pos hn
  have hell : 0 ≤ partitionLog n := by
    unfold partitionLog
    have hp : 1 ≤ (n:ℝ)^(5/4:ℝ) := Real.one_le_rpow hn' (by norm_num)
    have h := Real.log_nonneg (show 1 ≤ 64*(n:ℝ)^(5/4:ℝ) by linarith)
    linarith
  have ψbounds (J : Finset Ω) (hJ : J.Nonempty) (hL : L J) :
      0 ≤ ψ J ∧ ψ J ≤ 8*β*(n:ℝ) := by
    refine ⟨cellPsi_nonneg β hβ.le A, (cellPsi_cap hJ A hβ.le (linearFacts J hJ hL).2).trans ?_⟩
    have hc : (0:ℝ) < J.card := by exact_mod_cast hJ.card_pos
    have hmean : cellAvg J (fun x => ‖A x‖^2) ≤ 2*(n:ℝ) := by
      apply (div_le_iff₀ hc).2
      calc ∑ x ∈ J, ‖A x‖^2 ≤ ∑ _x ∈ J, 2*(n:ℝ) := sum_le_sum fun x _ => base x
           _ = _ := by simp [nsmul_eq_mul,mul_comm]
    nlinarith only [mul_le_mul_of_nonneg_left hmean (show 0 ≤ 4*β by positivity)]
  have gain {J T : Finset Ω} (ht : T ⊆ J) (h₁ : T.Nonempty) (h₂ : (J \ T).Nonempty) :
      φ J ≤ partAvg (splitPart ht h₁ h₂) φ := by
    have he := split_energy_gain ht h₁ h₂ A
    have hv : 0 ≤ 1-cellWeight J T := (cellWeight_compl ht (h₁.mono ht)) ▸ cellWeight_nonneg J (J \ T)
    have hnn := mul_nonneg (mul_nonneg (cellWeight_nonneg J T) hv)
      (sq_nonneg ‖cellMean T A - cellMean (J \ T) A‖)
    exact sub_nonneg.mp (he.ge.trans' hnn)
  obtain ⟨P,hP0,hP,hentropy⟩ := partition_refinement_budget hC P₀ L Q φ ψ
      (c₇/β) (2*partitionLog n/partitionLevel n) (partitionLog n/(partitionLevel n)^2)
      (8*β*(n:ℝ)) (by positivity) (by positivity) (by positivity)
      (fun J _ => sq_nonneg _) ψbounds (@gain) (fun J hJ hbad => by
        obtain ⟨T,ht,h₁,h₂,hh⟩ := exists_linear_split (div_pos hβ hc₇) hJ A hbad
        refine ⟨T,ht,h₁,h₂,?_⟩
        change Real.binEntropy (cellWeight J T) ≤ (c₇/β) * (partPhi (splitPart ht h₁ h₂) A - ‖cellMean J A‖^2)
        rw [split_energy_gain ht h₁ h₂ A]
        simpa only [one_div,inv_div] using hh)
      (fun J hJ hlin hbad => by
        have hbad' : ¬ quadStable (2*(partitionLevel n)^2) J A := by
          rw [partitionLevel_sq]
          exact hbad
        obtain ⟨T,ht,h₁,h₂,hh⟩ := quadraticSplitCharge hJ A ha (show 0 < 2*(n:ℝ) by positivity)
          (partitionLog_calibration hn).le (resid J hJ) (linearFacts J hJ hlin).2 hbad'
        exact ⟨T,ht,h₁,h₂,fun R hR _ => hh R hR⟩)
  exact ⟨P,hP0,fun J hJ => ⟨(linearFacts J (P.nonempty_of_mem_parts hJ) (hP J hJ).1).1,
    (hP J hJ).2, (linearFacts J (P.nonempty_of_mem_parts hJ) (hP J hJ).1).2⟩,hentropy⟩

end
end DMMAC
