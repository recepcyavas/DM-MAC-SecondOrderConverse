import DMMACProof.DependentSection
import DMMACProof.AdderConverseTarget
import DMMACProof.AdderExampleCapacity

/-! The Section IV channel also factors through the sum of the two inputs. -/
namespace DMMAC
open InfoTheory Filter Topology Asymptotics
noncomputable section

def dependentAdderRows (q : Set.Ioo (0:ℝ) (1/2)) : Fin 3 → Bool → ℝ :=
  ![(dependentMAC q).transition (false,false), (dependentMAC q).transition (false,true),
    (dependentMAC q).transition (true,true)]

theorem dependentAdderRows_isChannel (q : Set.Ioo (0:ℝ) (1/2)) : IsChannel (dependentAdderRows q) := by
  intro i
  fin_cases i <;> exact (dependentMAC q).stochastic _

theorem dependentAdderRows_middle (q : Set.Ioo (0:ℝ) (1/2)) (y : Bool) :
    dependentAdderRows q 1 y = (dependentAdderRows q 0 y+dependentAdderRows q 2 y)/2 := by
  cases y <;> simp [dependentAdderRows] <;> ring

theorem dependentAdderRows_rank_fails (q : Set.Ioo (0:ℝ) (1/2)) :
    ¬ AdderRowRank (dependentAdderRows q) := by
  intro h
  have hc := Matrix.rank_le_card_width (dependentAdderRows q : Matrix (Fin 3) Bool ℝ)
  unfold AdderRowRank at h
  rw [h] at hc
  norm_num at hc

theorem dependentMAC_eq_adder (q : Set.Ioo (0:ℝ) (1/2)) :
    adderMAC (dependentAdderRows q) (dependentAdderRows_isChannel q) = dependentMAC q := by
  show Channel.mk _ _ = Channel.mk _ _
  congr 1
  funext x y
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> rfl

/-- Even with the unique full-support optimizer, the second-order expansion
at unit weight fails for every error probability below one half. -/
theorem dependentAdder_expansion_fails (q : Set.Ioo (0:ℝ) (1/2)) (ε : Set.Ioo (0:ℝ) 1)
    (hε : ε.val < 1/2) (inner : ScarlettSumFaceInnerBound (dependentMAC q).paired ε) :
    let W := adderMAC (dependentAdderRows q) (dependentAdderRows_isChannel q)
    ¬ ((fun k : ℕ => cStar W ⟨k+1,Nat.succ_pos k⟩ ε sumRateWeight -
      blockLengthReal k * weightedCapacity W sumRateWeight -
      sqrtBlock k * gaussianCoefficient (dispersion W binaryUniform binaryUniform) ε sumRateWeight)
        =o[atTop] sqrtBlock) := by
  dsimp only
  rw [dependentMAC_eq_adder]
  intro h
  let B := gaussianCoefficient (dispersion (dependentMAC q) binaryUniform binaryUniform) ε sumRateWeight
  let D := dependentCoefficient q.val ε
  have hBD : B < D := dependentMAC_strict_improvement q ε hε
  have hlim := (isLittleO_iff_tendsto (fun k hk => ((sqrtBlock_pos k).ne' hk).elim)).1 h
  have hlim' : Tendsto (fun k => dependentNormalizedExcess q ε k - B) atTop (𝓝 0) := by
    refine hlim.congr (fun k => ?_)
    change (_-sqrtBlock k*B)/sqrtBlock k = _-B
    rw [sub_div,mul_div_cancel_left₀ _ (sqrtBlock_pos k).ne']
    rfl
  have he := dependentMAC_eventual_normalized_lower q ε inner ((B+D)/2) (by linarith only [hBD])
  have hu := hlim'.eventually_lt_const (show (0:ℝ) < (D-B)/2 by linarith only [hBD])
  obtain ⟨k,hk,hu⟩ := (he.and hu).exists
  linarith only [hk,hu]

end
end DMMAC
