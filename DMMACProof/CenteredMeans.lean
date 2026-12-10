import DMMACProof.DivergenceBound
import DMMACProof.CenteredLabel
import DMMACProof.RetainedOutputEnergy
import DMMACProof.InputShiftEnergy

/-! Lemma 3 of Part A: one constant controls every finite label. -/
namespace DMMAC
open InfoTheory Filter Topology
noncomputable section
universe v

/-- A label of a single message. The squared norm on the left uses the
centered symbol indicators stacked over time and alphabet symbols. -/
def CodebookMeanBound {Ω M X : Type*} [Fintype Ω] [Fintype X] {n : ℕ}
    (μ : Ω → ℝ) (message : Ω → M) (word : Ω → Fin n → X) (marginal : Fin n → X → ℝ)
    (K Δ : ℝ) : Prop :=
  ∀ (Γ : Type v) [Fintype Γ] (f : M → Γ),
    let L := fun z => f (message z)
    InfoTheory.expect μ (fun z => ‖conditionalCenteredStack μ L word marginal (L z)‖^2) ≤
      K * (Δ + entropyRV μ L)

private def meanConstant (a K J F p₀ : ℝ) := a*(2*K + 2/p₀ + 6*(F/p₀)) + 2*J

private theorem mean_combine {e o d h p p₀ δ bad a K J F : ℝ}
    (h₀ : 0 < p₀) (hpp : p₀ ≤ p) (hd : 0 ≤ δ) (hh : 0 ≤ h)
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hF : 0 ≤ F)
    (hD : d ≤ K*δ) (hb : bad ≤ J*δ) (hI : e ≤ a*o+2*bad)
    (hO : o ≤ 2*(d+h/p) + 6*(F/p*δ)) :
    e ≤ meanConstant a K J F p₀ * (δ+h) := by
  let S := δ+h
  have hδS : δ ≤ S := le_add_of_nonneg_right hh
  have hhS : h ≤ S := le_add_of_nonneg_left hd
  have h1 := hD.trans (mul_le_mul_of_nonneg_left hδS hK)
  have h2 : h/p ≤ (1/p₀)*S := by
    calc h/p ≤ h/p₀ := div_le_div_of_nonneg_left hh h₀ hpp
         _ ≤ S/p₀ := div_le_div_of_nonneg_right hhS h₀.le
         _ = _ := by ring
  have h3 : F/p*δ ≤ (F/p₀)*S := mul_le_mul
    (div_le_div_of_nonneg_left hF h₀ hpp) hδS hd (div_nonneg hF h₀.le)
  have h4 := hb.trans (mul_le_mul_of_nonneg_left hδS hJ)
  have hout : o ≤ (2*K+2/p₀+6*(F/p₀))*S := by
    calc o ≤ _ := hO
         _ ≤ 2*(K*S+(1/p₀)*S)+6*((F/p₀)*S) :=
           add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num))
             (mul_le_mul_of_nonneg_left h3 (by norm_num))
         _ = _ := by ring
  have hx := mul_le_mul_of_nonneg_left hout ha
  change e ≤ meanConstant a K J F p₀ * S
  unfold meanConstant
  linarith only [hI,hx,h4]

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
variable {W : Channel X₁ X₂ Y} {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

/-- Lemma 3, uniformly over both users, every finite label alphabet and every
label map. The same K and the same sufficiently large blocklengths work for all labels. -/
theorem retained_conditional_means (c : OptimalCodeSequence W ε α) (r : RectangleSequence c)
    (hW : ∀ x y, 0 < W.transition x y) {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}
    (hs : IsUniqueProductMaximizer W α p₁ p₂) (hg : positiveGap W p₁ p₂)
    (hr : outputRankCondition W p₁ p₂) (inner : ScarlettLocalInnerBound W ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k : ℕ in atTop,
      let A := (r k).first
      let B := (r k).second
      let μ := retainedJoint W (c.code k) A B
      CodebookMeanBound.{v} μ (fun z => z.1.1) (fun z => (c.code k).enc₁ z.1.1.val)
        (rectInput₁ (c.code k) A) K (rectDelta (k+1)) ∧
      CodebookMeanBound.{v} μ (fun z => z.1.2) (fun z => (c.code k).enc₂ z.1.2.val)
        (rectInput₂ (c.code k) B) K (rectDelta (k+1)) := by
  obtain ⟨a,ha,A₁,hA₁,hin₁⟩ := first_input_energy_le W hs.first_pmf hs.second_pmf hr
  obtain ⟨b,hb,A₂,hA₂,hin₂⟩ := second_input_energy_le W hs.first_pmf hs.second_pmf hr
  obtain ⟨J₁,hJ₁,hbad₁⟩ := badPosition_count_le_deficit W α hs ha
  obtain ⟨J₂,hJ₂,hbad₂⟩ := badPosition_count_le_deficit W α hs hb
  obtain ⟨K,hK,hbudget⟩ := rectangle_divergence_and_deficit_le c r hW hs hg inner
  let p₀ := 1-ε.1
  have h₀ : 0 < p₀ := sub_pos.mpr ε.2.2
  let F₁ := 4*(Fintype.card X₂ : ℝ)+1
  let F₂ := 4*(Fintype.card X₁ : ℝ)+1
  let C₁ := meanConstant A₁ K (J₁*K) F₁ p₀
  let C₂ := meanConstant A₂ K (J₂*K) F₂ p₀
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁,meanConstant,F₁]; positivity
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  filter_upwards [hbudget,selectionParam_eventually,eventually_ge_atTop 2] with k htot hη hlen
  let A := (r k).first
  let B := (r k).second
  let μ := retainedJoint W (c.code k) A B
  let δ := rectDelta (k+1)
  have hn : 3 ≤ k+1 := by omega
  have hd : 0 ≤ δ := (Real.sqrt_nonneg _).trans (sqrt_le_rectDelta hn)
  have hA := (r k).first_nonempty
  have hB := (r k).second_nonempty
  have hμ : IsPMF μ := retainedJoint_isPMF W (c.code k) hA hB
  have hpp : p₀ ≤ rectSuccess W (c.code k) A B := (r k).success_ge
  have hp := h₀.trans_le hpp
  have ht := (congrArg (fun η => rectProductTestBound W (c.code k) A B η) hη).mp (r k).product_bound
  have hD₀ := rectOutputDivergence_nonneg W (c.code k) A B hA hB hW hp
  have hS₀ := rectDeficit_nonneg (W := W) (α := α) (c.code k) hA hB
  have hD : rectOutputDivergence W (c.code k) A B ≤ K*δ :=
    (le_add_of_nonneg_right hS₀).trans htot
  have hS : rectDeficit W α (c.code k) A B ≤ K*δ :=
    (le_add_of_nonneg_left hD₀).trans htot
  have sizeBound {ρ J : ℝ} (hJ : 0 ≤ J)
      (hj : ((badPositions p₁ p₂ (rectInput₁ (c.code k) A) (rectInput₂ (c.code k) B) ρ).card : ℝ) ≤
        J * rectDeficit W α (c.code k) A B) :
      ((badPositions p₁ p₂ (rectInput₁ (c.code k) A) (rectInput₂ (c.code k) B) ρ).card : ℝ) ≤
      (J*K)*δ := by
    rw [mul_assoc]
    exact hj.trans (mul_le_mul_of_nonneg_left hS hJ)
  have hpm₁ := rectInput₁_isPMF (c.code k) A hA
  have hpm₂ := rectInput₂_isPMF (c.code k) B hB
  constructor
  · intro Γ _ f
    let L := fun z : RectangleObservation A B Y (k+1) => f z.1.1
    have hH := entropyRV_nonneg hμ L
    have hbcount := sizeBound hJ₁ (hbad₁ (k+1) _ _ hpm₁ hpm₂)
    have hi := hin₁ (c.code k) A B hA hB Γ f
    have ho := first_output_energy_bound W (c.code k) hn hA hB hW hp ht f
    have hx := mean_combine h₀ hpp hd hH hA₁.le hK (mul_nonneg hJ₁ hK)
      (show 0 ≤ F₁ by dsimp [F₁]; positivity) hD hbcount hi ho
    exact (expect_sq_conditionalCenteredStack hμ L (fun z => (c.code k).enc₁ z.1.1.val)
      (rectInput₁ (c.code k) A)).le.trans
      (hx.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (add_nonneg hd hH)))
  · intro Γ _ f
    let L := fun z : RectangleObservation A B Y (k+1) => f z.1.2
    have hH := entropyRV_nonneg hμ L
    have hbcount := sizeBound hJ₂ (hbad₂ (k+1) _ _ hpm₁ hpm₂)
    have hi := hin₂ (c.code k) A B hA hB Γ f
    have ho := second_output_energy_bound W (c.code k) hn hA hB hW hp ht f
    have hx := mean_combine h₀ hpp hd hH hA₂.le hK (mul_nonneg hJ₂ hK)
      (show 0 ≤ F₂ by dsimp [F₂]; positivity) hD hbcount hi ho
    exact (expect_sq_conditionalCenteredStack hμ L (fun z => (c.code k).enc₂ z.1.2.val)
      (rectInput₂ (c.code k) B)).le.trans
      (hx.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (add_nonneg hd hH)))

end
end DMMAC
