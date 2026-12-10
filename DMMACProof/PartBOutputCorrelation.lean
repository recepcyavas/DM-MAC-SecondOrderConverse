import DMMACProof.OutputCorrelationLower
import DMMACProof.OutputCorrelationRates
import DMMACProof.CellGammaVariance

/-! Lemma 6 with a uniform sublinear majorant over the retained codes. -/
namespace DMMAC
open InfoTheory Filter Topology
open Finset hiding expect
open Classical
noncomputable section
universe u

variable {X₁ X₂ : Type*} {Y : Type u} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

set_option maxHeartbeats 1000000 in
/-- Given the divergence scale and the Part A partitions, one majorant works for
all eligible codes and is little-o of the blocklength. -/
theorem output_offDiagonal_covariance_sublinear (source : ScalarHansonWrightMGF.{u})
    {p₀ KD KH KΦ : ℝ} (hp₀ : 0 < p₀) (hKD : 0 ≤ KD) (hKH : 0 ≤ KH) (hKΦ : 0 ≤ KΦ) :
    ∃ f : ℕ → ℝ, Tendsto (fun n => f n / (n:ℝ)) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop,
      ∀ {M₁ M₂ : ℕ} (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
        (A : Finset (Fin M₁)) (B : Finset (Fin M₂)), A.Nonempty → B.Nonempty →
        (∀ x y, 0 < W.transition x y) → p₀ ≤ rectSuccess W c A B →
        rectOutputDivergence W c A B ≤ KD*rectDelta n →
      ∀ (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
        {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ},
        CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P →
        CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S →
        eventMean (retainedJoint W c A B) (retainedSuccess c A B) (fun z =>
          quadFrobSq (outputOffCov W c A B P S (retainedPairTags P S z))) ≤ f n := by
  obtain ⟨a,b,ha,hb,H⟩ := outputCorrelation_finite (X₁ := X₁) (X₂ := X₂) (Y := Y) source
  let d₁ : ℝ := Fintype.card X₁
  let d₂ : ℝ := Fintype.card X₂
  let c₄ := 2*(d₁+d₂)
  have hc₄ : 0 < c₄ := by dsimp [c₄,d₁,d₂]; positivity
  let K := (16+32*(d₁+d₂))*c₄^2 +(16+2*(d₁^2+d₂^2))*(2*c₄)
  have hK : 0 ≤ K := by dsimp [K,d₁,d₂]; positivity
  let A₀ := (2*c₄/a)*(KD+2*KH/p₀)+2*c₄*((Fintype.card Y:ℝ)*c₄*KΦ/p₀)
  let B₀ := 2*Real.sqrt (K/p₀)
  refine ⟨fun n => A₀*(rectBeta n*rectDelta n) +
    B₀*Real.sqrt ((n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n), outputCorrelation_normalized_errors _ _,?_⟩
  have hs := output_variance_rate d₁ d₂ (by dsimp [d₁]; positivity) (by dsimp [d₂]; positivity)
  change ∀ᶠ n : ℕ in atTop, _ ≤ K*((n:ℝ)*(n:ℝ)^(3/4:ℝ)*rectBeta n) at hs
  filter_upwards [hs, rectBeta_tendsto_top.eventually_ge_atTop (max 1 (2*b*a/c₄)),
    eventually_ge_atTop 3] with n hn hβ₀ hN
  intro M₁ M₂ W c A B hA hB hW hp hD P S L₁ L₂ h₁ h₂
  let p := rectSuccess W c A B
  let μ := retainedJoint W c A B
  let β := rectBeta n
  let δ := rectDelta n
  let w := (n:ℝ)^(3/4:ℝ)
  let v := K*((n:ℝ)*w*β)
  let τ := a/(c₄*β)
  have hp' : 0 < p := hp₀.trans_le hp
  have hb₁ : 1 ≤ β := (le_max_left _ _).trans hβ₀
  have hβ : 0 < β := zero_lt_one.trans_le hb₁
  have hcn : 0 < c₄*β := mul_pos hc₄ hβ
  have hτ : 0 < τ := div_pos ha hcn
  have hsmall : b*τ ≤ 1/2 := by
    dsimp [τ]
    rw [← mul_div_assoc,div_le_iff₀ hcn]
    have hmul := (div_le_iff₀ hc₄).1 ((le_max_right _ _).trans hβ₀)
    change 2*b*a ≤ β*c₄ at hmul
    linarith only [hmul]
  have hv (l : P.parts × S.parts) : variance (pairCellLaw W c A B P S l)
      (fun z => outputGamma W c A B P S l z.2) ≤ v :=
    (cellGamma_variance_bound W c A B hA hB P S h₁ h₂ l hβ.le).trans hn
  have hh₁ : entropyRV μ (fun z => cellLabel P z.1.1) ≤ KH*partitionEntropyScale n := by
    unfold entropyRV
    change entropy (InfoTheory.dist μ ((cellLabel P) ∘ fun z => z.1.1)) ≤ _
    rw [dist_comp_eq,firstRetainedMessage_uniform W c A B hB]
    exact h₁.entropy_le
  have hh₂ : entropyRV μ (fun z => cellLabel S z.1.2) ≤ KH*partitionEntropyScale n := by
    unfold entropyRV
    change entropy (InfoTheory.dist μ ((cellLabel S) ∘ fun z => z.1.2)) ≤ _
    rw [dist_comp_eq,secondRetainedMessage_uniform W c A B hA]
    exact h₂.entropy_le
  have hδ : 0 ≤ δ := by dsimp [δ,rectDelta]; positivity
  have hlog₁ : 1 ≤ Real.log (n:ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < n))).2
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast hN))
  have hscale : partitionEntropyScale n ≤ δ := by
    unfold partitionEntropyScale
    calc
      _ ≤ Real.sqrt (n:ℝ) := div_le_self (Real.sqrt_nonneg _)
        (one_le_pow₀ hlog₁)
      _ ≤ δ := sqrt_le_rectDelta hN
  have hH : entropyRV μ (fun z => cellLabel P z.1.1)+entropyRV μ (fun z => cellLabel S z.1.2) ≤
      2*KH*δ := by
    have h := mul_le_mul_of_nonneg_left hscale hKH
    linarith only [hh₁,hh₂,h]
  have hD' : rectOutputDivergence W c A B +
      (entropyRV μ (fun z => cellLabel P z.1.1)+entropyRV μ (fun z => cellLabel S z.1.2))/p ≤
        (KD+2*KH/p₀)*δ := by
    calc
      _ ≤ KD*δ+(2*KH*δ)/p := add_le_add hD (div_le_div_of_nonneg_right hH hp'.le)
      _ ≤ KD*δ+(2*KH*δ)/p₀ :=
        add_le_add le_rfl (div_le_div_of_nonneg_left (show 0 ≤ 2*KH*δ by positivity) hp₀ hp)
      _ = _ := by ring
  have hS : (Fintype.card Y:ℝ)*c₄*(KΦ*δ)/p ≤ (Fintype.card Y:ℝ)*c₄*KΦ*δ/p₀ := by
    rw [show ((Fintype.card Y:ℝ)*c₄*(KΦ*δ)) = ((Fintype.card Y:ℝ)*c₄*KΦ*δ) by ring]
    exact div_le_div_of_nonneg_left (by positivity) hp₀ hp
  have hV : Real.sqrt (v/p) ≤ Real.sqrt (K/p₀)*Real.sqrt ((n:ℝ)*w*β) := by
    calc
      _ ≤ Real.sqrt (v/p₀) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by dsimp [v,w]; positivity) hp₀ hp)
      _ = _ := by rw [show v/p₀ = (K/p₀)*((n:ℝ)*w*β) by dsimp [v]; ring, Real.sqrt_mul (by positivity)]
  refine (H W c hA hB hW hp' hβ P S h₁ h₂ v hv hsmall).trans ?_
  calc
    _ ≤ 2*((KD+2*KH/p₀)*δ)/τ +
        2*(c₄*β*((Fintype.card Y:ℝ)*c₄*KΦ*δ/p₀) +
          Real.sqrt (K/p₀)*Real.sqrt ((n:ℝ)*w*β)) := by gcongr
    _ = _ := by
      dsimp [τ,A₀,B₀,β,δ,w]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring

end
end DMMAC
