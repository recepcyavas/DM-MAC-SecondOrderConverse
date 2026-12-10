import DMMACProof.InputCorrelationFinite
import DMMACProof.PartBOutputCorrelation

/-! Lemma 8, with the two unconditional input energies bounded together. -/
namespace DMMAC
open InfoTheory Filter Topology
open Finset hiding expect
open Classical
noncomputable section
universe u

variable {X₁ X₂ : Type*} {Y : Type u} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

set_option maxHeartbeats 1200000 in
/-- One radius is fixed by the two-use inverse. For each bound on the number of
positions outside its half-radius, the two off-diagonal input energies have
a common sublinear majorant. -/
theorem input_offDiagonal_covariance_sublinear (source : ScalarHansonWrightMGF.{u}) (W : Channel X₁ X₂ Y)
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (hp₁ : IsPMF p₁) (hp₂ : IsPMF p₂)
    (hRank : outputRankCondition W p₁ p₂) (hTwo : twoUseCondition W p₁ p₂)
    (hW : ∀ x y, 0 < W.transition x y)
    {p₀ KD KH KΦ : ℝ} (hp₀ : 0 < p₀) (hKD : 0 ≤ KD) (hKH : 0 ≤ KH) (hKΦ : 0 ≤ KΦ) :
    ∃ r > 0, ∀ KB : ℝ, 0 ≤ KB →
    ∃ f : ℕ → ℝ, Tendsto (fun n => f n/(n:ℝ)) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop,
      ∀ {M₁ M₂ : ℕ} (c : Code X₁ X₂ Y n M₁ M₂)
        (A : Finset (Fin M₁)) (B : Finset (Fin M₂)), A.Nonempty → B.Nonempty →
        p₀ ≤ rectSuccess W c A B → rectProductTestBound W c A B (rectEta n) →
        rectOutputDivergence W c A B ≤ KD*rectDelta n →
        ((badPositions p₁ p₂ (rectInput₁ c A) (rectInput₂ c B) (r/2)).card:ℝ) ≤ KB*rectDelta n →
      ∀ (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
        {L₁ : A → Fin 2 → ℝ} {L₂ : B → Fin 2 → ℝ},
        CodebookPartitionBounds n (fun i : A => c.enc₁ i.val) (rectInput₁ c A) L₁ KH KΦ P →
        CodebookPartitionBounds n (fun j : B => c.enc₂ j.val) (rectInput₂ c B) L₂ KH KΦ S →
        let μ := retainedJoint W c A B
        (expect μ (fun z => cellInputEnergy (P.part z.1.1) (fun i => c.enc₁ i.val) (rectInput₁ c A))) +
          (expect μ (fun z => cellInputEnergy (S.part z.1.2) (fun j => c.enc₂ j.val) (rectInput₂ c B))) ≤ f n := by
  obtain ⟨r,hr,b,hb,H⟩ := inputCorrelation_finite W hp₁ hp₂ hRank hTwo
  obtain ⟨F,hF,Fb⟩ := output_offDiagonal_covariance_sublinear (X₁ := X₁) (X₂ := X₂) (Y := Y) source hp₀ hKD hKH hKΦ
  refine ⟨r,hr,?_⟩
  intro KB hKB
  let C := 8*(KB+(4/r^2)*(2*KΦ/p₀))+16/p₀
  have hC : Tendsto (fun n : ℕ => C*(rectBeta n*rectDelta n)/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul,add_zero] using outputCorrelation_normalized_errors C 0
  refine ⟨fun n => b*F n+C*(rectBeta n*rectDelta n),?_,?_⟩
  · simpa only [add_div,mul_div_assoc,mul_zero,zero_add] using (hF.const_mul b).add hC
  filter_upwards [Fb,rectBeta_tendsto_top.eventually_ge_atTop (1:ℝ),eventually_ge_atTop 1] with n hFen hβn hn
  intro M₁ M₂ c A B hA hB hp ht hD hbad P S L₁ L₂ h₁ h₂
  have hp' : 0 < rectSuccess W c A B := hp₀.trans_le hp
  have hβ : 0 < rectBeta n := zero_lt_one.trans_le hβn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hU : 0 < 2*rectBeta n*(n:ℝ) := by positivity
  have h := H c A B hA hB hp' hU ht P S h₁ h₂
  have hm := hFen W c A B hA hB hW hp hD P S h₁ h₂
  have hδ : 0 ≤ rectDelta n := by unfold rectDelta; positivity
  have hratio : 2*KΦ*rectDelta n/rectSuccess W c A B ≤ 2*KΦ*rectDelta n/p₀ :=
    div_le_div_of_nonneg_left (by positivity) hp₀ hp
  have hratio' : 16*rectBeta n*rectDelta n/rectSuccess W c A B ≤
      16*rectBeta n*rectDelta n/p₀ := div_le_div_of_nonneg_left (by positivity) hp₀ hp
  refine h.trans ?_
  calc
    _ ≤ b*F n+8*rectBeta n*(KB*rectDelta n+(4/r^2)*(2*KΦ*rectDelta n/p₀))+
        16*rectBeta n*rectDelta n/p₀ := by gcongr
    _ = _ := by dsimp [C]; ring

end
end DMMAC
