import DMMACProof.NoiseInteractionDispersion
import DMMACProof.RetainedLetters

/-! Continuity of the one-use variances on the product of the input simplices. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

private abbrev InputPMFs (X₁ X₂ : Type*) := (X₁ → ℝ) × (X₂ → ℝ)

private def productInputSimplex : Set (InputPMFs X₁ X₂) := {z | IsPMF z.1 ∧ IsPMF z.2}

private theorem expect_continuousOn {V T : Type*} [TopologicalSpace V] [Fintype T]
    {S : Set V} (p f : V → T → ℝ) (hp : ∀ a, ContinuousOn (fun z => p z a) S)
    (hf : ∀ a, ContinuousOn (fun z => f z a) S) :
    ContinuousOn (fun z => expect (p z) (f z)) S := by
  unfold expect
  exact continuousOn_finsetSum _ (fun a _ => (hf a).mul (hp a))

theorem infoDensity_continuousOn (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y)
    (z : MACObservation X₁ X₂ Y) (k : Fin 2) :
    ContinuousOn (fun p : InputPMFs X₁ X₂ => infoDensity W p.1 p.2 z k) productInputSimplex := by
  have hP₁ (a : X₁) : Continuous (fun p : InputPMFs X₁ X₂ => p.1 a) :=
    (continuous_apply a).comp continuous_fst
  have hP₂ (b : X₂) : Continuous (fun p : InputPMFs X₁ X₂ => p.2 b) :=
    (continuous_apply b).comp continuous_snd
  have hOut1 : Continuous (fun p : InputPMFs X₁ X₂ => outputGivenSecond W p.1 z.1.2 z.2) := by
    unfold outputGivenSecond outDist
    exact continuous_finsetSum _ (fun a _ => (hP₁ a).mul continuous_const)
  have hOutSum : Continuous (fun p : InputPMFs X₁ X₂ => outputLaw W p.1 p.2 z.2) := by
    simp only [outputLaw_eq_sum]
    exact continuous_finsetSum _ (fun a _ => continuous_finsetSum _ (fun b _ =>
      ((hP₁ a).mul (hP₂ b)).mul continuous_const))
  fin_cases k
  · intro p hp
    have hpos := positive_outputGivenSecond W hW hp.1 z.1.2 z.2
    have hd := (show ContinuousAt (fun _ : InputPMFs X₁ X₂ => W.transition z.1 z.2) p from continuousAt_const).div (hOut1.continuousAt (x := p)) hpos.ne'
    have hl := (Real.continuousAt_log (div_pos (hW z.1 z.2) hpos).ne').comp_of_eq hd rfl
    exact hl.continuousWithinAt
  · intro p hp
    have hpos := positive_outputLaw W hW hp.1 hp.2 z.2
    have hd := (show ContinuousAt (fun _ : InputPMFs X₁ X₂ => W.transition z.1 z.2) p from continuousAt_const).div (hOutSum.continuousAt (x := p)) hpos.ne'
    have hl := (Real.continuousAt_log (div_pos (hW z.1 z.2) hpos).ne').comp_of_eq hd rfl
    exact hl.continuousWithinAt

private theorem covariance_continuousOn {V T : Type*} [TopologicalSpace V] [Fintype T]
    {S : Set V} (w : T → ℝ) (f g : V → T → ℝ)
    (hf : ∀ y, ContinuousOn (fun p => f p y) S)
    (hg : ∀ y, ContinuousOn (fun p => g p y) S) :
    ContinuousOn (fun p => expect w (fun y => f p y * g p y) -
      expect w (f p) * expect w (g p)) S := by
  have hfg := expect_continuousOn (fun _ : V => w) (fun p y => f p y*g p y)
    (fun _ => continuousOn_const) (fun y => (hf y).mul (hg y))
  have hF := expect_continuousOn (fun _ : V => w) f (fun _ => continuousOn_const) hf
  have hG := expect_continuousOn (fun _ : V => w) g (fun _ => continuousOn_const) hg
  exact hfg.sub (hF.mul hG)

theorem noiseDispersion_continuousOn (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y)
    (i j : Fin 2) :
    ContinuousOn (fun p : InputPMFs X₁ X₂ =>
      noiseDispersion W p.1 p.2 (infoDensity W p.1 p.2) i j) productInputSimplex := by
  let w (p : InputPMFs X₁ X₂) := prodDist p.1 p.2
  let f (p : InputPMFs X₁ X₂) (a : X₁ × X₂) :=
    finiteCovariance (W.transition a) (fun y => infoDensity W p.1 p.2 (a,y)) i j
  have hw (a : X₁ × X₂) : ContinuousOn (fun p => w p a) productInputSimplex :=
    (((continuous_apply a.1).comp continuous_fst).mul
      ((continuous_apply a.2).comp continuous_snd)).continuousOn
  have hf (a : X₁ × X₂) : ContinuousOn (fun p => f p a) productInputSimplex := by
    dsimp only [f,finiteCovariance,Matrix.of_apply]
    exact covariance_continuousOn (W.transition a)
      (fun (p : InputPMFs X₁ X₂) y => infoDensity W p.1 p.2 (a,y) i)
      (fun (p : InputPMFs X₁ X₂) y => infoDensity W p.1 p.2 (a,y) j)
      (fun y => infoDensity_continuousOn W hW (a,y) i)
      (fun y => infoDensity_continuousOn W hW (a,y) j)
  change ContinuousOn (fun p => expect (w p) (f p)) productInputSimplex
  exact expect_continuousOn w f hw hf

set_option maxHeartbeats 900000 in
theorem interactionDispersion_continuousOn (W : Channel X₁ X₂ Y)
    (hW : ∀ x y, 0 < W.transition x y) (i j : Fin 2) :
    ContinuousOn (fun p : InputPMFs X₁ X₂ =>
      interactionDispersion W p.1 p.2 (infoDensity W p.1 p.2) i j) productInputSimplex := by
  have hJoint (x : MACObservation X₁ X₂ Y) :
      ContinuousOn (fun p : InputPMFs X₁ X₂ => macJoint p.1 p.2 W.transition x) productInputSimplex := by
    exact ((((continuous_apply x.1.1).comp continuous_fst).mul
      ((continuous_apply x.1.2).comp continuous_snd)).mul continuous_const).continuousOn
  have hRes (a : X₁ × X₂) (k : Fin 2) :
      ContinuousOn (fun p : InputPMFs X₁ X₂ =>
        interactionResidual W p.1 p.2 (infoDensity W p.1 p.2) a k) productInputSimplex := by
    unfold interactionResidual meanGivenFirst meanGivenSecond
    have h₁ := expect_continuousOn (S := productInputSimplex)
      (fun _ : InputPMFs X₁ X₂ => W.transition a) (fun p y => infoDensity W p.1 p.2 (a,y) k)
      (fun _ => continuousOn_const) (fun y => infoDensity_continuousOn W hW (a,y) k)
    apply ContinuousOn.add
    · apply ContinuousOn.sub
      · apply ContinuousOn.sub h₁
        exact expect_continuousOn _ _ (fun b => (continuous_apply b).comp continuous_snd |>.continuousOn)
          (fun b => expect_continuousOn _ _ (fun _ => continuousOn_const)
            (fun y => infoDensity_continuousOn W hW ((a.1,b),y) k))
      · exact expect_continuousOn _ _ (fun b => (continuous_apply b).comp continuous_fst |>.continuousOn)
          (fun b => expect_continuousOn _ _ (fun _ => continuousOn_const)
            (fun y => infoDensity_continuousOn W hW ((b,a.2),y) k))
    · exact expect_continuousOn _ _ hJoint (fun x => infoDensity_continuousOn W hW x k)
  unfold interactionDispersion
  simp only [Matrix.of_apply]
  refine expect_continuousOn _ _ (fun a => ?_) (fun a => (hRes a i).mul (hRes a j))
  exact (((continuous_apply a.1).comp continuous_fst).mul
    ((continuous_apply a.2).comp continuous_snd)).continuousOn

end
end DMMAC
