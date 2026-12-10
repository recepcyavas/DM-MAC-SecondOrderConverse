import DMMACProof.Achievability
import InfoTheoryLib.MarkovChain.CondIndep

/-! A sufficient condition for a strictly positive posterior information gap. -/

namespace DMMAC

open InfoTheory

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- A nonzero two-by-two minor of a fixed-output transition matrix forces
positive conditional mutual information under positive product input laws. -/
theorem positiveGap_of_channel_minor (W : Channel X₁ X₂ Y)
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (h₁ : IsPMF p₁) (h₂ : IsPMF p₂)
    (hp₁ : ∀ a, 0 < p₁ a) (hp₂ : ∀ b, 0 < p₂ b)
    (hW : ∀ x y, 0 < W.transition x y)
    (a a' : X₁) (b b' : X₂) (y : Y)
    (hminor : W.transition (a,b) y * W.transition (a',b') y ≠
      W.transition (a,b') y * W.transition (a',b) y) :
    positiveGap W p₁ p₂ := by
  let μ := macJoint p₁ p₂ W.transition
  let X : (X₁ × X₂) × Y → X₁ := fun z => z.1.1
  let Z : (X₁ × X₂) × Y → X₂ := fun z => z.1.2
  have hμ : IsPMF μ := macJoint_isPMF h₁ h₂ W.stochastic
  have hnn := condMutualInfo_nonneg hμ X Z Prod.snd
  change 0 < condMutualInfo μ X Z Prod.snd
  by_contra! h
  have hind := (condMutualInfo_eq_zero_iff hμ X Z Prod.snd).mp (le_antisymm h hnn)
  obtain ⟨A,B,hAB⟩ := (condIndep_iff_factorization hμ X Prod.snd Z).mp hind
  have hy : 0 < dist μ Prod.snd y :=
    dist_pos (ω := ((a,b),y)) hμ Prod.snd (mul_pos (mul_pos (hp₁ a) (hp₂ b)) (hW (a,b) y))
  have hfactor (s : X₁) (t : X₂) : μ ((s,t),y) = A s y * B y t := by
    let f : ((X₁ × X₂) × Y) → X₁ × Y × X₂ := fun z => (z.1.1,z.2,z.1.2)
    have hf : Function.Injective f := by
      rintro ⟨⟨s,t⟩,v⟩ ⟨⟨s',t'⟩,v'⟩ e
      simp only [f,Prod.mk.injEq] at e ⊢
      exact ⟨⟨e.1,e.2.2⟩,e.2.1⟩
    have he : dist μ (pair X (pair Prod.snd Z)) (s,y,t) = μ ((s,t),y) :=
      (dist_eq_of_injective μ f hf (U := id) (fun _ => rfl) ((s,t),y)).trans
        (congrFun (dist_id μ) ((s,t),y))
    rw [← he]
    exact hAB s y t hy
  have hdet : μ ((a,b),y) * μ ((a',b'),y) = μ ((a,b'),y) * μ ((a',b),y) := by
    simp only [hfactor]
    ring
  change (p₁ a*p₂ b*W.transition (a,b) y)*(p₁ a'*p₂ b'*W.transition (a',b') y) =
    (p₁ a*p₂ b'*W.transition (a,b') y)*(p₁ a'*p₂ b*W.transition (a',b) y) at hdet
  have hprod := mul_pos (mul_pos (mul_pos (hp₁ a) (hp₁ a')) (hp₂ b)) (hp₂ b')
  apply hminor
  apply mul_left_cancel₀ hprod.ne'
  linear_combination hdet

end DMMAC
