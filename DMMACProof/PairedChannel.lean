import DMMACProof.Model

/-! The memoryless channel whose symbols group two successive uses of the
original MAC. -/
namespace DMMAC
open InfoTheory

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

noncomputable def Channel.paired (W : Channel X₁ X₂ Y) :
    Channel (X₁ × X₁) (X₂ × X₂) (Y × Y) where
  transition x := prodDist (W.transition (x.1.1,x.2.1)) (W.transition (x.1.2,x.2.2))
  stochastic x := (W.stochastic (x.1.1,x.2.1)).prodDist (W.stochastic (x.1.2,x.2.2))

@[simp] theorem Channel.paired_transition (W : Channel X₁ X₂ Y)
    (u : X₁ × X₁) (v : X₂ × X₂) (y : Y × Y) :
    W.paired.transition (u,v) y =
      W.transition (u.1,v.1) y.1 * W.transition (u.2,v.2) y.2 := rfl

theorem Channel.paired_pos (W : Channel X₁ X₂ Y) (hW : ∀ x y, 0 < W.transition x y) :
    ∀ x y, 0 < W.paired.transition x y := by
  rintro ⟨u,v⟩ y
  exact mul_pos (hW _ _) (hW _ _)

end DMMAC
