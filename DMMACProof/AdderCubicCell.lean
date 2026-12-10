import DMMACProof.AdderObservationMoments
import DMMACProof.BinaryCellMoments
import DMMACProof.AdderCorrelationAlgebra
import DMMACProof.CubicColoredReadout

/-! The arrays of the three-position test on one pair of retained subcodes. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

def adderCellProb₁ (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (t : Fin n) : ℝ :=
  cellInput₁ c J t true

def adderCellProb₂ (c : Code Bool Bool Y n M₁ M₂) (K : Finset B) (t : Fin n) : ℝ :=
  cellInput₂ c K t true

def adderCellRows₁ (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) :
    Matrix (Fin n) (Fin n) ℝ :=
  binaryCellOffDiag J (fun m => c.enc₁ m.val)

def adderCellRows₂ (c : Code Bool Bool Y n M₁ M₂) (K : Finset B) :
    Matrix (Fin n) (Fin n) ℝ :=
  binaryCellOffDiag K (fun m => c.enc₂ m.val)

def adderCellDeviation (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (t : Fin n) : ℝ := adderCellProb₂ c K t-adderCellProb₁ c J t

def adderCellOffset (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (t : Fin n) : ℝ :=
  (adderCellProb₁ c J t-rectInput₁ c A t true)*(rectInput₂ c B t true-adderCellProb₁ c J t)

def adderCellRowEnergy (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B) : ℝ :=
  adderRowProductEnergy (adderCellRows₁ c J) (adderCellRows₂ c K)

def adderCellPairSquares (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B) : ℝ :=
  adderPairProductSquares (adderCellRows₁ c J) (adderCellRows₂ c K)

def adderCellOffsetEnergy (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B) : ℝ :=
  ∑ i, (adderCellDeviation c J K i)^2*adderRowSquare (adderCellRows₁ c J) i

def adderCellAnchorRaw {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (t : Fin n) (y : Y) : ℝ :=
  r.productReadout y-adderCellProb₁ c J t*r.sumReadout y

def adderCellSideReadout {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B) (t : Fin n) (y : Y) : ℝ :=
  r.centeredSum (adderCellProb₁ c J t) (adderCellProb₂ c K t) y

def adderCellCubic {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (tag : Fin n → Fin 3) (y : Fin n → Y) : ℝ :=
  cubicColoredReadout tag
    (fun t z => adderCellAnchorRaw r c J t z -
       expect (outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)) (adderCellAnchorRaw r c J t))
    (adderCellSideReadout r c J K) (adderCellSideReadout r c J K)
    (adderCellRows₁ c J) (adderCellRows₂ c K) y

end
end DMMAC
