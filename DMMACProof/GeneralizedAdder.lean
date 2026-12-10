import DMMACProof.Model
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The binary-input channels of Section V. -/
namespace DMMAC

open InfoTheory

/-- The numerical value of a binary input. -/
def binaryValue (a : Bool) : ℝ := if a then 1 else 0

/-- The sum of two bits, indexed by the three distinct possible sums. -/
def binarySum : Bool × Bool → Fin 3
  | (false,false) => 0
  | (true,true) => 2
  | _ => 1

theorem binarySum_swap (a b : Bool) : binarySum (a,b) = binarySum (b,a) := by
  cases a <;> cases b <;> rfl

theorem binarySum_value (a b : Bool) :
    (binarySum (a,b)).val = a.toNat + b.toNat := by
  cases a <;> cases b <;> rfl

/-- Equation (gadder_rank). -/
def AdderRowRank {Y : Type*} [Fintype Y] (T : Fin 3 → Y → ℝ) : Prop :=
  Matrix.rank (T : Matrix (Fin 3) Y ℝ) = 3

/-- Full support of one finite marginal. -/
def FullSupport {X : Type*} (p : X → ℝ) : Prop := ∀ x, 0 < p x

variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- Apply the output channel to the integer sum of the two input bits. -/
def adderMAC (T : Fin 3 → Y → ℝ) (hT : IsChannel T) : Channel Bool Bool Y where
  transition x := T (binarySum x)
  stochastic x := hT (binarySum x)

@[simp] theorem adderMAC_transition (T : Fin 3 → Y → ℝ) (hT : IsChannel T)
    (a b : Bool) (y : Y) :
    (adderMAC T hT).transition (a,b) y = T (binarySum (a,b)) y := rfl

end DMMAC
