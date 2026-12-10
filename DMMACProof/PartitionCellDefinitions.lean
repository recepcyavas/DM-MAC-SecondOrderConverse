module
public import Mathlib

/-! Uniform conditional means and the entropy of finite partitions. -/
@[expose] public noncomputable section
namespace DMMAC

open Finset
open scoped BigOperators

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cellWeight (C D : Finset Ω) : ℝ := (D.card : ℝ) / C.card

def cellAvg (C : Finset Ω) (f : Ω → ℝ) : ℝ := (∑ x ∈ C, f x) / C.card

def cellMean (C : Finset Ω) (A : Ω → E) : E := (C.card : ℝ)⁻¹ • ∑ x ∈ C, A x

variable [DecidableEq Ω]

def partAvg {C : Finset Ω} (P : Finpartition C) (f : Finset Ω → ℝ) : ℝ :=
  ∑ D ∈ P.parts, cellWeight C D * f D

def partPhi {C : Finset Ω} (P : Finpartition C) (A : Ω → E) : ℝ :=
  partAvg P fun D => ‖cellMean D A‖^2

def partEntropy {C : Finset Ω} (P : Finpartition C) : ℝ :=
  partAvg P fun D => Real.log ((C.card : ℝ) / D.card)

end DMMAC
