import DMMACProof.GeneralizedAdder
import DMMACProof.MemorylessMoments

/-! A finite independent-randomness representation of the adder channel. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect

noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]

/-- The coordinates of an independent random table have the desired rows.
Only the coordinate indexed by the sum is read. -/
theorem adder_random_table (T : Fin 3 → Y → ℝ) (hT : IsChannel T) :
    ∃ p : (Fin 3 → Y) → ℝ, IsPMF p ∧
      ∀ x : Bool × Bool, ∀ y,
        (adderMAC T hT).transition x y =
          expect p (fun u => if u (binarySum x) = y then 1 else 0) := by
  classical
  refine ⟨prodPMF T,prodPMF_isPMF hT,?_⟩
  intro x y
  change T (binarySum x) y = _
  unfold expect
  simp_rw [mul_comm _ (prodPMF T _)]
  rw [sum_prodPMF_mul_eval hT (binarySum x) (fun v => if v=y then (1:ℝ) else 0)]
  simp [mul_ite]

/-- Conversely, using independent external randomness through a function of
the sum gives a channel from the three-point sum alphabet. -/
theorem adder_of_random_readout {U : Type*} [Fintype U] (p : U → ℝ) (hp : IsPMF p)
    (f : Fin 3 → U → Y) :
    ∃ T : Fin 3 → Y → ℝ, ∃ hT : IsChannel T, ∀ x : Bool × Bool, ∀ y,
      (adderMAC T hT).transition x y =
        expect p (fun u => if f (binarySum x) u = y then 1 else 0) := by
  classical
  let T (s : Fin 3) := InfoTheory.dist p (f s)
  refine ⟨T,fun s => hp.dist (f s),?_⟩
  intro x y
  change InfoTheory.dist p (f (binarySum x)) y = _
  unfold InfoTheory.dist expect
  apply sum_congr rfl
  intro u _
  by_cases h : f (binarySum x) u = y <;> simp [h]

end
end DMMAC
