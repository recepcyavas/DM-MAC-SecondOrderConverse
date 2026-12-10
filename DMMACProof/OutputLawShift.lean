import DMMACProof.ConverseChannel
import DMMACProof.PartitionCodeword

/-! Effect of changing both input marginals of a finite MAC on its output distribution. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section

private theorem row_pairing_sq {I : Type*} [Fintype I] (u a : I → ℝ)
    (h : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    (∑ i, u i * a i)^2 ≤ (Fintype.card I : ℝ)*(∑ i, (u i)^2) := by
  have h' : ∑ i, (a i)^2 ≤ (Fintype.card I : ℝ) := by
    calc _ ≤ ∑ _i : I, (1:ℝ) := sum_le_sum fun i _ => by nlinarith [(h i).1,(h i).2,mul_nonneg (h i).1 (sub_nonneg.mpr (h i).2)]
         _ = _ := by simp
  have hcs := sum_mul_sq_le_sq_mul_sq univ u a
  rw [mul_comm (Fintype.card I : ℝ)]
  exact hcs.trans (mul_le_mul_of_nonneg_left h' (sum_nonneg fun i _ => sq_nonneg _))

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]

/-- A constant depending only on alphabet sizes, valid up to the boundary of the input simplices. -/
theorem outputLaw_pair_shift (W : Channel X₁ X₂ Y) {p p' : X₁ → ℝ} {q q' : X₂ → ℝ}
    (hp : IsPMF p) (hq' : IsPMF q') :
    (∑ y, (outputLaw W p' q' y - outputLaw W p q y)^2) ≤
      2*(Fintype.card Y : ℝ)*((Fintype.card X₁:ℝ)*(∑ a, (p' a-p a)^2) +
        (Fintype.card X₂:ℝ)*(∑ b, (q' b-q b)^2)) := by
  let U (y : Y) := ∑ a, (p' a-p a)*outputGivenFirst W q' a y
  let V (y : Y) := ∑ b, (q' b-q b)*outputGivenSecond W p b y
  have split (y : Y) : outputLaw W p' q' y - outputLaw W p q y = U y+V y := by
    dsimp only [U,V]
    simp_rw [sub_mul]
    rw [sum_sub_distrib,sum_sub_distrib,first_rows_average,first_rows_average,
      second_rows_average,second_rows_average]
    ring
  have hu (y : Y) := row_pairing_sq (fun a => p' a-p a) (fun a => outputGivenFirst W q' a y)
    (fun a => ⟨(outputGivenFirst_isChannel W hq' a).nonneg y,(outputGivenFirst_isChannel W hq' a).le_one y⟩)
  have hv (y : Y) := row_pairing_sq (fun b => q' b-q b) (fun b => outputGivenSecond W p b y)
    (fun b => ⟨(outputGivenSecond_isChannel W hp b).nonneg y,(outputGivenSecond_isChannel W hp b).le_one y⟩)
  let C := (Fintype.card X₁:ℝ)*(∑ a, (p' a-p a)^2)+(Fintype.card X₂:ℝ)*(∑ b, (q' b-q b)^2)
  calc _ ≤ ∑ _y : Y, 2*C := by
          apply sum_le_sum
          intro y _
          rw [split]
          have h1 : (U y)^2 ≤ _ := hu y
          have h2 : (V y)^2 ≤ _ := hv y
          dsimp only [C]
          nlinarith only [h1,h2,sq_nonneg (U y - V y)]
       _ = _ := by simp [C,nsmul_eq_mul]; ring

end
end DMMAC
