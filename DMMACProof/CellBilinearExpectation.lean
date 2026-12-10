import DMMACProof.CellBilinearMoments
import DMMACProof.ConditionalCharacteristic

/-! Transport finite moments from ambient cells to their positive-support types. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section
variable {M N : Type*} [Fintype M] [Fintype N]

theorem expect_cell_subtypes (J : Finset M) (K : Finset N) (f : M × N → ℝ) :
    expect (prodDist (uniformPMF J) (uniformPMF K)) (fun z : J × K => f (z.1.val,z.2.val)) =
      expect (prodDist (cellUniform J) (cellUniform K)) f := by
  rw [expect_prod_fst,expect_prod_fst]
  change expect (uniformPMF J) (fun m => expect (uniformPMF K) (fun j => f (m.val,j.val))) = _
  have hi (m : M) : expect (uniformPMF K) (fun j => f (m,j.val)) =
      expect (cellUniform K) (fun j => f (m,j)) :=
    (expect_uniform_cell_subtype K (fun j => f (m,j))).trans
      (expect_cellUniform K (fun j => f (m,j))).symm
  let g (m : M) := expect (cellUniform K) (fun j => f (m,j))
  calc
    _ = expect (uniformPMF J) (fun m => g m.val) :=
      congrArg (expect (uniformPMF J)) (funext fun m => hi m.val)
    _ = _ := (expect_uniform_cell_subtype J g).trans (expect_cellUniform J g).symm

private theorem re_expectComplex {T : Type*} [Fintype T] (p : T → ℝ) (g : T → ℂ) :
    (expectComplex p g).re = expect p (fun t => (g t).re) := by
  unfold expectComplex expect
  simp [Complex.re_sum,Complex.mul_re,mul_comm]

private theorem im_expectComplex {T : Type*} [Fintype T] (p : T → ℝ) (g : T → ℂ) :
    (expectComplex p g).im = expect p (fun t => (g t).im) := by
  unfold expectComplex expect
  simp [Complex.im_sum,Complex.mul_im,mul_comm]

theorem expectComplex_cell_subtypes (J : Finset M) (K : Finset N) (f : M × N → ℂ) :
    expectComplex (prodDist (uniformPMF J) (uniformPMF K)) (fun z : J × K => f (z.1.val,z.2.val)) =
      expectComplex (prodDist (cellUniform J) (cellUniform K)) f := by
  apply Complex.ext
  · simp only [re_expectComplex]
    exact expect_cell_subtypes J K (fun z => (f z).re)
  · simp only [im_expectComplex]
    exact expect_cell_subtypes J K (fun z => (f z).im)

end
end DMMAC
