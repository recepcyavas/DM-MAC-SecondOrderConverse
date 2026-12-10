import DMMACProof.AdderObservationMoments
import DMMACProof.CubicSideMoments
import DMMACProof.CubicFourthMoment
import DMMACProof.FiniteSubgaussianVariance

/-! Linear forms in the centered sum readouts have the required second and
fourth moments under the pair of actual input message laws. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect
open Classical

noncomputable section

variable {Y : Type*} [Fintype Y] [Nonempty Y] {n : ℕ}

private theorem expect_prodPMF_coordinate (P : Fin n → Y → ℝ) (hP : ∀ t, IsPMF (P t))
    (t : Fin n) (f : Y → ℝ) :
    expect (prodPMF P) (fun y => f (y t)) = expect (P t) f := by
  unfold expect
  simp_rw [mul_comm _ (prodPMF P _)]
  rw [sum_prodPMF_mul_eval hP t f]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def adderOutputLinear {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (a b w : Fin n → ℝ) (y : Fin n → Y) : ℝ :=
  ∑ t, w t * r.centeredSum (a t) (b t) (y t)

def adderInputLinear {M : Type*} (x : M → Fin n → Bool) (a w : Fin n → ℝ) (m : M) : ℝ :=
  ∑ t, w t * (binaryValue (x m t)-a t)

theorem adderOutputLinear_word_mean {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (x z : Fin n → Bool) (a b w : Fin n → ℝ) :
    expect (W.blockLaw x z) (adderOutputLinear r a b w) =
      adderInputLinear (fun _ : Unit => x) a w () + adderInputLinear (fun _ : Unit => z) b w () := by
  let P := fun t => W.transition (x t,z t)
  change expect (prodPMF P) (fun y => ∑ t, w t*r.centeredSum (a t) (b t) (y t)) = _
  rw [expect_sum]
  have he (i : Fin n) :
      expect (prodPMF P) (fun y => w i*r.centeredSum (a i) (b i) (y i)) =
      w i*((binaryValue (x i)-a i)+(binaryValue (z i)-b i)) := by
    rw [expect_const_mul,expect_prodPMF_coordinate P (fun j => W.stochastic (x j,z j)) i
      (r.centeredSum (a i) (b i))]
    rw [r.centeredSum_mean]
  simp_rw [he,mul_add,sum_add_distrib,adderInputLinear]

theorem adderOutputLinear_word_mgf {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (x z : Fin n → Bool) (a b w : Fin n → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ y, |r.sumReadout y| ≤ C) (τ : ℝ) :
    let μ := W.blockLaw x z
    let G := adderOutputLinear r a b w
    expect μ (fun y => Real.exp (τ*(G y-expect μ G))) ≤
      Real.exp ((C^2*∑ t, (w t)^2)*τ^2/2) := by
  intro μ G
  have h0 := adderOutputLinear_word_mean r x z a b w
  have he (y : Fin n → Y) :
      G y-expect μ G =
        ∑ i, w i*(r.sumReadout (y i)-expect (W.transition (x i,z i)) r.sumReadout) := by
    change adderOutputLinear r a b w y - expect (W.blockLaw x z) (adderOutputLinear r a b w) = _
    rw [h0]
    unfold adderOutputLinear adderInputLinear
    rw [← sum_add_distrib]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [r.sumMean, BinaryAdderReadouts.centeredSum]
    ring
  simp_rw [he]
  have h := product_linear_mgf (fun i => W.stochastic (x i,z i))
    (fun _ => r.sumReadout) hC (fun _ => hg) w τ
  have hf : (@Pi.instFintype (Fin n) (fun _ => Y)
      (fun a b => Classical.propDecidable (a=b)) (Fin.fintype n) (fun _ => inferInstance)) =
        (inferInstance : Fintype (Fin n → Y)) := Subsingleton.elim _ _
  rw [hf] at h
  exact h

variable {M N : Type*} [Fintype M] [Fintype N]

theorem adderOutputLinear_cell_mgf {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    {p : M → ℝ} {q : N → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (x : M → Fin n → Bool) (z : N → Fin n → Bool) (a b w : Fin n → ℝ)
    {C B₁ B₂ : ℝ} (hC : 0 ≤ C) (hg : ∀ y, |r.sumReadout y| ≤ C)
    (hX : ∀ τ : ℝ, expect p (fun m => Real.exp (τ*adderInputLinear x a w m)) ≤ Real.exp (B₁*τ^2))
    (hZ : ∀ τ : ℝ, expect q (fun m => Real.exp (τ*adderInputLinear z b w m)) ≤ Real.exp (B₂*τ^2))
    (τ : ℝ) :
    expect (jointOf (prodDist p q) (fun m => W.blockLaw (x m.1) (z m.2))) (fun y =>
      Real.exp (τ*adderOutputLinear r a b w y.2)) ≤
      Real.exp ((C^2*(∑ t, (w t)^2)/2+B₁+B₂)*τ^2) := by
  apply side_row_mgf hp hq (fun m => W.blockLaw (x m.1) (z m.2))
    (fun m => W.blockLaw_isPMF (x m.1) (z m.2)) _ (adderInputLinear x a w) (adderInputLinear z b w)
    (fun m => adderOutputLinear_word_mean r (x m.1) (z m.2) a b w) _ hX hZ τ
  intro m u
  have h := adderOutputLinear_word_mgf r (x m.1) (z m.2) a b w hC hg u
  convert h using 1 <;> ring

end
end DMMAC
