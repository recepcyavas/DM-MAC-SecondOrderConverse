import DMMACProof.PartitionCodeword
import DMMACProof.MemorylessMoments

/-! The exact decomposition (104)–(108) before estimating its terms. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]

private def bilinearSum (H : X₁ → X₂ → ℝ) (p : X₁ → ℝ) (q : X₂ → ℝ) :=
  ∑ a, ∑ b, p a * H a b * q b

/-- Expand the selected entry of the channel-mean table into two linear terms,
a constant and an interaction of the two centered indicators. -/
theorem table_split (H : X₁ → X₂ → ℝ) (p : X₁ → ℝ) (q : X₂ → ℝ) (a : X₁) (b : X₂) :
    let z₁ := fun x : X₁ => (if a = x then (1:ℝ) else 0)-p x
    let z₂ := fun x : X₂ => (if b = x then (1:ℝ) else 0)-q x
    H a b = bilinearSum H z₁ z₂ + bilinearSum H z₁ q +
      bilinearSum H p z₂ + bilinearSum H p q := by
  intro z₁ z₂
  have h (a' : X₁) (b' : X₂) :
      (if a = a' then (1:ℝ) else 0) * H a' b' * (if b = b' then 1 else 0) =
        z₁ a' * H a' b' * z₂ b' + z₁ a' * H a' b' * q b' +
        p a' * H a' b' * z₂ b' + p a' * H a' b' * q b' := by
    dsimp [z₁,z₂]
    ring
  have he : (∑ a', ∑ b', (if a = a' then (1:ℝ) else 0)*H a' b'*(if b = b' then 1 else 0)) =
      H a b := by simp [ite_mul,mul_ite]
  rw [← he]
  simp_rw [h,sum_add_distrib,bilinearSum]

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-- Unnormalized form of (108), with the terms still separated by position. -/
theorem information_sum_split (density : Fin n → X₁ → X₂ → Y → ℝ)
    (R : X₁ × X₂ → Y → ℝ) (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) (y : Fin n → Y)
    (p₁ : Fin n → X₁ → ℝ) (p₂ : Fin n → X₂ → ℝ) :
    let H := fun t a b => expect (R (a,b)) (density t a b)
    let Z₁ := centeredIndicatorStack id p₁ x₁
    let Z₂ := centeredIndicatorStack id p₂ x₂
    (∑ t, density t (x₁ t) (x₂ t) (y t)) =
      (∑ t, bilinearSum (H t) (fun a => Z₁ (t,a)) (fun b => Z₂ (t,b))) +
      (∑ t, (density t (x₁ t) (x₂ t) (y t) - H t (x₁ t) (x₂ t))) +
      (∑ t, bilinearSum (H t) (fun a => Z₁ (t,a)) (p₂ t)) +
      (∑ t, bilinearSum (H t) (p₁ t) (fun b => Z₂ (t,b))) +
      (∑ t, bilinearSum (H t) (p₁ t) (p₂ t)) := by
  intro H Z₁ Z₂
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  have h := table_split (H t) (p₁ t) (p₂ t) (x₁ t) (x₂ t)
  change H t (x₁ t) (x₂ t) =
    bilinearSum (H t) (fun a => Z₁ (t,a)) (fun b => Z₂ (t,b)) +
    bilinearSum (H t) (fun a => Z₁ (t,a)) (p₂ t) +
    bilinearSum (H t) (p₁ t) (fun b => Z₂ (t,b)) +
    bilinearSum (H t) (p₁ t) (p₂ t) at h
  linarith only [h]

end
end DMMAC
