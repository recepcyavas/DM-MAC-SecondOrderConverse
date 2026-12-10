import DMMACProof.CubicColoredReadout
import DMMACProof.CubicSideMoments
import DMMACProof.RetainedOutputSupport

/-! The compensated exponential test and its transfer to the successful law. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {T Y : Type*} [Fintype T] [Fintype Y]

def cubicColoredPenalty (tag : T → Fin 3) (f₁ f₂ : T → Y → ℝ)
    (k₁ k₂ : T → T → ℝ) (y : T → Y) : ℝ :=
  ∑ i : ColorBlock tag 0,
    (∑ s : ColorBlock tag 1, k₁ i s*f₁ s (y s))^2 *
    (∑ t : ColorBlock tag 2, k₂ i t*f₂ t (y t))^2

set_option maxHeartbeats 1000000 in
theorem cubicColored_mgf (tag : T → Fin 3) (p : T → Y → ℝ) (hp : ∀ i, IsPMF (p i))
    (F f₁ f₂ : T → Y → ℝ) (k₁ k₂ : T → T → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ i y, |F i y| ≤ c) (τ : ℝ) :
    expect (prodPMF p) (fun y =>
      Real.exp (τ*cubicColoredReadout tag (fun i v => F i v - expect (p i) (F i)) f₁ f₂ k₁ k₂ y -
        (τ^2*c^2/2)*cubicColoredPenalty tag f₁ f₂ k₁ k₂ y)) ≤ 1 := by
  let I := ColorBlock tag 0
  let J := ColorBlock tag 1
  let K := ColorBlock tag 2
  let e := threeColorEquiv tag
  let U (i : I) (y : J → Y) := ∑ s : J, k₁ i s*f₁ s (y s)
  let V (i : I) (y : K → Y) := ∑ t : K, k₂ i t*f₂ t (y t)
  let R (i : I) (y : I → Y) := F i (y i)-expect (p i) (F i)
  let g (y : (I → Y) × (J → Y) × (K → Y)) :=
    Real.exp (τ*cubicReadout R U V y -
      (τ^2*c^2/2)*∑ i, (U i y.2.1)^2*(V i y.2.2)^2)
  change expect (prodPMF p) (fun y => g (splitThreeWords e y)) ≤ 1
  rw [expect_transfer_equiv (splitThreeWords e) _ _ (prodPMF_splitThreeWords e p) g]
  change expect (prodDist (prodPMF (fun i : I => p i))
    (prodDist (prodPMF (fun j : J => p j)) (prodPMF (fun k : K => p k)))) g ≤ 1
  have h := cubic_compensated_product_mgf (p := fun i : I => p i)
    (q := prodPMF (fun j : J => p j)) (r := prodPMF (fun k : K => p k))
    (fun i => hp i) (prodPMF_isPMF (fun j : J => hp j)) (prodPMF_isPMF (fun k : K => hp k))
    (fun (i : I) y => F i y) hc (fun i y => hF i y) U V τ
  have hI : (@Pi.instFintype I (fun _ => Y) (fun a b => Classical.propDecidable (a=b))
      (inferInstance : Fintype I) (fun _ => inferInstance)) =
        (inferInstance : Fintype (I → Y)) := Subsingleton.elim _ _
  rw [hI] at h
  simpa only [g,R] using h

variable [Nonempty Y] {n M₁ M₂ : ℕ} {L : Type*} [Fintype L]

/-- Equation (Xi_upper) for actual retained rectangles, with the anchor
centered at the unconditioned one-letter output law. -/
theorem retained_cubic_DV (W : Channel Bool Bool Y)
    (c : Code Bool Bool Y n M₁ M₂) {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hp : 0 < rectSuccess W c A B)
    (lab : RectangleObservation A B Y n → L) (tag : L → Fin n → Fin 3)
    (F f₁ f₂ : L → Fin n → Y → ℝ) (k₁ k₂ : L → Fin n → Fin n → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ l i y, |F l i y| ≤ C) (τ : ℝ) :
    let p := fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t)
    let Xi := fun l => cubicColoredReadout (tag l)
      (fun i y => F l i y-expect (p i) (F l i)) (f₁ l) (f₂ l) (k₁ l) (k₂ l)
    let μ := retainedJoint W c A B
    eventMean μ (retainedSuccess c A B) (fun z => τ*Xi (lab z) z.2 -
      (τ^2*C^2/2)*cubicColoredPenalty (tag (lab z)) (f₁ (lab z)) (f₂ (lab z))
        (k₁ (lab z)) (k₂ (lab z)) z.2) ≤
      rectOutputDivergence W c A B + entropyRV μ lab / rectSuccess W c A B := by
  intro p Xi μ
  let test (l : L) (y : Fin n → Y) := τ*Xi l y -
    (τ^2*C^2/2)*cubicColoredPenalty (tag l) (f₁ l) (f₂ l) (k₁ l) (k₂ l) y
  apply retained_exp_transfer_supported W c hA hB hp lab test
  have hμ := (retainedJoint_isPMF W c hA hB).dist lab
  rw [expect_prod_fst,← expect_const hμ 1]
  apply expect_mono hμ.nonneg
  intro l
  have hv := cubicColored_mgf (tag l) p
    (fun i => outputLaw_isPMF W (rectInput₁_isPMF c A hA i) (rectInput₂_isPMF c B hB i))
    (F l) (f₁ l) (f₂ l) (k₁ l) (k₂ l) hC (hF l) τ
  have hf : (@Pi.instFintype (Fin n) (fun _ => Y)
      (fun a b => Classical.propDecidable (a=b)) (Fin.fintype n) (fun _ => inferInstance)) =
        (inferInstance : Fintype (Fin n → Y)) := Subsingleton.elim _ _
  rw [hf] at hv
  exact hv

end
end DMMAC
