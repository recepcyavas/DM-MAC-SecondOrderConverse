import DMMACProof.CubicNoiseRows

/-! The three-block form and the sum over the separated triples of times. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {T Y : Type*} [Fintype T] [Fintype Y]

theorem sum_colorBlock (tag : T → Fin 3) (k : Fin 3) (f : T → ℝ) :
    (∑ i : ColorBlock tag k, f i.val) = ∑ i, if tag i=k then f i else 0 := by
  rw [← sum_filter]
  simpa only [Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s := (univ : Finset T)) (p := fun i => tag i=k) f)

theorem sum_separated_colors (tag : T → Fin 3) (f : T → T → T → ℝ) :
    (∑ i : ColorBlock tag 0, ∑ s : ColorBlock tag 1, ∑ t : ColorBlock tag 2, f i.val s.val t.val) =
      ∑ i, ∑ s, ∑ t, f i s t * (if tag i=0 ∧ tag s=1 ∧ tag t=2 then 1 else 0) := by
  let g (i s : T) := ∑ t, if tag t=2 then f i s t else 0
  let h (i : T) := ∑ s, if tag s=1 then g i s else 0
  have ht (i s : T) : (∑ t : ColorBlock tag 2, f i s t.val) = g i s :=
    sum_colorBlock tag 2 (f i s)
  have hs (i : T) : (∑ s : ColorBlock tag 1, ∑ t : ColorBlock tag 2, f i s.val t.val) = h i := by
    simp_rw [ht]
    exact sum_colorBlock tag 1 (g i)
  calc
    _ = ∑ i : ColorBlock tag 0, h i.val := sum_congr rfl (fun i _ => hs i.val)
    _ = ∑ i, if tag i=0 then h i else 0 := sum_colorBlock tag 0 h
    _ = _ := by
      apply sum_congr rfl
      intro i _
      by_cases hi : tag i=0
      · simp only [h,hi,true_and,↓reduceIte]
        apply sum_congr rfl
        intro s _
        by_cases hj : tag s=1
        · simp only [g,hj,true_and,↓reduceIte]
          exact sum_congr rfl fun t _ => by split_ifs <;> simp
        · simp [hj]
      · simp [hi]

/-- Evaluate the same statistic by grouping the outputs into disjoint blocks. -/
def cubicColoredReadout (tag : T → Fin 3) (R f₁ f₂ : T → Y → ℝ)
    (k₁ k₂ : T → T → ℝ) (y : T → Y) : ℝ :=
  cubicReadout
    (fun (i : ColorBlock tag 0) z => R i (z i))
    (fun (i : ColorBlock tag 0) (z : ColorBlock tag 1 → Y) =>
      ∑ s : ColorBlock tag 1, k₁ i s * f₁ s (z s))
    (fun (i : ColorBlock tag 0) (z : ColorBlock tag 2 → Y) =>
      ∑ t : ColorBlock tag 2, k₂ i t * f₂ t (z t))
    (splitThreeWords (threeColorEquiv tag) y)

theorem cubicColoredReadout_eq_triple (tag : T → Fin 3) (R f₁ f₂ : T → Y → ℝ)
    (k₁ k₂ : T → T → ℝ) (y : T → Y) :
    cubicColoredReadout tag R f₁ f₂ k₁ k₂ y =
      ∑ i, ∑ s, ∑ t, R i (y i) * (k₁ i s * f₁ s (y s)) * (k₂ i t * f₂ t (y t)) *
        (if tag i=0 ∧ tag s=1 ∧ tag t=2 then 1 else 0) := by
  calc
    _ = ∑ i : ColorBlock tag 0, ∑ s : ColorBlock tag 1, ∑ t : ColorBlock tag 2,
        R i (y i) * (k₁ i s * f₁ s (y s)) * (k₂ i t * f₂ t (y t)) := by
      change (∑ i : ColorBlock tag 0, R i (y i) *
        (∑ s : ColorBlock tag 1, k₁ i s * f₁ s (y s)) *
        (∑ t : ColorBlock tag 2, k₂ i t * f₂ t (y t))) = _
      simp only [mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_separated_colors tag
      (fun i s t => R i (y i) * (k₁ i s * f₁ s (y s)) * (k₂ i t * f₂ t (y t)))

end
end DMMAC
