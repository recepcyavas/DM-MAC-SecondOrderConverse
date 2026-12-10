import DMMACProof.SmoothedDensityComparison
import DMMACProof.SmoothedCodebookPartitions
import DMMACProof.PartCReference
import DMMACProof.CellBadPositions

/-! One-letter arrays on the retained rectangle and the good-position mask. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
variable (W : Channel X₁ X₂ Y) {s₁ : X₁ → ℝ} {s₂ : X₂ → ℝ}

/-- A constant bound and a quantitative approximation to the optimizer on
the same neighborhood. -/
theorem smoothInfoDensity_near_optimizer
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) :
    ∃ ρ L C : ℝ, 0 < ρ ∧ 0 ≤ L ∧ 0 ≤ C ∧ ∀ {n : ℕ}, 0 < n →
      ∀ {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}, IsPMF p₁ → IsPMF p₂ →
        pmfL2Distance p₁ s₁+pmfL2Distance p₂ s₂ ≤ ρ →
        ∀ z i,
          |smoothInfoDensity W n p₁ s₁ p₂ s₂ z i-infoDensity W s₁ s₂ z i| ≤
            L*(pmfL2Distance p₁ s₁+pmfL2Distance p₂ s₂) ∧
          |smoothInfoDensity W n p₁ s₁ p₂ s₂ z i| ≤ C := by
  obtain ⟨ρ,L,hρ,hL,hLip⟩ := smoothInfoDensity_near_lipschitz W hs₁ hs₂ hf₁ hf₂
  let C₀ := ∑ z : (X₁ × X₂) × Y, ∑ i : Fin 2, |infoDensity W s₁ s₂ z i|
  have hc : 0 ≤ C₀ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨ρ,L,L*ρ+C₀,hρ,hL,add_nonneg (mul_nonneg hL hρ.le) hc,?_⟩
  intro n hn p₁ p₂ hp₁ hp₂ hd z i
  have hs : pmfL2Distance s₁ s₁ + pmfL2Distance s₂ s₂ ≤ ρ := by simp [pmfL2Distance,hρ.le]
  have h := hLip hn hp₁ hp₂ hs₁ hs₂ hd hs z i
  rw [smoothInfoDensity_at_optimizer W] at h
  refine ⟨h,?_⟩
  have ha : |infoDensity W s₁ s₂ z i| ≤ C₀ :=
    (single_le_sum (fun k _ => abs_nonneg (infoDensity W s₁ s₂ z k)) (mem_univ i)).trans
      (single_le_sum (f := fun w => ∑ k : Fin 2, |infoDensity W s₁ s₂ w k|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ z))
  calc
    _ = |(smoothInfoDensity W n p₁ s₁ p₂ s₂ z i-infoDensity W s₁ s₂ z i)+
          infoDensity W s₁ s₂ z i| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (h.trans (mul_le_mul_of_nonneg_left hd hL)) ha)

/-- Arbitrarily small uniform approximation on a sufficiently small radius,
with a radius valid at every positive blocklength. -/
theorem smoothInfoDensity_approx_optimizer
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {n : ℕ}, 0 < n →
      ∀ {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ}, IsPMF p₁ → IsPMF p₂ →
        pmfL2Distance p₁ s₁+pmfL2Distance p₂ s₂ ≤ ρ →
        ∀ z i, |smoothInfoDensity W n p₁ s₁ p₂ s₂ z i-infoDensity W s₁ s₂ z i| ≤ η := by
  obtain ⟨ρ,L,_,hρ,hL,_,hnear⟩ := smoothInfoDensity_near_optimizer W hs₁ hs₂ hf₁ hf₂
  have hL' : 0 < L+1 := by linarith
  refine ⟨min ρ (η/(L+1)),lt_min hρ (div_pos hη hL'),?_⟩
  intro n hn p₁ p₂ hp₁ hp₂ hd z i
  have h := (hnear hn hp₁ hp₂ (hd.trans (min_le_left ..)) z i).1
  calc
    _ ≤ _ := h
    _ ≤ L*(η/(L+1)) := mul_le_mul_of_nonneg_left (hd.trans (min_le_right ..)) hL
    _ ≤ _ := by rw [← mul_div_assoc,div_le_iff₀ hL']; nlinarith only [hη]

variable {n M₁ M₂ : ℕ} (c : Code X₁ X₂ Y n M₁ M₂)
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

/-- The retained-reference array on an arbitrary one-letter input-output
triple. -/
def smoothedRectLetterDensity (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) (t : Fin n) (z : (X₁ × X₂) × Y) (i : Fin 2) : ℝ :=
  smoothInfoDensity W n (rectInput₁ c A t) s₁ (rectInput₂ c B t) s₂ z i

/-- Set the full retained-reference table to zero outside the near-optimizer
positions. The mask depends only on the retained marginals. -/
def maskedSmoothedRectLetterDensity (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) (ρ : ℝ)
    (t : Fin n) (z : (X₁ × X₂) × Y) (i : Fin 2) : ℝ :=
  if t ∈ badPositions s₁ s₂ (rectInput₁ c A) (rectInput₂ c B) ρ then 0
  else smoothedRectLetterDensity W c A B s₁ s₂ t z i

theorem smoothedRectDensity_eq_letter (t : Fin n) (z : RectangleObservation A B Y n) (i : Fin 2) :
    smoothedRectDensity W c A B s₁ s₂ t z i =
      smoothedRectLetterDensity W c A B s₁ s₂ t
        ((c.enc₁ z.1.1.val t,c.enc₂ z.1.2.val t),z.2 t) i := rfl

theorem smoothedRectLetterDensity_mask_bounds
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) :
    ∃ ρ C D : ℝ, 0 < ρ ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ {n M₁ M₂ : ℕ} (c : Code X₁ X₂ Y n M₁ M₂) (hn : 3 ≤ n)
        {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}, A.Nonempty → B.Nonempty →
        ∀ r ≤ ρ, ∀ t z i,
          |maskedSmoothedRectLetterDensity W c A B s₁ s₂ r t z i| ≤ C ∧
          |smoothedRectLetterDensity W c A B s₁ s₂ t z i -
            maskedSmoothedRectLetterDensity W c A B s₁ s₂ r t z i| ≤
            if t ∈ badPositions s₁ s₂ (rectInput₁ c A) (rectInput₂ c B) r then D*Real.log n else 0 := by
  obtain ⟨ρ,_,C,hρ,_,hC,hnear⟩ := smoothInfoDensity_near_optimizer W hs₁ hs₂ hf₁ hf₂
  obtain ⟨D,hD,hbound⟩ := uniform_smoothInfoDensity_log_bound W hs₁ hs₂ hf₁ hf₂
  refine ⟨ρ,C,D,hρ,hC,hD,?_⟩
  intro n M₁ M₂ c hn A B hA hB r hr t z i
  have hp₁ := rectInput₁_isPMF c A hA t
  have hp₂ := rectInput₂_isPMF c B hB t
  let Bad := badPositions s₁ s₂ (rectInput₁ c A) (rectInput₂ c B) r
  by_cases ht : t ∈ Bad
  · simpa [maskedSmoothedRectLetterDensity,Bad,ht,smoothedRectLetterDensity,hC] using hbound hn hp₁ hp₂ z i
  · have hd : pmfL2Distance (rectInput₁ c A t) s₁+pmfL2Distance (rectInput₂ c B t) s₂ ≤ r := by
      apply le_of_not_gt
      intro h
      exact ht (mem_filter.mpr ⟨mem_univ t,h⟩)
    have h := (hnear (by omega : 0 < n) hp₁ hp₂ (hd.trans hr) z i).2
    simpa [maskedSmoothedRectLetterDensity,Bad,ht,smoothedRectLetterDensity] using h

private theorem sum_sq_cell_marginal_shift {M X : Type*} [Fintype X]
    (J : Finset M) (hJ : J.Nonempty) (x : M → Fin n → X) (p : Fin n → X → ℝ) :
    (∑ t, (pmfL2Distance (cellSymbolPMF J x t) (p t))^2) =
      ‖cellMean J (centeredIndicatorStack x p)‖^2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  unfold pmfL2Distance
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  apply sum_congr rfl
  intro a _
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin n × X) => v (t,a))
    (centered_residual_eq J hJ x p hJ.choose)
  change ((if x hJ.choose t = a then (1:ℝ) else 0)-p t a) -
      (cellMean J (centeredIndicatorStack x p)).ofLp (t,a) =
      (if x hJ.choose t = a then 1 else 0)-cellSymbolPMF J x t a at h
  congr 1
  linarith only [h]

set_option maxHeartbeats 1100000 in
/-- A single per-position square bound works for both coordinates and all
triples. Its sum depends on the retained bad-position count and on the two
cell mean energies. This is the finite bound needed before averaging the
variance estimates of Part C. -/
theorem smoothedCellRectDensity_square_envelope
    (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂) (hf₁ : ∀ x, 0 < s₁ x) (hf₂ : ∀ x, 0 < s₂ x) :
    ∃ ρ L D : ℝ, 0 < ρ ∧ 0 ≤ L ∧ 0 ≤ D ∧
      ∀ {n M₁ M₂ : ℕ} (c : Code X₁ X₂ Y n M₁ M₂) (hn : 3 ≤ n)
        {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}, A.Nonempty → B.Nonempty →
        ∀ (J : Finset A) (K : Finset B), J.Nonempty → K.Nonempty →
        let U := cellMean J (centeredIndicatorStack (fun i => c.enc₁ i.val) (rectInput₁ c A))
        let V := cellMean K (centeredIndicatorStack (fun i => c.enc₂ i.val) (rectInput₂ c B))
        let E := ‖U‖^2+‖V‖^2
        let Bad := badPositions s₁ s₂ (rectInput₁ c A) (rectInput₂ c B) (ρ/4)
        ∃ F : Fin n → ℝ, (∀ t, 0 ≤ F t) ∧
          (∀ t z i,
            (smoothInfoDensity W n (cellInput₁ c J t) s₁ (cellInput₂ c K t) s₂ z i -
              smoothedRectLetterDensity W c A B s₁ s₂ t z i)^2 ≤ F t) ∧
          (∑ t, F t) ≤ 2*L^2*E + (2*D*Real.log n)^2*(2*(Bad.card:ℝ)+(16/ρ^2)*E) := by
  obtain ⟨ρ,L,hρ,hL,hLip⟩ := smoothInfoDensity_near_lipschitz W hs₁ hs₂ hf₁ hf₂
  obtain ⟨D,hD,hLog⟩ := uniform_smoothInfoDensity_log_bound W hs₁ hs₂ hf₁ hf₂
  refine ⟨ρ,L,D,hρ,hL,hD,?_⟩
  intro n M₁ M₂ c hn A B hA hB J K hJ hK U V E Bad
  let d₁ (t : Fin n) := pmfL2Distance (cellInput₁ c J t) (rectInput₁ c A t)
  let d₂ (t : Fin n) := pmfL2Distance (cellInput₂ c K t) (rectInput₂ c B t)
  let e (t : Fin n) := (d₁ t)^2+(d₂ t)^2
  let Bcell := cellBadPositions c J K s₁ s₂ (ρ/2)
  let Bboth := Bad ∪ Bcell
  let G := (2*D*Real.log n)^2
  let F (t : Fin n) := 2*L^2*e t+if t ∈ Bboth then G else 0
  have hG : 0 ≤ G := sq_nonneg _
  have he (t : Fin n) : 0 ≤ e t := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE : (∑ t, e t) = E := by
    unfold e E
    rw [sum_add_distrib]
    exact congrArg₂ (· + ·)
      (sum_sq_cell_marginal_shift J hJ (fun i => c.enc₁ i.val) (rectInput₁ c A))
      (sum_sq_cell_marginal_shift K hK (fun i => c.enc₂ i.val) (rectInput₂ c B))
  have hcard : (Bboth.card:ℝ) ≤ 2*(Bad.card:ℝ)+(16/ρ^2)*E := by
    have h₁ : (Bboth.card:ℝ) ≤ (Bad.card:ℝ)+(Bcell.card:ℝ) := by
      exact_mod_cast card_union_le Bad Bcell
    have h₂ := cellBadPositions_bound c J K hJ hK s₁ s₂ (r := ρ/2) (by positivity)
    change (Bcell.card:ℝ) ≤
      ((badPositions s₁ s₂ (rectInput₁ c A) (rectInput₂ c B) ((ρ/2)/2)).card:ℝ) +
        (4/(ρ/2)^2)*E at h₂
    rw [show (ρ/2)/2 = ρ/4 by ring,show 4/(ρ/2)^2 = 16/ρ^2 by
      field_simp [hρ.ne'] <;> ring] at h₂
    change _ ≤ (Bad.card:ℝ) + _ at h₂
    linarith only [h₁,h₂]
  refine ⟨F,fun t => add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (he t))
    (by split_ifs; exact hG; exact le_rfl),?_,?_⟩
  · intro t z i
    let P := smoothedRectLetterDensity W c A B s₁ s₂ t z i
    let Q := smoothInfoDensity W n (cellInput₁ c J t) s₁ (cellInput₂ c K t) s₂ z i
    have hp₁ := rectInput₁_isPMF c A hA t
    have hp₂ := rectInput₂_isPMF c B hB t
    have hq₁ := cellInput₁_isPMF c hJ t
    have hq₂ := cellInput₂_isPMF c hK t
    change (Q-P)^2 ≤ F t
    by_cases ht : t ∈ Bboth
    · have h := (show |Q-P| ≤ |Q|+|P| by simpa [Real.norm_eq_abs] using norm_sub_le Q P).trans
        (add_le_add (hLog hn hq₁ hq₂ z i) (hLog hn hp₁ hp₂ z i))
      have habs : |Q-P| ≤ 2*D*Real.log n := h.trans_eq (by ring)
      have hs := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hs
      exact hs.trans (by
        dsimp [F]; rw [if_pos ht]
        exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L)) (he t)))
    · have hnotR : t ∉ Bad := fun h => ht (mem_union_left _ h)
      have hnotC : t ∉ Bcell := fun h => ht (mem_union_right _ h)
      have hnearR : pmfL2Distance (rectInput₁ c A t) s₁+pmfL2Distance (rectInput₂ c B t) s₂ ≤ ρ/4 := by
        simpa only [Bad,badPositions,mem_filter,mem_univ,true_and,not_lt] using hnotR
      have hnearC₁C₂ : pmfL2Distance (cellInput₁ c J t) s₁ ≤ ρ/2 ∧
          pmfL2Distance (cellInput₂ c K t) s₂ ≤ ρ/2 := by
        simpa only [Bcell,cellBadPositions,cellInput₁,cellInput₂,mem_filter,mem_univ,true_and,
          not_or,not_lt] using hnotC
      have hnearC : pmfL2Distance (cellInput₁ c J t) s₁+pmfL2Distance (cellInput₂ c K t) s₂ ≤ ρ :=
        (add_le_add hnearC₁C₂.1 hnearC₁C₂.2).trans_eq (by ring)
      have h := hLip (by omega : 0 < n) hq₁ hq₂ hp₁ hp₂ hnearC
        (hnearR.trans (by linarith only [hρ])) z i
      have habs : |Q-P| ≤ L*(d₁ t+d₂ t) := h
      have hs := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs,mul_pow] at hs
      have hb : (d₁ t+d₂ t)^2 ≤ 2*e t := by dsimp [e]; nlinarith only [sq_nonneg (d₁ t-d₂ t)]
      exact hs.trans (by
        dsimp [F]; rw [if_neg ht,add_zero]
        exact (mul_le_mul_of_nonneg_left hb (sq_nonneg L)).trans_eq (by ring))
  · unfold F
    rw [sum_add_distrib,← mul_sum,hE,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    apply add_le_add le_rfl
    exact (mul_le_mul_of_nonneg_right hcard hG).trans_eq (mul_comm _ _)

end
end DMMAC

