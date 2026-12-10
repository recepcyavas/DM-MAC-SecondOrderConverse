import DMMACProof.SmoothedCellReference

/-! The finite two-constraint test on the support of the smoothed cell law. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)}

private theorem expect_cell_subtype_smooth {M : Type*} (J : Finset M) (f : M → ℝ) :
    expect (uniformPMF J) (fun m => f m.val) = cellAvg J f := by
  simp only [expect,uniformPMF,cellAvg,Fintype.card_coe,← sum_mul,div_eq_mul_inv,one_mul]
  rw [Finset.sum_coe_sort]

private theorem smooth_cell_event_restrict (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (E : RectangleObservation A B Y n → Prop) :
    let K := fun m : (l.1.val : Type) × (l.2.val : Type) =>
      W.blockLaw (c.enc₁ m.1.val.val) (c.enc₂ m.2.val.val)
    eventMass (pairCellLaw W c A B P S l) E =
      eventMass (jointOf (prodDist (uniformPMF l.1.val) (uniformPMF l.2.val)) K)
        (fun z => E ((z.1.1.val,z.1.2.val),z.2)) := by
  intro K
  unfold eventMass
  rw [pairCell_expect_rows W c A B hA hB P S l,finite_joint_expect]
  let f := fun (i : A) (j : B) => expect (W.blockLaw (c.enc₁ i.val) (c.enc₂ j.val))
    (fun y => if E ((i,j),y) then 1 else 0)
  change cellAvg l.1.val (fun i => cellAvg l.2.val (f i)) =
    expect (prodDist (uniformPMF l.1.val) (uniformPMF l.2.val)) (fun z => f z.1.val z.2.val)
  simp only [← expect_cell_subtype_smooth (J := l.1.val),← expect_cell_subtype_smooth (J := l.2.val),
    expect,prodDist,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- The reference law need only be positive wherever the corresponding
conditional block law is positive. The calculation uses likelihoods
before converting to real logarithms. -/
theorem smoothCell_success_le_threshold (W : Channel X₁ X₂ Y)
    (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (hs₁pos : ∀ a, 0 < s₁ a) (hs₂pos : ∀ b, 0 < s₂ b)
    (c : Code X₁ X₂ Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (hn : 0 < n) :
    let b := smoothCellTestThreshold W s₁ s₂ c P S l
    let μ := pairCellLaw W c A B P S l
    eventMass μ (retainedSuccess c A B) ≤
      eventMass μ (fun z => b 0 ≤ smoothCellZeta W s₁ s₂ c P S l z 0 ∧
        b 1 ≤ smoothCellZeta W s₁ s₂ c P S l z 1) + 2/(n:ℝ) := by
  intro b μ
  let L := l.1.val
  let R := l.2.val
  have hL := P.nonempty_of_mem_parts l.1.property
  have hR := S.nonempty_of_mem_parts l.2.property
  let _ : Nonempty L := hL.coe_sort
  let _ : Nonempty R := hR.coe_sort
  let K (m : L × R) := W.blockLaw (c.enc₁ m.1.val.val) (c.enc₂ m.2.val.val)
  let Q₁ (j : R) (t : Fin n) :=
    smoothOutputGivenSecond W n (cellInput₁ c L t) s₁ (c.enc₂ j.val.val t)
  let QSum (t : Fin n) := smoothOutputLaw W n (cellInput₁ c L t) s₁ (cellInput₂ c R t) s₂
  let decodes (m : L × R) (y : Fin n → Y) := retainedSuccess c A B ((m.1.val,m.2.val),y)
  have hdis (i j : L × R) (y : Fin n → Y) (hi : decodes i y) (hj : decodes j y) : i = j := by
    have h : (i.1.val.val,i.2.val.val) = (j.1.val.val,j.2.val.val) :=
      (show c.dec y = _ from hi).symm.trans (show c.dec y = _ from hj)
    exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst h)))
      (Subtype.ext (Subtype.ext (congrArg Prod.snd h)))
  have hQ₁ (j : R) (t : Fin n) : IsPMF (Q₁ j t) :=
    smoothOutputGivenSecond_isPMF W hn (cellInput₁_isPMF c hL t) hs₁ _
  have hQSum (t : Fin n) : IsPMF (QSum t) :=
    smoothOutputLaw_isPMF W hn (cellInput₁_isPMF c hL t) (cellInput₂_isPMF c hR t) hs₁ hs₂
  have hN₁ : 0 < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos (α := L)
  have hN₂ : 0 < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos (α := R)
  let κ := Real.log (n : ℝ)
  let F (z : RectangleObservation A B Y n) :=
    0 < W.blockLaw (c.enc₁ z.1.1.val) (c.enc₂ z.1.2.val) z.2 ∧
    cellTestLogSize L R 0 - κ < smoothCellInfoDensitySum W s₁ s₂ c L R z 0 ∧
    cellTestLogSize L R 1 - κ < smoothCellInfoDensitySum W s₁ s₂ c L R z 1
  have hlog (z : (L × R) × (Fin n → Y)) :
      ((Fintype.card L : ℝ)*Real.exp (-κ)*prodPMF (Q₁ z.1.2) z.2 < K z.1 z.2 ∧
      ((Fintype.card L : ℝ)*Fintype.card R)*Real.exp (-κ)*prodPMF QSum z.2 < K z.1 z.2) ↔
        F ((z.1.1.val,z.1.2.val),z.2) := by
    let x (t : Fin n) := (c.enc₁ z.1.1.val.val t,c.enc₂ z.1.2.val.val t)
    let out := z.2
    change _ ↔ 0 < K z.1 z.2 ∧ _
    by_cases hk : 0 < K z.1 z.2
    · have hx (t : Fin n) : 0 < W.transition (x t) (out t) := by
        have hne : W.transition (x t) (out t) ≠ 0 := by
          intro h0
          exact hk.ne' (prod_eq_zero (mem_univ t) h0)
        exact lt_of_le_of_ne ((W.stochastic (x t)).nonneg _) hne.symm
      have hq₁ (t : Fin n) : 0 < Q₁ z.1.2 t (out t) := by
        exact (mul_pos (smoothingWeight_pos hn)
          (mul_pos (mul_pos (hs₁pos (x t).1) (hs₂pos (x t).2)) (hx t))).trans_le
            (smoothOutputGivenSecond_ge_transition W hn (cellInput₁_isPMF c hL t) hs₁ hs₂ _ _)
      have hqSum (t : Fin n) : 0 < QSum t (out t) := by
        exact (mul_pos (smoothingWeight_pos hn)
          (mul_pos (mul_pos (hs₁pos (x t).1) (hs₂pos (x t).2)) (hx t))).trans_le
            (smoothOutputLaw_ge_transition W hn (cellInput₁_isPMF c hL t)
              (cellInput₂_isPMF c hR t) hs₁ hs₂ _ _)
      have hfactor (q : Fin n → Y → ℝ) (hq : ∀ t, 0 < q t (out t)) :
          Real.log (K z.1 z.2 / prodPMF q z.2) =
            ∑ t, Real.log (W.transition (x t) (out t) / q t (out t)) := by
        rw [show K z.1 z.2 = ∏ t, W.transition (x t) (out t) from rfl,prodPMF,← prod_div_distrib]
        exact Real.log_prod (fun t _ => div_ne_zero (hx t).ne' (hq t).ne')
      have he₁ : Real.log (K z.1 z.2 / prodPMF (Q₁ z.1.2) z.2) =
          smoothCellInfoDensitySum W s₁ s₂ c L R ((z.1.1.val,z.1.2.val),z.2) 0 := by
        rw [hfactor _ hq₁]
        rfl
      have heSum : Real.log (K z.1 z.2 / prodPMF QSum z.2) =
          smoothCellInfoDensitySum W s₁ s₂ c L R ((z.1.1.val,z.1.2.val),z.2) 1 := by
        rw [hfactor _ hqSum]
        rfl
      have hq₁pos : 0 < prodPMF (Q₁ z.1.2) z.2 := prod_pos (fun t _ => hq₁ t)
      have hqSumpos : 0 < prodPMF QSum z.2 := prod_pos (fun t _ => hqSum t)
      have h₁ := (log_likelihood_gt_iff (κ := κ) hk hq₁pos hN₁).symm
      have hSum := (log_likelihood_gt_iff (κ := κ) hk hqSumpos
        (mul_pos hN₁ hN₂)).symm
      rw [he₁] at h₁
      rw [heSum] at hSum
      simpa only [hk,true_and,cellTestLogSize,Fintype.card_coe,Fin.isValue,↓reduceIte,one_ne_zero]
        using and_congr h₁ hSum
    · have hq := (prodPMF_isPMF (hQ₁ z.1.2)).nonneg z.2
      have hnon : ¬(Fintype.card L : ℝ)*Real.exp (-κ)*prodPMF (Q₁ z.1.2) z.2 < K z.1 z.2 :=
        not_lt_of_ge ((le_of_not_gt hk).trans (mul_nonneg (mul_nonneg hN₁.le (Real.exp_pos _).le) hq))
      simp only [hk,hnon,false_and]
  have h₀ := two_constraint_test_likelihood K (fun m => W.blockLaw_isPMF _ _)
    (fun j => prodPMF (Q₁ j)) (fun j => prodPMF_isPMF (hQ₁ j))
    (prodPMF QSum) (prodPMF_isPMF hQSum) decodes hdis (Real.exp (-κ)) (Real.exp_nonneg _)
  dsimp only at h₀
  simp_rw [hlog] at h₀
  have hF := smooth_cell_event_restrict W c hA hB P S l F
  have hD := smooth_cell_event_restrict W c hA hB P S l (retainedSuccess c A B)
  dsimp only at hF hD
  have ht : eventMass μ (retainedSuccess c A B) ≤ eventMass μ F + 2*Real.exp (-κ) := by
    refine (Eq.trans ?_ hD).trans_le
      (h₀.trans_eq (congrArg (fun x => x + 2*Real.exp (-κ)) (Eq.trans ?_ (hF.symm.trans ?_))))
    all_goals exact @eventMass_predicate_congr _ _ _ _ _ _ _ (fun _ => Iff.rfl)
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hslack : 2*Real.exp (-κ) = 2/(n:ℝ) := by
    dsimp only [κ]
    rw [Real.exp_neg,Real.exp_log hnp,div_eq_mul_inv]
  rw [hslack] at ht
  refine ht.trans (add_le_add ?_ le_rfl)
  apply expect_mono (pairCellLaw_isPMF W c A B hA hB P S l).nonneg
  intro z
  by_cases hz : F z
  · have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnp
    have hle (k : Fin 2) (hk : cellTestLogSize L R k - Real.log (n : ℝ) <
        smoothCellInfoDensitySum W s₁ s₂ c L R z k) :
        b k ≤ smoothCellZeta W s₁ s₂ c P S l z k := by
      unfold b smoothCellTestThreshold smoothCellZeta
      apply div_le_div_of_nonneg_right _ hsqrt.le
      linarith only [hk]
    simp only [hz,hle 0 hz.2.1,hle 1 hz.2.2,true_and,↓reduceIte,le_refl]
  · simp only [hz,↓reduceIte]
    split_ifs <;> norm_num

/-- The finite weighted test threshold includes a common additive
smoothing bias before normalization by the square root of blocklength. -/
theorem smoothCell_threshold_weighted_ge (W : Channel X₁ X₂ Y)
    (s₁ : X₁ → ℝ) (s₂ : X₂ → ℝ) (hs₁ : IsPMF s₁) (hs₂ : IsPMF s₂)
    (c : Code X₁ X₂ Y n M₁ M₂) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (α : Set.Ioc (0 : ℝ) 1) (hn : 2 ≤ n) :
    (weightedLogSize α.1 l.1.val.card l.2.val.card - (n : ℝ)*weightedCapacity W α -
        Real.log (n : ℝ) - (n:ℝ)*smoothCellMeanBias n)/Real.sqrt (n : ℝ) ≤
      thresholdObjective α.1 (smoothCellTestThreshold W s₁ s₂ c P S l) := by
  have h₁ : 0 < (l.1.val.card : ℝ) := by
    exact_mod_cast (P.nonempty_of_mem_parts l.1.property).card_pos
  have h₂ : 0 < (l.2.val.card : ℝ) := by
    exact_mod_cast (S.nonempty_of_mem_parts l.2.property).card_pos
  have hm := smoothCellInfoDensitySum_weighted_mean_le W s₁ s₂ hs₁ hs₂ c hA hB P S l α hn
  dsimp only at hm
  unfold thresholdObjective smoothCellTestThreshold weightedLogSize
  simp only [cellTestLogSize,Fin.isValue,↓reduceIte,one_ne_zero,Real.log_mul h₁.ne' h₂.ne']
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith only [hm]

end
end DMMAC
