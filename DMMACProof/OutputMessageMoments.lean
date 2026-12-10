import DMMACProof.OutputCorrelation

/-! Averaging the quadratic output statistic over the memoryless channel at fixed messages. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators
open Classical
noncomputable section

variable {Y : Type*} [Fintype Y] {n : ℕ}

/-- At distinct positions the centered output indicators factor at fixed input words. -/
theorem product_indicator_pair_mean {R : Fin n → Y → ℝ} (hR : ∀ t, IsPMF (R t))
    (p : Fin n → Y → ℝ) (i j : Fin n × Y) (hij : i.1 ≠ j.1) :
    expect (prodPMF R) (fun y => centeredIndicatorStack id p y i * centeredIndicatorStack id p y j) =
      (R i.1 i.2 - p i.1 i.2) * (R j.1 j.2 - p j.1 j.2) := by
  let g := fun (u : Fin n × Y) (a : Y) => (if a = u.2 then (1:ℝ) else 0) - p u.1 u.2
  have hm (u : Fin n × Y) : ∑ a, R u.1 a * g u a = R u.1 u.2 - p u.1 u.2 := by
    simp [g, mul_sub, mul_ite, sum_sub_distrib, ← sum_mul, (hR u.1).sum_eq_one]
  change (∑ y : Fin n → Y, (g i (y i.1) * g j (y j.1)) * (∏ t, R t (y t))) = _
  calc
    _ = ∑ y : Fin n → Y, (∏ t, R t (y t)) * (g i (y i.1) * g j (y j.1)) :=
      sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by simp only [sum_prod_mul_apply_mul_apply hR, hij, ↓reduceIte, hm]

/-- At fixed messages only the product of the row means survives off the block diagonal. -/
theorem product_mean_quad_offBlock {R : Fin n → Y → ℝ} (hR : ∀ t, IsPMF (R t))
    (p : Fin n → Y → ℝ) (Q : Matrix (Fin n × Y) (Fin n × Y) ℝ)
    (hz : ∀ s a b, Q (s,a) (s,b) = 0) :
    expect (prodPMF R) (fun y => quadEval Q (centeredIndicatorStack id p y)) =
      quadEval Q (WithLp.toLp 2 fun i => R i.1 i.2 - p i.1 i.2) := by
  unfold quadEval quadPair quadOuter
  simp only [Matrix.of_apply]
  rw [expect_sum]
  apply sum_congr rfl
  rintro ⟨⟨s,a⟩,⟨t,b⟩⟩ _
  rw [expect_const_mul]
  by_cases h : s = t
  · subst t; simp [hz]
  · exact congrArg (Q (s,a) (t,b) * ·) (product_indicator_pair_mean hR p (s,a) (t,b) h)

/-- The mean of one centered output coordinate at a fixed message pair. -/
theorem product_indicator_mean {R : Fin n → Y → ℝ} (hR : ∀ t, IsPMF (R t))
    (p : Fin n → Y → ℝ) (i : Fin n × Y) :
    expect (prodPMF R) (fun y => centeredIndicatorStack id p y i) = R i.1 i.2 - p i.1 i.2 := by
  let g := fun a : Y => (if a = i.2 then (1:ℝ) else 0) - p i.1 i.2
  change (∑ y, g (y i.1) * prodPMF R y) = _
  calc
    _ = ∑ y, prodPMF R y * g (y i.1) := sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ a, R i.1 a * g a := sum_prodPMF_mul_eval hR i.1 g
    _ = _ := by simp [g, mul_sub, mul_ite, sum_sub_distrib, ← sum_mul, (hR i.1).sum_eq_one]

/-- For independent channel outputs conditional on a message, all cross-time covariance
comes from the conditional row means. The centering reference may be any fixed vector. -/
theorem offBlock_joint_product_covariance {M : Type*} [Fintype M]
    (μ : M → ℝ) (R : M → Fin n → Y → ℝ) (hR : ∀ m t, IsPMF (R m t)) (p : Fin n → Y → ℝ) :
    offBlock (finiteCovariance (jointOf μ (fun m => prodPMF (R m)))
        (fun z i => centeredIndicatorStack id p z.2 i)) =
      offBlock (finiteCovariance μ (fun m i => R m i.1 i.2 - p i.1 i.2)) := by
  ext i j
  by_cases h : i.1 = j.1
  · simp [offBlock, h]
  · simp only [offBlock, Matrix.of_apply, h, ↓reduceIte, finiteCovariance, finite_joint_expect]
    simp_rw [product_indicator_pair_mean (hR _) p i j h, product_indicator_mean (hR _)]

variable {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {M₁ M₂ : ℕ}

theorem cellGamma_messageMean (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂))
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) (m : A × B) :
    expect (W.blockLaw (c.enc₁ m.1.val) (c.enc₂ m.2.val)) (outputGamma W c A B P S l) =
      quadEval (outputOffCov W c A B P S l) (WithLp.toLp 2 fun i =>
        W.transition (c.enc₁ m.1.val i.1, c.enc₂ m.2.val i.1) i.2 -
        outputLaw W (rectInput₁ c A i.1) (rectInput₂ c B i.1) i.2) :=
  product_mean_quad_offBlock (R := fun t => W.transition (c.enc₁ m.1.val t, c.enc₂ m.2.val t))
    (fun _ => W.stochastic _) (fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t))
    (outputOffCov W c A B P S l)
    (fun s a b => offBlock_same _ s a b)

theorem outputOffCov_eq_message_covariance (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y n M₁ M₂)
    (A : Finset (Fin M₁)) (B : Finset (Fin M₂)) (hA : A.Nonempty) (hB : B.Nonempty)
    (P : Finpartition (univ : Finset A)) (S : Finpartition (univ : Finset B))
    (l : P.parts × S.parts) :
    outputOffCov W c A B P S l =
      offBlock (finiteCovariance (prodDist (cellUniform l.1.val) (cellUniform l.2.val))
        (fun (m : A × B) (i : Fin n × Y) =>
          W.transition (c.enc₁ m.1.val i.1, c.enc₂ m.2.val i.1) i.2 -
          outputLaw W (rectInput₁ c A i.1) (rectInput₂ c B i.1) i.2)) := by
  unfold outputOffCov
  rw [pairCellLaw_eq_joint W c A B hA hB]
  exact offBlock_joint_product_covariance (prodDist (cellUniform l.1.val) (cellUniform l.2.val))
    (fun (m : A × B) t => W.transition (c.enc₁ m.1.val t, c.enc₂ m.2.val t))
    (fun _ _ => W.stochastic _) (fun t => outputLaw W (rectInput₁ c A t) (rectInput₂ c B t))

end
end DMMAC
