import DMMACProof.RowInverse

/-! A compactness argument for the quantitative inverse in Lemma 7. -/
namespace DMMAC
open Set Metric Topology
noncomputable section

/-- Compactify the normalized residual by retaining its direction as its length
tends to zero. The separation condition is checked on the zero set of the
marginal discrepancy, including zero-length residuals. -/
theorem compact_normalized_inverse {J V O : Type*} [TopologicalSpace J]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [NormedAddCommGroup O] [NormedSpace ℝ O]
    {K : Set J} (hK : IsCompact K) {D : Set V} (hD : IsClosed D)
    (hsmul : ∀ a : ℝ, ∀ v ∈ D, a • v ∈ D)
    (d : J → ℝ) (hd : Continuous d) (hd₀ : ∀ j ∈ K, 0 ≤ d j)
    (R : J → V) (hR : Continuous R)
    {B : ℝ} (hB : 0 ≤ B) (hDmem : ∀ j ∈ K, R j ∈ D) (hRB : ∀ j ∈ K, ‖R j‖ ≤ B)
    (F : J → O) (G : J × V × ℝ → O) (hG : Continuous G)
    (hscale : ∀ j ∈ K, ∀ u ∈ D, ∀ a, R j = a • u → F j = a • G (j,u,a))
    (hsep : ∀ j ∈ K, ∀ u ∈ D, ∀ a ∈ Icc (0:ℝ) B,
      ‖u‖ = 1 → R j = a • u → d j = 0 → G (j,u,a) ≠ 0) :
    ∃ r > 0, ∃ c > 0, ∀ j ∈ K, d j ≤ r → ‖R j‖ ≤ c*‖F j‖ := by
  let T : Set (J × V × ℝ) :=
    (K ×ˢ ((sphere 0 1 ∩ D) ×ˢ Icc 0 B)) ∩ {x | R x.1 = x.2.2 • x.2.1}
  have hT : IsCompact T := by
    apply (hK.prod (((isCompact_sphere _ _).inter_right hD).prod isCompact_Icc)).inter_right
    exact isClosed_eq (hR.comp continuous_fst) (continuous_snd.snd.smul continuous_snd.fst)
  have hcase (j : J) (hj : j ∈ K) (hn : R j ≠ 0) :
      (j, ‖R j‖⁻¹ • R j, ‖R j‖) ∈ T := by
    have hpos := norm_pos_iff.mpr hn
    refine ⟨⟨hj,⟨?_,hsmul _ _ (hDmem j hj)⟩,⟨norm_nonneg _,hRB j hj⟩⟩,?_⟩
    · simp [norm_smul, hpos.ne']
    · change R j = ‖R j‖ • (‖R j‖⁻¹ • R j)
      rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
  by_cases hne : T.Nonempty
  · let f : J × V × ℝ → ℝ := fun x => d x.1 + ‖G x‖
    have hf : Continuous f := (hd.comp continuous_fst).add hG.norm
    obtain ⟨x,hx,hmin⟩ := hT.exists_isMinOn hne hf.continuousOn
    have hpos : 0 < f x := by
      obtain ⟨hx,hrel⟩ := hx
      obtain ⟨hj,⟨hs,hu⟩,ha⟩ := hx
      have hs' : ‖x.2.1‖ = 1 := by simpa using hs
      have hd' := hd₀ x.1 hj
      by_cases hz : d x.1 = 0
      · exact add_pos_of_nonneg_of_pos hd' (norm_pos_iff.mpr (hsep _ hj _ hu _ ha hs' hrel hz))
      · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hd' (Ne.symm hz)) (norm_nonneg _)
    refine ⟨f x/2,half_pos hpos,1/(f x/2),one_div_pos.mpr (half_pos hpos),?_⟩
    intro j hj hdj
    by_cases hn : R j = 0
    · rw [hn,norm_zero]
      positivity
    let a := ‖R j‖
    let u := a⁻¹ • R j
    have ht : (j,u,a) ∈ T := hcase j hj hn
    have hm : f x ≤ d j + ‖G (j,u,a)‖ := isMinOn_iff.mp hmin _ ht
    have hc : f x/2 ≤ ‖G (j,u,a)‖ := by linarith only [hm,hdj]
    have he : F j = a • G (j,u,a) := hscale j hj u ht.1.2.1.2 a ht.2
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),one_div,← div_eq_inv_mul,
      le_div_iff₀ (half_pos hpos)]
    exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  · refine ⟨1,zero_lt_one,1,zero_lt_one,?_⟩
    intro j hj _
    by_cases hn : R j = 0
    · simp [hn]
    · exact (hne ⟨_,hcase j hj hn⟩).elim

end
end DMMAC
