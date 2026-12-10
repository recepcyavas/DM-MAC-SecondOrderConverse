import DMMACProof.SubmissionBinaryRankDifferential
import DMMACProof.SubmissionBinaryRankStrata

/-! # Binary inputs, three outputs: the sharp almost-everywhere rank theorem -/
namespace DMMAC.Genericity.BinaryPlane
open InfoTheory MeasureTheory Set Filter
open Classical
noncomputable section

private theorem exceptional_null (α : Set.Ioc (0:ℝ) 1) :
    volume (channelMap '' {p | p∈domain ∧ residual α p=0}) = 0 := by
  have hR : ContDiffOn ℝ 1 channelMap domain := AnalyticOnNhd.contDiffOn_of_completeSpace (fun p hp => channelMap_analytic_at p hp)
  have hF : ContDiffOn ℝ 1 (residual α) domain :=
    AnalyticOnNhd.contDiffOn_of_completeSpace (fun p hp => residual_analytic_at α p hp)
  have d₁ : Module.finrank ℝ Param < Module.finrank ℝ (Chart × V) := by
    norm_num [Param,Chart,Coordinates,Base,V,BIndex,Module.finrank_prod,Module.finrank_pi,Fintype.card_prod]
  have d₂ : Module.finrank ℝ Param < Module.finrank ℝ (Chart × (ℝ×ℝ)) := by
    norm_num [Param,Chart,Coordinates,Base,V,BIndex,Module.finrank_prod,Module.finrank_pi,Fintype.card_prod]
  have hr := regular_image_null domain isOpen_domain (residual α) channelMap hF hR d₁
  have hs := two_analytic_equations_image_null domain isOpen_domain pairDomain
    isOpen_pairDomain isConnected_pairDomain (pairTest α) (analytic_pairTest α) (nonzero_pairTest α)
    (fun p => residual α p 0) (fun p hp => (analyticAt_pi_iff.mp (residual_analytic_at α p hp)) 0)
    (fun _ h => h.1) (fiber_data α) channelMap hR d₂
  apply measure_mono_null _ (measure_union_null hr hs)
  rintro x ⟨p,⟨hp,hf⟩,rfl⟩
  by_cases e : pairTest α p.1=0
  · exact Or.inr ⟨p,⟨hp,e,congrFun hf 0⟩,rfl⟩
  · exact Or.inl ⟨p,⟨hp,full_rank_residual _ hp hf e,hf⟩,rfl⟩

/-- For every fixed admissible weight, almost every positive binary-input
channel with three outputs has stacked conditional-output rank three at
every full-support maximizing input law. -/
theorem ae_binary_rank (α : Set.Ioc (0:ℝ) 1) :
    ∀ᵐ x : Coordinates (Fin 2) (Fin 2) (Fin 2) ∂volume, ∀ hx : valid x,
      ∀ (p q : Fin 2 → ℝ), IsPMF p → IsPMF q → (∀ a,0<p a) → (∀ b,0<q b) →
      productObjective (channel x hx) α p q = weightedCapacity (channel x hx) α →
      outputRankCondition (channel x hx) p q := by
  have ha : ∀ᵐ x : Chart ∂volume, x ∉ channelMap '' {p | p∈domain ∧ residual α p=0} := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using exceptional_null α
  have ht : Fintype.card (Fin 2)+Fintype.card (Fin 2) ≤ Fintype.card (Fin 2)+2 := by norm_num
  filter_upwards [ha,ae_rowMinor,almostEvery_nonzero_entries (A := BIndex) (B := BIndex) (O := Fin 2),
    ae_no_rankOne_zeroSum ht] with x hn hdet hw hq
  intro hx p q hp hp' pp pq hv
  by_contra hfail
  have hpos (a y) := (hx a y).lt_of_ne (hw a y).symm
  obtain ⟨z,hz,he,hr⟩ := represented_by_score_zeros α x hx hpos hdet p q hp hp' pp pq hv
    (fun s t hs ht => nonzero_second_moment x hx hpos s t hs ht hq) hfail
  exact hn ⟨z,⟨hz,he⟩,hr⟩

end
end DMMAC.Genericity.BinaryPlane

