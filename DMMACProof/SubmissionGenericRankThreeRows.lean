import DMMACProof.SubmissionGenericRankLines

/-! Three distinct first-user multipliers give a second vector equation.
The two column translations solve the line equations without changing that
vector equation, so all three blocks of equations are independent. -/
namespace DMMAC.Genericity
open Real Filter Topology MeasureTheory
open Classical
noncomputable section
variable {I B O : Type*} [Fintype I] [Fintype B] [Fintype O]

abbrev CrossPoint (I B O : Type*) := LineChannel I B O × (LineExtra I B O × ℝ)

def crossResidual (i₀ i₁ i₂ : Option I) (a b : B) (z : CrossPoint I B O) (k : O) : ℝ :=
  let D (i : Option I) (j : B) := z.1 ((i,j),k)-z.1 ((i₀,j),k)
  let t (j : B) := z.2.1 (.inr (.inl j))
  let r := z.2.2
  r*t a*D i₁ a - (r+t a-1)*D i₂ a - r*t b*D i₁ b + (r+t b-1)*D i₂ b

def threeRowResidual (i₀ i₁ i₂ : Option I) (a b : B) (α : ℝ) (z : CrossPoint I B O) :
    (B × O → ℝ) × (O → ℝ) :=
  (lineResidual i₀ i₁ α (z.1,z.2.1),crossResidual i₀ i₁ i₂ a b z)

private theorem cross_smooth (i₀ i₁ i₂ : Option I) (a b : B) :
    ContDiff ℝ 1 (crossResidual (O := O) i₀ i₁ i₂ a b) := by
  unfold crossResidual
  fun_prop

private theorem threeRow_smooth (i₀ i₁ i₂ : Option I) (a b : B) (α : ℝ) :
    ContDiff ℝ 1 (threeRowResidual (O := O) i₀ i₁ i₂ a b α) := by
  change ContDiff ℝ 1 (fun z : CrossPoint I B O =>
    (lineResidual i₀ i₁ α (z.1,z.2.1),crossResidual i₀ i₁ i₂ a b z))
  exact ((lineResidual_contDiff i₀ i₁ α).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).prodMk
    (cross_smooth _ _ _ _ _)

private def scatter (z : CrossPoint I B O) (i : Option I) (b : B) (v : O → ℝ) : CrossPoint I B O :=
  (fun r => z.1 r + if r.1=(i,b) then v r.2 else 0,z.2)

private theorem scatter_diff (z : CrossPoint I B O) (i : Option I) (b : B) :
    Differentiable ℝ (scatter z i b) := by
  unfold scatter
  apply Differentiable.prodMk _ (differentiable_const _)
  apply differentiable_pi.mpr
  intro r
  split_ifs <;> fun_prop

omit [Fintype I] [Fintype B] [Fintype O] in
private theorem scatter_zero (z : CrossPoint I B O) (i : Option I) (b : B) : scatter z i b 0=z := by
  simp [scatter]

omit [Fintype I] [Fintype B] [Fintype O] in
private theorem cross_scatter (i₀ i₁ i₂ : Option I) (a b : B) (hab : a ≠ b) (i : Option I)
    (hi : i ≠ i₀) (z : CrossPoint I B O) (v : O → ℝ) :
    crossResidual i₀ i₁ i₂ a b (scatter z i a v) = crossResidual i₀ i₁ i₂ a b z +
      ((if i₁=i then z.2.2*z.2.1 (.inr (.inl a)) else 0) -
       (if i₂=i then z.2.2+z.2.1 (.inr (.inl a))-1 else 0)) • v := by
  funext k
  by_cases h₁ : i₁=i <;> by_cases h₂ : i₂=i <;>
    simp [crossResidual,scatter,h₁,h₂,Ne.symm hi,Ne.symm hab] <;> ring

private theorem cross_surjective (i₀ i₁ i₂ : Option I) {a b : B} (hab : a≠b)
    (h10 : i₁≠i₀) (h20 : i₂≠i₀) (h21 : i₂≠i₁) (z : CrossPoint I B O)
    (hr0 : z.2.2 ≠ 0) (hr1 : z.2.2 ≠ 1) :
    Function.Surjective (fderiv ℝ (crossResidual i₀ i₁ i₂ a b) z) := by
  let c := z.2.2*z.2.1 (.inr (.inl a))
  let c' := z.2.2+z.2.1 (.inr (.inl a))-1
  have hp : ∃ i : Option I, i≠i₀ ∧
      ((if i₁=i then c else 0)-(if i₂=i then c' else 0)) ≠ 0 := by
    by_cases hc : c=0
    · refine ⟨i₂,h20,?_⟩
      have ht : z.2.1 (.inr (.inl a))=0 := (mul_eq_zero.mp hc).resolve_left hr0
      simp [h21.symm,c',ht,sub_ne_zero.mpr (Ne.symm hr1)]
    · exact ⟨i₁,h10,by simpa [h21] using hc⟩
  obtain ⟨i,hi,hd⟩ := hp
  let d := (if i₁=i then c else 0)-(if i₂=i then c' else 0)
  let g := scatter z i a
  let F := crossResidual (O := O) i₀ i₁ i₂ a b
  have he : F ∘ g = fun v => F z+d • v := funext fun v => cross_scatter _ _ _ _ _ hab i hi z v
  have hF := (cross_smooth (O := O) i₀ i₁ i₂ a b).differentiable (by norm_num)
  have hg := scatter_diff z i a
  have hchain := fderiv_comp (0:O → ℝ) (hF (g 0)) (hg 0)
  have hlin : fderiv ℝ (F ∘ g) 0 = d • ContinuousLinearMap.id ℝ (O → ℝ) := by
    rw [he]
    exact ((hasFDerivAt_id (0:O → ℝ)).const_smul d |>.const_add (F z)).fderiv
  intro v
  refine ⟨fderiv ℝ g 0 (d⁻¹ • v),?_⟩
  have hh := DFunLike.congr_fun (hchain.symm.trans hlin) (d⁻¹ • v)
  simpa [g,scatter_zero,F,smul_smul,show d≠0 from hd] using hh

private def shiftedCross (z : CrossPoint I B O) (v : B × O → ℝ) : CrossPoint I B O :=
  ((shiftColumns (z.1,z.2.1) v).1,z.2)

private theorem threeRow_regular (i₀ i₁ i₂ : Option I) {a b : B} (hab : a≠b)
    (h10 : i₁≠i₀) (h20 : i₂≠i₀) (h21 : i₂≠i₁) (α : ℝ) (ha : 0 < α)
    (z : CrossPoint I B O) (hr0 : z.2.2 ≠ 0) (hr1 : z.2.2 ≠ 1) :
    Function.Surjective (fderiv ℝ (threeRowResidual i₀ i₁ i₂ a b α) z) := by
  let F := threeRowResidual (O := O) i₀ i₁ i₂ a b α
  let G := crossResidual (O := O) i₀ i₁ i₂ a b
  let H := lineResidual (B := B) (O := O) i₀ i₁ α
  let g := shiftedCross z
  let h := H ∘ shiftColumns (z.1,z.2.1)
  have hF := (threeRow_smooth (O := O) i₀ i₁ i₂ a b α).differentiable (by norm_num)
  have hg : Differentiable ℝ g := by unfold g shiftedCross shiftColumns; fun_prop
  have hh : Differentiable ℝ h := (lineResidual_contDiff i₀ i₁ α).differentiable (by norm_num) |>.comp (diff_shift _)
  have h0 : g 0=z := by simp [g,shiftedCross,hsZero]
  have hid : F ∘ g = fun t => (h t,G z) := by
    funext t
    apply Prod.ext
    · rfl
    · funext o
      simp [F,G,g,shiftedCross,threeRowResidual,crossResidual,shiftColumns]
  have hchain := fderiv_comp (0:B × O → ℝ) (hF (g 0)) (hg 0)
  rw [h0] at hchain
  have hD : fderiv ℝ (F ∘ g) 0 = (fderiv ℝ h 0).prod 0 := by
    rw [hid]
    exact ((hh 0).hasFDerivAt.prodMk (hasFDerivAt_const (G z) (0:B × O → ℝ))).fderiv
  have hleft (v : B × O → ℝ) : ∃ w, fderiv ℝ F z w = (v,0) := by
    obtain ⟨t,ht⟩ := lineResidual_shift_surjective i₀ i₁ α ha (z.1,z.2.1) v
    refine ⟨fderiv ℝ g 0 t,?_⟩
    have he := DFunLike.congr_fun (hchain.symm.trans hD) t
    exact he.trans (Prod.ext ht rfl)
  intro v
  obtain ⟨w,hw⟩ := cross_surjective i₀ i₁ i₂ hab h10 h20 h21 z hr0 hr1 v.2
  have hright : (fderiv ℝ F z w).2 = v.2 := by
    let P := ContinuousLinearMap.snd ℝ (B × O → ℝ) (O → ℝ)
    have hc := P.hasFDerivAt.comp z (hF z).hasFDerivAt
    have he : P ∘ F = G := rfl
    rw [he] at hc
    exact (DFunLike.congr_fun hc.fderiv.symm w).trans hw
  obtain ⟨w',hw'⟩ := hleft (v.1-(fderiv ℝ F z w).1)
  refine ⟨w'+w,?_⟩
  rw [map_add,hw']
  exact Prod.ext (sub_add_cancel _ _) (by simpa using hright)

theorem threeRow_null (i₀ i₁ i₂ : Option I) {a b : B} (hab : a≠b)
    (h10 : i₁≠i₀) (h20 : i₂≠i₀) (h21 : i₂≠i₁) (α : ℝ) (ha : 0 < α)
    (hsize : Fintype.card I + Fintype.card B + Fintype.card O + 1 <
      Fintype.card B*Fintype.card O + Fintype.card O) :
    volume (probabilityCoordinates '' {x : LineChannel I B O | ∃ u : LineExtra I B O × ℝ,
      u.2≠0 ∧ u.2≠1 ∧ threeRowResidual i₀ i₁ i₂ a b α (x,u)=0}) = 0 := by
  let F := threeRowResidual (O := O) i₀ i₁ i₂ a b α
  let D := {z : CrossPoint I B O | z.2.2≠0 ∧ z.2.2≠1}
  have hopen : IsOpen D := (isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)
  have hd : Module.finrank ℝ (LineExtra I B O × ℝ) < Module.finrank ℝ ((B × O → ℝ) × (O → ℝ)) := by
    simpa [LineExtra,Module.finrank_prod,Fintype.card_sum,Fintype.card_prod,add_assoc] using hsize
  have h := project_regular_zero_null D F hopen (threeRow_smooth i₀ i₁ i₂ a b α).contDiffOn
    (fun z hv _ => threeRow_regular i₀ i₁ i₂ hab h10 h20 h21 α ha z hv.1 hv.2) hd
  have he : Prod.fst '' {z | z ∈ D ∧ F z=0} =
      {x : LineChannel I B O | ∃ u : LineExtra I B O × ℝ, u.2≠0 ∧ u.2≠1 ∧ F (x,u)=0} := by
    ext x
    constructor
    · rintro ⟨⟨x,u⟩,⟨hu,hf⟩,rfl⟩
      exact ⟨u,hu.1,hu.2,hf⟩
    · rintro ⟨u,h0,h1,hf⟩
      exact ⟨(x,u),⟨⟨h0,h1⟩,hf⟩,rfl⟩
  rw [he] at h
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (diff_probabilityCoordinates).differentiableOn h

private theorem row_offset {A B O : Type*} (L : A → B → O → ℝ) (C R : B → O → ℝ)
    (x u : A → ℝ) (y v : B → ℝ) (η : O → ℝ) (hm : columnMultiplier L C R x u y v η)
    {i i₀ : A} (hi : x i≠x i₀) (j : B) (k : O) :
    L i₀ j k - C j k + ((x i+y j)/(x i-x i₀))*(L i j k-L i₀ j k) =
      ((u i₀-u i)/(x i-x i₀))*η k := by
  field_simp [sub_ne_zero.mpr hi]
  linear_combination hm i j k-hm i₀ j k

set_option maxHeartbeats 600000 in
/-- Outside one channel-null set three distinct x-multipliers cannot occur.
The incidences retain the extra ratio (x₂−x₀)/(x₁−x₀) explicitly. -/
theorem ae_exclude_three_multipliers {a b : B} (hab : a≠b)
    (α : ℝ) (ha : 0 < α)
    (hsize : Fintype.card I+Fintype.card B+Fintype.card O+1 <
      Fintype.card B*Fintype.card O+Fintype.card O) :
    ∀ᵐ s : LineChannel I B O ∂volume, ∀ W : Option I × B → Option O → ℝ,
      InfoTheory.IsChannel W → (∀ i y, 0 < W i y) → (∀ i o, s (i,o)=W i (some o)) →
      ∀ p : Option I → ℝ, InfoTheory.IsPMF p → (∀ i, 0 < p i) →
      ∀ (R : B → O → ℝ) (Q : O → ℝ) (x u : Option I → ℝ) (y v : B → ℝ) (η : O → ℝ),
      columnMultiplier (fun i j => logOdds (W (i,j))) (fun j k =>
        (1-α)*logOdds (mixRow p (fun i => W (i,j))) k + α*Q k) R x u y v η →
      ∀ i₀ i₁ i₂, x i₁≠x i₀ → x i₂≠x i₀ → x i₂=x i₁ := by
  let E (i₀ i₁ i₂ : Option I) := probabilityCoordinates '' {z : LineChannel I B O |
    ∃ h : LineExtra I B O × ℝ, h.2≠0 ∧ h.2≠1 ∧ threeRowResidual i₀ i₁ i₂ a b α (z,h)=0}
  have hev (i₀ i₁ i₂ : Option I) : ∀ᵐ s ∂volume,
      i₁≠i₀ → i₂≠i₀ → i₂≠i₁ → s ∉ E i₀ i₁ i₂ := by
    by_cases h1 : i₁=i₀
    · exact Filter.Eventually.of_forall fun _ hn => (hn h1).elim
    by_cases h2 : i₂=i₀
    · exact Filter.Eventually.of_forall fun _ _ hn => (hn h2).elim
    by_cases h3 : i₂=i₁
    · exact Filter.Eventually.of_forall fun _ _ _ hn => (hn h3).elim
    have he : ∀ᵐ s ∂volume, s ∉ E i₀ i₁ i₂ := by
      simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using
        (threeRow_null (O := O) i₀ i₁ i₂ hab h1 h2 h3 α ha hsize)
    exact he.mono fun _ hh _ _ _ => hh
  filter_upwards [ae_all_iff.mpr (fun i₀ => ae_all_iff.mpr (fun i₁ => ae_all_iff.mpr (hev i₀ i₁)))] with s hs
  intro W hW hw hcoord p hp hpp R Q x u y v η hcol i₀ i₁ i₂ h10 h20
  by_contra h21
  have hi10 : i₁≠i₀ := fun h => h10 (congrArg x h)
  have hi20 : i₂≠i₀ := fun h => h20 (congrArg x h)
  have hi21 : i₂≠i₁ := fun h => h21 (congrArg x h)
  let z : LineChannel I B O := fun k => logOdds (W k.1) k.2
  let r := (x i₂-x i₀)/(x i₁-x i₀)
  let t (j : B) := (x i₁+y j)/(x i₁-x i₀)
  let C (k : O) := α*Q k+((u i₀-u i₁)/(x i₁-x i₀))*η k
  let aux : LineExtra I B O := Sum.elim (logOdds p) (Sum.elim t C)
  have hrow (i : Option I) (j : B) :
      inverseOdds (fun o => z ((i,j),o)) = W (i,j) :=
    show inverseOdds (logOdds (W (i,j))) = W (i,j) from
      inverseOdds_logOdds (hW (i,j)) (hw (i,j))
  let ccol (j : B) (o : O) := (1-α)*logOdds (mixRow p (fun i => W (i,j))) o + α*Q o
  have eq1 (j : B) (o : O) := row_offset (fun i j => logOdds (W (i,j))) ccol R x u y v η hcol h10 j o
  have eq2 (j : B) (o : O) := row_offset (fun i j => logOdds (W (i,j))) ccol R x u y v η hcol h20 j o
  have d1 := sub_ne_zero.mpr h10
  have d2 := sub_ne_zero.mpr h20
  have hr0 : r≠0 := div_ne_zero d2 d1
  have hr1 : r≠1 := by dsimp [r]; rw [div_eq_one_iff_eq d1]; exact fun h => h21 (sub_left_inj.mp h)
  apply hs i₀ i₁ i₂ hi10 hi20 hi21
  refine ⟨z,⟨(aux,r),hr0,hr1,?_⟩,?_⟩
  · apply Prod.ext
    · funext k
      obtain ⟨j,o⟩ := k
      change z ((i₀,j),o) - (1-α)*(log (mixRow (inverseOdds (logOdds p)) (fun i => inverseOdds (fun o => z ((i,j),o))) (some o)) -
        log (mixRow (inverseOdds (logOdds p)) (fun i => inverseOdds (fun o => z ((i,j),o))) none)) +
        t j*(z ((i₁,j),o)-z ((i₀,j),o))-C o=0
      simp_rw [hrow,inverseOdds_logOdds hp hpp]
      have hpos (k : Option O) : 0 < mixRow p (fun i => W (i,j)) k :=
        Finset.sum_pos (fun i _ => mul_pos (hpp i) (hw _ _)) Finset.univ_nonempty
      rw [← log_div (hpos _).ne' (hpos _).ne']
      have h := eq1 j o
      change logOdds (W (i₀,j)) o -
        ((1-α)*logOdds (mixRow p (fun i => W (i,j))) o+α*Q o) +
        t j*(logOdds (W (i₁,j)) o-logOdds (W (i₀,j)) o) = _ at h
      change logOdds (W (i₀,j)) o-(1-α)*logOdds (mixRow p (fun i => W (i,j))) o+
        t j*(logOdds (W (i₁,j)) o-logOdds (W (i₀,j)) o)-C o=0
      dsimp [C]
      linear_combination h
    · funext o
      let D (i : Option I) (j : B) := logOdds (W (i,j)) o-logOdds (W (i₀,j)) o
      let t' (j : B) := (x i₂+y j)/(x i₂-x i₀)
      have he (j : B) : t j*D i₁ j-t' j*D i₂ j =
          (((u i₀-u i₁)/(x i₁-x i₀))-((u i₀-u i₂)/(x i₂-x i₀)))*η o := by
        dsimp [t,t',D]
        linear_combination eq1 j o - eq2 j o
      have hh (j : B) : r*t' j = r+t j-1 := by dsimp [r,t,t']; field_simp [d1,d2]; ring
      change r*t a*D i₁ a - (r+t a-1)*D i₂ a-r*t b*D i₁ b+(r+t b-1)*D i₂ b = 0
      rw [← hh,← hh]
      linear_combination r * (he a-he b)
  · funext k
    exact (congrFun (hrow k.1.1 k.1.2) (some k.2)).trans (hcoord _ _).symm

end
end DMMAC.Genericity

