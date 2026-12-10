import DMMACProof.SubmissionGenericRankUnused

/-! Fubini for the unused-row charts. The bad event is a countable union
of projections with compact parameter fibers. -/
namespace DMMAC.Genericity
open Finset hiding expect
open InfoTheory MeasureTheory Set Filter Topology
open Classical
noncomputable section

private theorem measurable_exists_zero_nonzero {X U E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup U] [ProperSpace U] [NormedAddCommGroup E]
    (f : X × U → E) (g : X × U → ℝ) (hf : Continuous f) (hg : Continuous g) :
    MeasurableSet {x | ∃ u, f (x,u)=0 ∧ g (x,u)≠0} := by
  let K (n : ℕ) := Metric.closedBall (0:U) n
  let Z (n : ℕ) := {x : X | ∃ u : K n, f (x,u.1)=0 ∧ 1 ≤ (n:ℝ)*|g (x,u.1)|}
  have hZ (n : ℕ) : IsClosed (Z n) := by
    let : CompactSpace (K n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let q (z : X × K n) : X × U := (z.1,z.2.1)
    have hq : Continuous q := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    let S := {z : X × K n | f (q z)=0 ∧ 1 ≤ (n:ℝ)*|g (q z)|}
    have hs : IsClosed S := (isClosed_eq (hf.comp hq) continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul (hg.comp hq).abs))
    have he : Z n = Prod.fst '' S := by
      ext x
      constructor
      · rintro ⟨u,hu⟩; exact ⟨(x,u),hu,rfl⟩
      · rintro ⟨⟨x,u⟩,hu,rfl⟩; exact ⟨u,hu⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace _ hs
  have he : {x | ∃ u, f (x,u)=0 ∧ g (x,u)≠0} = ⋃ n : ℕ, Z n := by
    ext x
    constructor
    · rintro ⟨u,hf,hg⟩
      obtain ⟨n,hn⟩ := exists_nat_ge (max ‖u‖ (1/|g (x,u)|))
      have hnor := (le_max_left ‖u‖ (1/|g (x,u)|)).trans hn
      have hr := (le_max_right ‖u‖ (1/|g (x,u)|)).trans hn
      have hu : u ∈ K n := by simpa [K,Metric.mem_closedBall,dist_zero_right] using hnor
      exact mem_iUnion.mpr ⟨n,⟨u,hu⟩,hf,(div_le_iff₀ (abs_pos.mpr hg)).mp hr⟩
    · intro h
      obtain ⟨n,u,hf,hg⟩ := mem_iUnion.mp h
      refine ⟨u.1,hf,?_⟩
      intro he
      simp [he] at hg
      linarith
  rw [he]
  exact MeasurableSet.iUnion fun n => (hZ n).measurableSet

variable {I J O : Type*} [Fintype I] [Fintype J] [Fintype O]

private theorem continuous_fill {X T : Type*} [TopologicalSpace X] [Fintype T]
    (f : X → T → ℝ) (c : ℝ) (a : Option T) (hf : ∀ i, Continuous (fun x => f x i)) :
    Continuous (fun x => fillMarginal c (f x) a) := by cases a <;> simp [fillMarginal] <;> fun_prop

private theorem continuous_tangent {X : Type*} [TopologicalSpace X] (k : I ⊕ J)
    (m : X → MarginalCoords I J) (d : X → ({l : I ⊕ J // l≠k} → ℝ))
    (hm : Continuous m) (hd : Continuous d) (r : Option I × Option J) :
    Continuous (fun t => jointTangent (m t) (normalizedDirection k (d t)) r) := by
  have hd' (l : I ⊕ J) : Continuous (fun t => normalizedDirection k (d t) l) := by
    by_cases he : l=k <;> simp [normalizedDirection,he] <;> fun_prop
  have hm' (l : I ⊕ J) := (continuous_apply l).comp hm
  exact ((continuous_fill (fun x i => normalizedDirection k (d x) (.inl i)) 0 r.1 (fun i => hd' _)).mul
    (continuous_fill (fun x j => m x (.inr j)) 1 r.2 (fun j => hm' _))).add
    ((continuous_fill (fun x i => m x (.inl i)) 1 r.1 (fun i => hm' _)).mul
      (continuous_fill (fun x j => normalizedDirection k (d x) (.inr j)) 0 r.2 (fun j => hd' _)))

/-- Bad active/inactive configurations for a fixed projective chart. -/
private def fiberGood (S : Finset (Option I)) (T : Finset (Option J))
    (m : Coordinates S T O → MarginalCoords I J) (k : I ⊕ J) (z : Parts S T O) :=
  ∀ r : UnusedRows S T, ¬ ∃ u : {l : I ⊕ J // l≠k} → ℝ,
    outsideKernel S T z.1 (m z.1) k (z.2,u)=0 ∧ jointTangent (m z.1) (normalizedDirection k u) r.1 ≠ 0

set_option maxHeartbeats 600000 in
private theorem ae_fiberGood (S : Finset (Option I)) (T : Finset (Option J))
    (m : Coordinates S T O → MarginalCoords I J) (hm : Measurable m)
    (hdim : Fintype.card I+Fintype.card J ≤ Fintype.card O) (k : I ⊕ J) :
    ∀ᵐ z : Parts S T O ∂volume, fiberGood S T m k z := by
  let X := Parts S T O × MarginalCoords I J
  let U := {l : I ⊕ J // l≠k} → ℝ
  let f (v : X × U) := outsideKernel S T v.1.1.1 v.1.2 k (v.1.1.2,v.2)
  let g (r : UnusedRows S T) (v : X × U) := jointTangent v.1.2 (normalizedDirection k v.2) r.1
  have hg (r : UnusedRows S T) : Continuous (g r) :=
    continuous_tangent k _ _ (continuous_snd.comp continuous_fst) continuous_snd r.1
  have hf : Continuous f := by
    apply continuous_pi
    intro o
    apply continuous_finsetSum
    intro r _
    apply Continuous.mul (continuous_tangent k _ _ (continuous_snd.comp continuous_fst) continuous_snd r)
    by_cases he : r.1∈S ∧ r.2∈T
    · simp [stitch,he.1,he.2]; dsimp only [X,U]; fun_prop
    · simp only [stitch,dite_eq_right he]; dsimp only [X,U]; fun_prop
  let embed (x : Parts S T O) : X := (x,m x.1)
  have hb : Measurable embed := measurable_id.prodMk (hm.comp measurable_fst)
  have hgood (r : UnusedRows S T) : ∀ᵐ z : Parts S T O ∂volume,
      ¬ ∃ u : U, f (embed z,u)=0 ∧ g r (embed z,u)≠0 := by
    have hmeas := (measurable_exists_zero_nonzero f (g r) hf (hg r)).compl.preimage hb
    apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
    exact Filter.Eventually.of_forall fun a => (ae_unused_fixed_active S T a (m a) k r hdim).mono
      fun z he ⟨d,hz,hn⟩ => hn (he d hz)
  simp only [f,g,embed] at hgood
  unfold fiberGood
  exact ae_all_iff.mpr hgood

set_option maxHeartbeats 900000 in
theorem ae_unused_measurable_profile (S : Finset (Option I)) (T : Finset (Option J))
    (m : Coordinates S T O → MarginalCoords I J) (hm : Measurable m)
    (hdim : Fintype.card I+Fintype.card J ≤ Fintype.card O) :
    ∀ᵐ x : Coordinates (Option I) (Option J) O ∂volume, ∀ (k : I ⊕ J) (d : {l : I ⊕ J // l≠k} → ℝ),
      (∀ o, ∑ r, jointTangent (m (breakRows S T x).1) (normalizedDirection k d) r*x (r,o)=0) →
      ∀ r : UnusedRows S T, jointTangent (m (breakRows S T x).1) (normalizedDirection k d) r.1=0 := by
  refine ae_all_iff.mpr fun k => ?_
  have hp := ae_fiberGood S T m hm hdim k
  have hmap : MeasureTheory.QuasiMeasurePreserving (breakRows (O := O) S T)
      (volume : MeasureTheory.Measure (Coordinates (Option I) (Option J) O)) (volume : MeasureTheory.Measure (Parts S T O)) :=
    (breakRows_preserves_volume (O := O) S T).quasiMeasurePreserving
  have hev : ∀ᵐ x : Coordinates (Option I) (Option J) O ∂volume, fiberGood S T m k (breakRows S T x) :=
    hmap.ae (p := fiberGood S T m k) hp
  filter_upwards [hev] with x hx
  intro d h r
  have hzero : outsideKernel S T (breakRows S T x).1 (m (breakRows S T x).1) k ((breakRows S T x).2,d)=0 := by
    funext o
    change (∑ i, jointTangent (m (breakRows S T x).1) (normalizedDirection k d) i * stitch S T (breakRows S T x) (i,o)) = 0
    rw [stitch_break]
    exact h o
  exact Classical.byContradiction (fun hn => (hx r) ⟨d,hzero,hn⟩)

end
end DMMAC.Genericity

