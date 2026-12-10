import DMMACProof.SubmissionGenericGeometry
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic

/-! Image charts for real projections of locally analytic incidence sets. -/
namespace DMMAC.Genericity
open Set MeasureTheory
open scoped Topology
noncomputable section

/-- A smooth parametrization in a source level set whose projection is an
immersion. Empty domains permit finite or empty covers. -/
structure ProjectionAtlas {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (S : Set V) (π : V →L[ℝ] W) where
  dim : ℕ → ℕ
  domain : (i : ℕ) → Set (Fin (dim i) → ℝ)
  lift : (i : ℕ) → (Fin (dim i) → ℝ) → V
  isOpen_domain : ∀ i, IsOpen (domain i)
  smooth_lift : ∀ i, ContDiffOn ℝ 1 (lift i) (domain i)
  mapsTo : ∀ i, MapsTo (lift i) (domain i) S
  immersion : ∀ i u, u ∈ domain i →
    Function.Injective (fderiv ℝ (π ∘ lift i) u)
  covers : π '' S ⊆ ⋃ i, (π ∘ lift i) '' domain i

/-- A syntactic fragment of semianalytic sets. Rank equality is locally given
by the vanishing of the next-size minors and the nonvanishing of one minor
of the specified size. Complex entries give two real analytic functions. -/
inductive AnalyticConditions {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : Set V) : Set V → Prop
  | univ : AnalyticConditions D Set.univ
  | zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (h : V → E) (ha : ∀ x ∈ D, AnalyticAt ℝ h x) : AnalyticConditions D {x | h x = 0}
  | rank {I J : Type*} [Fintype I] [Fintype J] (M : V → Matrix I J ℂ) (r : ℕ)
      (ha : ∀ i j x, x ∈ D → AnalyticAt ℝ (fun y => M y i j) x) :
      AnalyticConditions D {x | (M x).rank = r}
  | inter {A B : Set V} : AnalyticConditions D A → AnalyticConditions D B → AnalyticConditions D (A ∩ B)

end
end DMMAC.Genericity

namespace DMMAC.Literature
open Set DMMAC.Genericity

/-- Hardt's map stratification theorem, in the source and image charts of a
compact coordinate box. See M. Tamm, Acta Math. 146 (1981), Theorem 1.3.4
and Definition 1.3.3. Apply the theorem to the compact box, with its
semianalytic intersection with S as a compatible subset. The linear
projection is proper on the box. On each pair of retained
strata the constant-rank theorem supplies a local section over image
coordinates. A countable atlas suffices by second countability. No upper
bound on the image dimension is part of this input. -/
axiom hardtBoxProjection {I V W : Type*} [Fintype I]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (e : V ≃L[ℝ] (I → ℝ)) (a b : I → ℝ) (D S : Set V) (π : V →L[ℝ] W)
    (hD : IsOpen D) (hbox : e ⁻¹' Icc a b ⊆ D) (hS : AnalyticConditions D S) :
    Nonempty (ProjectionAtlas ((e ⁻¹' Icc a b) ∩ S) π)

end DMMAC.Literature

namespace DMMAC.Genericity
open Set Filter
open scoped Topology
noncomputable section

variable {V W E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local section dimensions are bounded by the rank of the projection on
the kernel of the full derivative, also at singular points of the level set. -/
theorem ProjectionAtlas.dim_le {S : Set V} {π : V →L[ℝ] W} (P : ProjectionAtlas S π)
    (H : V → E) (hH : ∀ x ∈ S, DifferentiableAt ℝ H x)
    (hS : ∀ x ∈ S, H x = 0) (i : ℕ) {u : Fin (P.dim i) → ℝ} (hu : u ∈ P.domain i) :
    P.dim i ≤ Module.finrank ℝ ((LinearMap.ker (fderiv ℝ H (P.lift i u)).toLinearMap).map
      π.toLinearMap) := by
  let x := P.lift i u
  let L := fderiv ℝ (P.lift i) u
  let A := fderiv ℝ H x
  have hmem := P.mapsTo i hu
  have hU := (P.isOpen_domain i).mem_nhds hu
  have hL := ((P.smooth_lift i).differentiableOn one_ne_zero u hu).differentiableAt hU
  have hzero : H ∘ P.lift i =ᶠ[𝓝 u] (fun _ => 0) := by
    filter_upwards [hU] with y hy
    exact hS _ (P.mapsTo i hy)
  have hdiff : A.comp L = 0 := by
    rw [← fderiv_comp u (hH _ hmem) hL]
    simpa using hzero.fderiv_eq
  have himg : LinearMap.range L.toLinearMap ≤ LinearMap.ker A.toLinearMap := by
    rintro _ ⟨v,rfl⟩
    exact congrArg (fun f : (Fin (P.dim i) → ℝ) →L[ℝ] E => f v) hdiff
  have hinj := P.immersion i u hu
  rw [fderiv_comp u π.differentiableAt hL, π.fderiv] at hinj
  have he : Module.finrank ℝ (LinearMap.range (π.comp L).toLinearMap) = P.dim i := by
    rw [LinearMap.finrank_range_of_inj hinj,Module.finrank_pi,Fintype.card_fin]
  rw [← he]
  apply Submodule.finrank_mono
  rintro _ ⟨v,rfl⟩
  exact ⟨L v,himg ⟨v,rfl⟩,rfl⟩

/-- Countably many differentiable parameterizations by open subsets of a fixed
real coordinate space. -/
def HasChartCover (S : Set W) (k : ℕ) : Prop :=
  ∃ (U : ℕ → Set (Fin k → ℝ)) (f : ℕ → (Fin k → ℝ) → W),
    (∀ n, IsOpen (U n) ∧ ContDiffOn ℝ 1 (f n) (U n)) ∧ S ⊆ ⋃ n, f n '' U n

theorem HasChartCover.mono {S T : Set W} {k : ℕ} (hT : HasChartCover T k) (h : S ⊆ T) :
    HasChartCover S k := by
  obtain ⟨U,f,hUf,hc⟩ := hT
  exact ⟨U,f,hUf,h.trans hc⟩

theorem hasChartCover_empty (k : ℕ) : HasChartCover (∅ : Set W) k :=
  ⟨fun _ => ∅,fun _ _ => 0,fun _ => ⟨isOpen_empty,contDiffOn_const⟩,empty_subset _⟩

theorem hasChartCover_iUnion {J : Type*} [Countable J] (S : J → Set W) (k : ℕ)
    (hS : ∀ j, HasChartCover (S j) k) : HasChartCover (⋃ j, S j) k := by
  classical
  cases isEmpty_or_nonempty J with
  | inl he => simpa using (hasChartCover_empty (W := W) k)
  | inr hn =>
    choose U f hUf hc using hS
    obtain ⟨a,ha⟩ := exists_surjective_nat (J × ℕ)
    refine ⟨fun n => U (a n).1 (a n).2,fun n => f (a n).1 (a n).2,
      fun n => hUf _ _,?_⟩
    rintro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc j hj)
    obtain ⟨n,he⟩ := ha (j,i)
    exact mem_iUnion.mpr ⟨n,by simpa only [he] using hi⟩

private theorem pad_one_chart {m k : ℕ} (hm : m ≤ k) (U : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → W) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ∃ (U' : Set (Fin k → ℝ)) (f' : (Fin k → ℝ) → W),
      IsOpen U' ∧ ContDiffOn ℝ 1 f' U' ∧ f '' U ⊆ f' '' U' := by
  let cut (x : Fin k → ℝ) (j : Fin m) := x (Fin.castLE hm j)
  have hcut : ContDiff ℝ 1 cut := by
    apply contDiff_pi.mpr
    intro j
    exact contDiff_apply ℝ (fun _ : Fin k => ℝ) (Fin.castLE hm j)
  refine ⟨cut ⁻¹' U, f ∘ cut, hU.preimage hcut.continuous,
    hf.comp hcut.contDiffOn (fun _ hx => hx),?_⟩
  rintro _ ⟨v,hv,rfl⟩
  let x (j : Fin k) : ℝ := if h : j.val < m then v ⟨j.val,h⟩ else 0
  have he : cut x = v := by ext j; simp [cut,x,j.isLt]
  exact ⟨x,show cut x ∈ U from he ▸ hv,show f (cut x) = f v from congrArg f he⟩

theorem ProjectionAtlas.cover_of_bound {S : Set V} {π : V →L[ℝ] W} (P : ProjectionAtlas S π)
    (k : ℕ) (hb : ∀ i, (P.domain i).Nonempty → P.dim i ≤ k) :
    HasChartCover (π '' S) k := by
  classical
  have hchart (n : ℕ) : ∃ (U : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → W),
      IsOpen U ∧ ContDiffOn ℝ 1 f U ∧ (π ∘ P.lift n) '' P.domain n ⊆ f '' U := by
    by_cases hn : (P.domain n).Nonempty
    · exact pad_one_chart (hb n hn) _ _ (P.isOpen_domain n)
        (π.contDiff.comp_contDiffOn (P.smooth_lift n))
    · exact ⟨∅,fun _ => 0,isOpen_empty,contDiffOn_const,by simp [not_nonempty_iff_eq_empty.mp hn]⟩
  choose U f ho hf hc using hchart
  exact ⟨U,f,fun n => ⟨ho n,hf n⟩,P.covers.trans (iUnion_mono hc)⟩

/-- Exhaust an arbitrary open domain by countably many compact coordinate
boxes inside it, and use the differential bound in each projected level set. -/
theorem analytic_incidence_cover [FiniteDimensional ℝ W]
    (D Z : Set V) (ho : IsOpen D) (hZ : AnalyticConditions D Z) (H : V → E) (π : V →L[ℝ] W)
    (ha : ∀ x ∈ D, AnalyticAt ℝ H x) (hz : ∀ x ∈ Z, H x = 0) (k : ℕ)
    (hr : ∀ x ∈ D, x ∈ Z →
      Module.finrank ℝ ((LinearMap.ker (fderiv ℝ H x).toLinearMap).map π.toLinearMap) ≤ k) :
    HasChartCover (π '' (D ∩ Z)) k := by
  classical
  let e := (Module.finBasis ℝ V).equivFunL
  have heo : IsOpen (e '' D) := e.toHomeomorph.isOpenMap _ ho
  choose r hpos hin using fun x : D => Metric.nhds_basis_closedBall.mem_iff.mp
    (heo.mem_nhds (show e x.val ∈ e '' D from ⟨_,x.property,rfl⟩))
  let B (x : D) := e ⁻¹' Metric.ball (e x.val) (r x)
  let K (x : D) := e ⁻¹' Metric.closedBall (e x.val) (r x)
  have hKD (x : D) : K x ⊆ D := by
    intro w hw
    obtain ⟨v,hv,he⟩ := hin x hw
    exact e.injective he ▸ hv
  let S (x : D) := K x ∩ Z
  have hc (x : D) : HasChartCover (π '' S x) k := by
    let lo (i) := e x.val i - r x
    let hi (i) := e x.val i + r x
    have hbox : e ⁻¹' Icc lo hi = K x := by
      ext w
      change (lo ≤ e w ∧ e w ≤ hi) ↔ e w ∈ Metric.closedBall (e x.val) (r x)
      rw [closedBall_pi _ (hpos x).le]
      simp only [Set.mem_pi,Set.mem_univ,true_implies,Real.closedBall_eq_Icc,Set.mem_Icc]
      exact ⟨fun h i => ⟨h.1 i,h.2 i⟩, fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
    obtain ⟨P⟩ := Literature.hardtBoxProjection e lo hi D Z π ho (hbox.symm ▸ hKD x) hZ
    rw [hbox] at P
    apply P.cover_of_bound k
    rintro i ⟨u,hu⟩
    have hs := P.mapsTo i hu
    exact (P.dim_le H (fun w hw => (ha w (hKD x hw.1)).differentiableAt)
      (fun w hw => hz w hw.2) i hu).trans (hr _ (hKD x hs.1) hs.2)
  obtain ⟨C,hC,hcov⟩ := TopologicalSpace.isOpen_iUnion_countable B
    (fun x => Metric.isOpen_ball.preimage e.continuous)
  letI := hC.to_subtype
  apply (hasChartCover_iUnion (fun x : C => π '' S x.val) k (fun x => hc x.val)).mono
  rintro _ ⟨v,⟨hv,hzero⟩,rfl⟩
  have hmem : v ∈ ⋃ i ∈ C, B i := by
    rw [hcov]
    exact mem_iUnion.mpr ⟨⟨v,hv⟩,show e v ∈ Metric.ball (e v) (r ⟨v,hv⟩) from
      Metric.mem_ball_self (hpos ⟨v,hv⟩)⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hmem
  obtain ⟨hjC,hB⟩ := mem_iUnion.mp hj
  exact mem_iUnion.mpr ⟨⟨j,hjC⟩,v,⟨Metric.ball_subset_closedBall hB,hzero⟩,rfl⟩

end
end DMMAC.Genericity

