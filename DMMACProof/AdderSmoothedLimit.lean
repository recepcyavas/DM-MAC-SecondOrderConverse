import DMMACProof.AdderFixedGaussian
import DMMACProof.AdderInteractionApproximation
import DMMACProof.AdderLinearApproximation
import DMMACProof.AdderProductsLimit

/-! The Gaussian limit for the actual smoothed scores in Section V. -/
namespace DMMAC
open InfoTheory MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section

universe v

variable {Y : Type v} [Fintype Y] [Nonempty Y] {n M₁ M₂ : ℕ}
  {A : Finset (Fin M₁)} {B : Finset (Fin M₂)} {W : Channel Bool Bool Y}
  {ε : Set.Ioo (0:ℝ) 1} {α : Set.Ioc (0:ℝ) 1}

private def adderFixedJointVector (W : Channel Bool Bool Y) (p q : Bool → ℝ)
    (c : Code Bool Bool Y n M₁ M₂) (J : Finset A) (K : Finset B)
    (z : RectangleObservation A B Y n) : ActiveDensitySpace :=
  WithLp.toLp 2 (fun i => (fixedCellInteractionRaw W p q c J K z.1 i+
    fixedRectNoiseRaw W p q c z i)/Real.sqrt (n:ℝ))

private theorem adderFixedJointVector_inner (p q : Bool → ℝ)
    (u : ActiveDensitySpace) (c : Code Bool Bool Y n M₁ M₂)
    (J : Finset A) (K : Finset B) (z : RectangleObservation A B Y n) :
    ⟪adderFixedJointVector W p q c J K z,u⟫_ℝ =
      adderFixedJointProjection W p q (WithLp.ofLp u) c J K z := by
  rw [adderFixedJointProjection,← fixedCellInteractionRaw_project]
  simp only [adderFixedJointVector,PiLp.inner_apply,RCLike.inner_apply,conj_trivial,WithLp.ofLp_toLp]
  simp only [← add_div,← sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

private theorem adder_smoothed_decompose (c : Code Bool Bool Y n M₁ M₂)
    (hA : A.Nonempty) (hB : B.Nonempty) (P : Finpartition (univ : Finset A))
    (S : Finpartition (univ : Finset B)) (l : P.parts × S.parts)
    (p q : Bool → ℝ) (z : RectangleObservation A B Y n) (i : Fin 2) :
    let J := l.1.val
    let K := l.2.val
    smoothCellZeta W p q c P S l z i =
      (smoothedCellNoiseRaw W p q c J K z i+smoothedCellInteractionRaw W p q c J K z.1 i+
        adderCellLinear₁Raw W p q c J K z i+adderCellLinear₂Raw W p q c J K z i)/Real.sqrt (n:ℝ) := by
  exact congrArg (fun a : ℝ => a/Real.sqrt (n:ℝ)) (binaryDensity_decompose W c hA hB P S l
    (fun t a b y => smoothInfoDensity W n (cellInput₁ c l.1.val t) p (cellInput₂ c l.2.val t) q ((a,b),y) i) z)

set_option maxHeartbeats 500000 in
/-- The full characteristic-function limit for the smoothed testing statistic. -/
theorem adder_smoothed_cell_limit (rd : BinaryAdderReadouts W) (source : ScalarHansonWrightMGF.{v})
    (comp : VanHandelGaussianComparison.{0,0}) (hua : HuaGaussianDensityCoupling.{0,0})
    (tr : CaffarelliGaussianTransport.{0}) (conc : GaussianLipschitzConcentration.{0})
    (chen : ChenGaussianCumulantBound.{0})
    {p q : Bool → ℝ} (hs : IsUniqueProductMaximizer W α p q) (hg : positiveGap W p q)
    (hp : FullSupport p) (hq : FullSupport q) (inner : ScarlettLocalInnerBound W ε) :
    SmoothedCellCharacteristicLimit W α ε p q := by
  intro KH KΦ hKH hKΦ c r P S hb
  let μ k := retainedJoint W (c.code k) (r k).first (r k).second
  let tag (k : ℕ) := retainedPairTags (P k) (S k) (n := k+1) (Y := Y)
  let π k := InfoTheory.dist (μ k) (tag k)
  let law (k : ℕ) := pairCellLaw W (c.code k) (r k).first (r k).second (P k) (S k)
  have hμ (k : ℕ) : IsPMF (μ k) :=
    retainedJoint_isPMF W (c.code k) (r k).first_nonempty (r k).second_nonempty
  have hπ (k : ℕ) : IsPMF (π k) := (hμ k).dist _
  have hLaw (k : ℕ) (l : (P k).parts × (S k).parts) : IsPMF (law k l) :=
    pairCellLaw_isPMF W (c.code k) (r k).first (r k).second (r k).first_nonempty (r k).second_nonempty
      (P k) (S k) l
  let x (k : ℕ) (l : (P k).parts × (S k).parts) (z : RectangleObservation
      (r k).first (r k).second Y (k+1)) : ActiveDensitySpace :=
    WithLp.toLp 2 (smoothCellZeta W p q (c.code k) (P k) (S k) l z)
  let y (k : ℕ) (l : (P k).parts × (S k).parts) (z : RectangleObservation
      (r k).first (r k).second Y (k+1)) : ActiveDensitySpace :=
    adderFixedJointVector W p q (c.code k) l.1.val l.2.val z
  let ν : ProbabilityMeasure ActiveDensitySpace := ⟨multivariateGaussian 0 (dispersion W p q),inferInstance⟩
  have hbad : ∀ ρ > 0, (fun k => ((badPositions p q (rectInput₁ (c.code k) (r k).first)
        (rectInput₂ (c.code k) (r k).second) ρ).card:ℝ)) =O[atTop]
          (fun k => smoothedRectScale (k+1)) := by
    intro ρ hρ
    obtain ⟨K,hK,hbound⟩ := uniform_smoothed_bad_positions hs hg hp hq inner ρ hρ
    refine isBigO_iff.2 ⟨K,?_⟩
    filter_upwards [hbound] with k hk
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _),
      abs_of_nonneg (smoothedRectScale_nonneg _)]
    exact hk c r
  have hOff := adder_products_limit rd source hs hg hp hq inner c r P S hKH hKΦ hb
  have hcf (u : ActiveDensitySpace) : Tendsto (fun k => expect (π k) (fun l =>
      ‖charFun (finiteVectorLaw (law k l) (hLaw k l) (y k l) : Measure ActiveDensitySpace) u -
        charFun (ν : Measure ActiveDensitySpace) u‖)) atTop (𝓝 0) := by
    simp_rw [finiteVectorLaw_charFun,y,adderFixedJointVector_inner p q u]
    exact adder_fixed_gaussian_cf comp hua tr conc chen c r P S hs.first_pmf hs.second_pmf
      (WithLp.ofLp u) hKΦ hb hbad hOff
  let a (k : ℕ) (z : RectangleObservation (r k).first (r k).second Y (k+1)) (i : Fin 2) :=
    let l := tag k z
    (smoothedCellNoiseRaw W p q (c.code k) l.1.val l.2.val z i-
      fixedRectNoiseRaw W p q (c.code k) z i)/sqrtBlock k
  let b (k : ℕ) (z : RectangleObservation (r k).first (r k).second Y (k+1)) (i : Fin 2) :=
    let l := tag k z
    (smoothedCellInteractionRaw W p q (c.code k) l.1.val l.2.val z.1 i-
      fixedCellInteractionRaw W p q (c.code k) l.1.val l.2.val z.1 i)/sqrtBlock k
  let e (k : ℕ) (z : RectangleObservation (r k).first (r k).second Y (k+1)) (i : Fin 2) :=
    let l := tag k z
    (adderCellLinear₁Raw W p q (c.code k) l.1.val l.2.val z i+
      adderCellLinear₂Raw W p q (c.code k) l.1.val l.2.val z i)/sqrtBlock k
  have ha : Tendsto (fun k => expect (μ k) (fun z => ∑ i, (a k z i)^2)) atTop (𝓝 0) :=
    adder_noise_approximation c r P S hs.first_pmf hs.second_pmf hp hq hKΦ hb hbad
  have hJ (i : Fin 2) : Tendsto (fun k => expect (μ k) (fun z => (b k z i)^2)) atTop (𝓝 0) :=
    adder_interaction_approximation c r P S hs.first_pmf hs.second_pmf hp hq hKΦ hb hbad hOff i
  have hE (i : Fin 2) : Tendsto (fun k => expect (μ k) (fun z => (e k z i)^2)) atTop (𝓝 0) :=
    adder_linear_approximation_coordinate c r P S hs.first_pmf hs.second_pmf hp hq hKΦ hb hbad i
  have hJ' : Tendsto (fun k => expect (μ k) (fun z => ∑ i, (b k z i)^2)) atTop (𝓝 0) := by
    simp_rw [expect_sum]
    simpa only [sum_const_zero] using tendsto_finsetSum (s := (univ : Finset (Fin 2))) (fun i _ => hJ i)
  have hE' : Tendsto (fun k => expect (μ k) (fun z => ∑ i, (e k z i)^2)) atTop (𝓝 0) := by
    simp_rw [expect_sum]
    simpa only [sum_const_zero] using tendsto_finsetSum (s := (univ : Finset (Fin 2))) (fun i _ => hE i)
  have hL2 : Tendsto (fun k => expect (π k) (fun l =>
      expect (law k l) (fun z => ‖x k l z-y k l z‖^2))) atTop (𝓝 0) := by
    have hh := ((ha.add hJ').add hE').const_mul (3:ℝ)
    simp only [add_zero,mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
    · exact .of_forall fun k => expect_nonneg (hπ k).nonneg (fun l =>
        expect_nonneg (hLaw k l).nonneg fun _ => sq_nonneg _)
    · refine .of_forall fun k => ?_
      have ht := expect_label_rows (hμ k) (tag k) id
        (fun l z => ‖x k l z-y k l z‖^2)
      simp only [id_eq] at ht
      change expect (μ k) (fun z => ‖x k (tag k z) z-y k (tag k z) z‖^2) =
        ∑ l, π k l*expect (law k l) (fun z => ‖x k l z-y k l z‖^2) at ht
      have heq : expect (π k) (fun l => expect (law k l) (fun z => ‖x k l z-y k l z‖^2)) =
        expect (μ k) (fun z => ‖x k (tag k z) z-y k (tag k z) z‖^2) := by
        simpa only [expect,mul_comm] using ht.symm
      rw [heq,← expect_add,← expect_add,← expect_const_mul]
      apply expect_mono (hμ k).nonneg
      intro z
      rw [EuclideanSpace.real_norm_sq_eq,← sum_add_distrib,← sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro i _
      have hs : (x k (tag k z) z-y k (tag k z) z) i = a k z i+b k z i+e k z i := by
        change smoothCellZeta W p q (c.code k) (P k) (S k) (tag k z) z i -
          (fixedCellInteractionRaw W p q (c.code k) (tag k z).1.val (tag k z).2.val z.1 i+
            fixedRectNoiseRaw W p q (c.code k) z i)/sqrtBlock k = _
        rw [adder_smoothed_decompose (c.code k) (r k).first_nonempty (r k).second_nonempty (P k) (S k)]
        dsimp only [a,b,e,sqrtBlock,blockLengthReal]
        ring
      rw [hs]
      nlinarith only [sq_nonneg (a k z i-b k z i),sq_nonneg (a k z i-e k z i),sq_nonneg (b k z i-e k z i)]
  intro u
  have H := averaged_charFun_limit_of_L2 π hπ law hLaw x y ν hL2 hcf u
  refine H.congr (fun k => ?_)
  simp only [finiteVectorLaw_charFun,π,μ,tag,law,x,ν,ProbabilityMeasure.coe_mk]

end
end DMMAC
