import DMMACProof.AdderTripleMoments
import DMMACProof.MemorylessMoments

/-! Evaluating three distinct output coordinates by conditioning on the words. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
noncomputable section
variable {Y : Type*} [Fintype Y] [Nonempty Y] {n : ℕ}

theorem expect_prodPMF_three_coordinates (P : Fin n → Y → ℝ)
    (hp : ∀ t, IsPMF (P t)) {i s t : Fin n} (his : i≠s) (hit : i≠t) (hst : s≠t)
    (f g h : Y → ℝ) :
    expect (prodPMF P) (fun x => f (x i)*g (x s)*h (x t)) =
      expect (P i) f*expect (P s) g*expect (P t) h := by
  let φ (j : Fin n) (a : Y) :=
    (if j=i then f a else 1)*(if j=s then g a else 1)*(if j=t then h a else 1)
  have hprod (x : Fin n → Y) : (∏ j, φ j (x j)) = f (x i)*g (x s)*h (x t) := by
    simp only [φ,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
  have hφ (j : Fin n) :
      expect (P j) (φ j) = (if j=i then expect (P i) f else 1)*
        (if j=s then expect (P s) g else 1)*(if j=t then expect (P t) h else 1) := by
    by_cases hj : j=i
    · subst j
      simp [φ,his,hit]
    · by_cases hs : j=s
      · subst j
        simp [φ,hj,hst]
      · by_cases ht : j=t
        · subst j
          simp [φ,hj,hs]
        · simp [φ,hj,hs,ht,expect_const (hp j)]
  have h : expect (prodPMF P) (fun x => ∏ j, φ j (x j)) = ∏ j, expect (P j) (φ j) := by
    unfold expect prodPMF
    rw [Fintype.prod_sum]
    simp only [prod_mul_distrib]
  simpa only [hprod,hφ,prod_mul_distrib,prod_ite_eq',mem_univ,if_true] using h

/-- The two output functions supplied by the rank-three channel. -/
structure BinaryAdderReadouts (W : Channel Bool Bool Y) where
  sumReadout : Y → ℝ
  productReadout : Y → ℝ
  sumMean : ∀ a b, expect (W.transition (a,b)) sumReadout = binaryValue a+binaryValue b
  productMean : ∀ a b, expect (W.transition (a,b)) productReadout = binaryValue a*binaryValue b

def BinaryAdderReadouts.anchor {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (a θ : ℝ) (y : Y) : ℝ := r.productReadout y - a*r.sumReadout y+a^2+θ

def BinaryAdderReadouts.centeredSum {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (a b : ℝ) (y : Y) : ℝ := r.sumReadout y-a-b

theorem BinaryAdderReadouts.anchor_mean {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (a b θ : ℝ) (x z : Bool) :
    expect (W.transition (x,z)) (r.anchor a θ) =
      adderCenteredReadout₁ (binaryValue x-a) (binaryValue z-b) (b-a)+θ := by
  unfold BinaryAdderReadouts.anchor
  simp_rw [expect_add,expect_sub,expect_const_mul,expect_const (W.stochastic (x,z)),
    r.sumMean,r.productMean]
  rw [adder_readout₁_value (binaryValue x) (binaryValue z) a b]
  ring

theorem BinaryAdderReadouts.centeredSum_mean {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (a b : ℝ) (x z : Bool) :
    expect (W.transition (x,z)) (r.centeredSum a b) =
      (binaryValue x-a)+(binaryValue z-b) := by
  unfold BinaryAdderReadouts.centeredSum
  simp_rw [expect_sub,expect_const (W.stochastic (x,z)),r.sumMean]
  ring

/-- The conditional evaluation of the cubic factors for one pair of words. -/
theorem BinaryAdderReadouts.word_triple {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    (x z : Fin n → Bool) (a b : Fin n → ℝ) (θ : ℝ) {i s t : Fin n}
    (his : i≠s) (hit : i≠t) (hst : s≠t) :
    expect (W.blockLaw x z) (fun y =>
      r.anchor (a i) θ (y i) * r.centeredSum (a s) (b s) (y s) *
        r.centeredSum (a t) (b t) (y t)) =
    (adderCenteredReadout₁ (binaryValue (x i)-a i) (binaryValue (z i)-b i) (b i-a i)+θ) *
      ((binaryValue (x s)-a s)+(binaryValue (z s)-b s)) *
      ((binaryValue (x t)-a t)+(binaryValue (z t)-b t)) := by
  change expect (prodPMF (fun u => W.transition (x u,z u)))
    (fun y => r.anchor (a i) θ (y i) * r.centeredSum (a s) (b s) (y s) *
      r.centeredSum (a t) (b t) (y t)) = _
  rw [expect_prodPMF_three_coordinates _ (fun u => W.stochastic (x u,z u)) his hit hst
    (r.anchor (a i) θ) (r.centeredSum (a s) (b s)) (r.centeredSum (a t) (b t))]
  rw [r.anchor_mean (a i) (b i) θ, r.centeredSum_mean, r.centeredSum_mean]

variable {M N : Type*} [Fintype M] [Fintype N]

/-- The exact triple moment under independent users within a pair of cells. -/
theorem BinaryAdderReadouts.triple_mean {W : Channel Bool Bool Y} (r : BinaryAdderReadouts W)
    {p : M → ℝ} {q : N → ℝ} (hp : IsPMF p) (hq : IsPMF q)
    (x : M → Fin n → Bool) (z : N → Fin n → Bool) (a b : Fin n → ℝ)
    (hX : ∀ i, expect p (fun m => binaryValue (x m i)-a i) = 0)
    (hZ : ∀ i, expect q (fun m => binaryValue (z m i)-b i) = 0)
    (θ : ℝ) {i s t : Fin n} (his : i≠s) (hit : i≠t) (hst : s≠t) :
    let X := fun m j => binaryValue (x m j)-a j
    let Z := fun m j => binaryValue (z m j)-b j
    expect (jointOf (prodDist p q) (fun m => W.blockLaw (x m.1) (z m.2))) (fun y =>
      r.anchor (a i) θ (y.2 i)*r.centeredSum (a s) (b s) (y.2 s)*
        r.centeredSum (a t) (b t) (y.2 t)) =
      centeredScalarCov p X i s*centeredScalarCov q Z i t+
      centeredScalarCov p X i t*centeredScalarCov q Z i s+
      (b i-a i)*expect p (fun m => X m i*X m s*X m t)+
      θ*(centeredScalarCov p X s t+centeredScalarCov q Z s t) := by
  intro X Z
  rw [finite_joint_expect]
  simp_rw [r.word_triple _ _ a b θ his hit hst]
  exact adder_readout_triple_mean hp hq X Z (b i-a i) θ i s t hX hZ

end
end DMMAC
