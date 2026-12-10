import DMMACProof.SubmissionGenericRankSelector
import DMMACProof.SubmissionGenericRankUnused
import DMMACProof.SubmissionGenericUniqueTies

/-! Product laws and corner rates on support rectangles. -/
namespace DMMAC.Genericity
open InfoTheory Finset
open Classical
noncomputable section
variable {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
  [Nonempty A] [Nonempty B] [Nonempty Y]

def zeroExtend {A : Type*} (S : Finset A) (f : S → ℝ) (a : A) : ℝ :=
  if h : a∈S then f ⟨a,h⟩ else 0

theorem sum_supported {A : Type*} [Fintype A] (S : Finset A) (f : A → ℝ)
    (h : ∀ a, a∉S → f a=0) : ∑ a : S, f a.1 = ∑ a : A, f a := by
  calc
    _ = ∑ a ∈ S, f a := (sum_subtype S (p := fun x => x∈S) (fun _ => Iff.rfl) f).symm
    _ = _ := sum_subset (subset_univ _) fun a _ ha => h a ha

omit [Nonempty A] in
theorem zeroExtend_pmf (S : Finset A) {f : S → ℝ} (hp : IsPMF f) : IsPMF (zeroExtend S f) := by
  constructor
  · intro a
    by_cases h : a∈S <;> simp [zeroExtend,h,hp.nonneg]
  · rw [← sum_supported S _ (fun a h => by simp [zeroExtend,h])]
    simpa [zeroExtend] using hp.sum_eq_one

omit [Nonempty A] in
theorem pmf_restrict_support (S : Finset A) {f : A → ℝ} (hf : IsPMF f)
    (h : ∀ a, a∉S → f a=0) : IsPMF (fun a : S => f a.1) :=
  ⟨fun a => hf.nonneg a.1,(sum_supported S f h).trans hf.sum_eq_one⟩

def restrictMAC (W : Channel A B Y) (S : Finset A) (T : Finset B) [Nonempty S] [Nonempty T] : Channel S T Y where
  transition r := W.transition (r.1.1,r.2.1)
  stochastic r := W.stochastic (r.1.1,r.2.1)

omit [Nonempty A] in
theorem sum_zeroExtend_mul (S : Finset A) (p : S → ℝ) (v : A → ℝ) :
    ∑ a, zeroExtend S p a*v a = ∑ a : S, p a*v a.1 := by
  rw [← sum_supported S _ (fun a h => by simp [zeroExtend,h])]
  simp [zeroExtend]

theorem restricted_objective (W : Channel A B Y) (S : Finset A) (T : Finset B)
    [Nonempty S] [Nonempty T] (α : ℝ) {p : S → ℝ} {q : T → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    productObjective W α (zeroExtend S p) (zeroExtend T q) =
      productObjective (restrictMAC W S T) α p q := by
  let V := restrictMAC W S T
  have ho : outputLaw W (zeroExtend S p) (zeroExtend T q) = outputLaw V p q := by
    funext y
    rw [outputLaw_eq_sum,outputLaw_eq_sum]
    simp only [mul_assoc,← mul_sum]
    rw [sum_zeroExtend_mul]
    apply sum_congr rfl
    intro a _
    rw [sum_zeroExtend_mul]
    rfl
  have hc (b : T) : outputGivenSecond W (zeroExtend S p) b.1 = outputGivenSecond V p b := by
    funext y
    exact sum_zeroExtend_mul S p (fun a => W.transition (a,b.1) y)
  rw [productObjective_entropy W α (zeroExtend_pmf S hp) (zeroExtend_pmf T hq),
    productObjective_entropy V α hp hq,ho,sum_zeroExtend_mul]
  congr 1
  apply sum_congr rfl
  intro b _
  rw [hc,sum_zeroExtend_mul]
  rfl

theorem restricted_corner (W : Channel A B Y) (S : Finset A) (T : Finset B)
    [Nonempty S] [Nonempty T] {p : S → ℝ} {q : T → ℝ} (hp : IsPMF p) (hq : IsPMF q) :
    productCorner W (zeroExtend S p) (zeroExtend T q) = productCorner (restrictMAC W S T) p q := by
  have h0 := restricted_objective W S T 0 hp hq
  have h1 := restricted_objective W S T 1 hp hq
  simp only [productObjective,sub_zero,sub_self,one_mul,zero_mul,zero_add,add_zero] at h0 h1
  simp [productCorner,h0,h1,restrictMAC] at *

theorem restricted_optimal (W : Channel A B Y) (S : Finset A) (T : Finset B)
    [Nonempty S] [Nonempty T] (α : Set.Ioc (0:ℝ) 1) {p : S → ℝ} {q : T → ℝ}
    (hp : IsPMF p) (hq : IsPMF q)
    (hopt : productObjective W α.1 (zeroExtend S p) (zeroExtend T q) = weightedCapacity W α) :
    productObjective (restrictMAC W S T) α.1 p q = weightedCapacity (restrictMAC W S T) α := by
  rw [restricted_objective W S T α.1 hp hq] at hopt
  refine le_antisymm (productObjective_le_weightedCapacity _ _ hp hq) ?_
  rw [hopt]
  obtain ⟨u,v,hu,hv,he⟩ := (weightedCapacity_isGreatest_product (restrictMAC W S T) α).1
  rw [← he,← restricted_objective W S T α.1 hu hv]
  exact productObjective_le_weightedCapacity _ _ (zeroExtend_pmf _ hu) (zeroExtend_pmf _ hv)

end
end DMMAC.Genericity

