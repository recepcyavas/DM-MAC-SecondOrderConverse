import DMMACProof.AdderTripleMoments
import InfoTheoryLib.Probability.IID

/-! A three-way partition that captures the main cubic term. -/
namespace DMMAC

open InfoTheory
open Finset hiding expect

noncomputable section

private theorem iid_expect_three {A : Type*} [Fintype A] {p : A → ℝ} (hp : IsPMF p)
    {n : ℕ} {i s t : Fin n} (his : i ≠ s) (hit : i ≠ t) (hst : s ≠ t)
    (f g h : A → ℝ) :
    expect (iidPMF p n) (fun x => f (x i)*g (x s)*h (x t)) =
      expect p f*expect p g*expect p h := by
  let φ (j : Fin n) (a : A) :=
    (if j=i then f a else 1)*(if j=s then g a else 1)*(if j=t then h a else 1)
  have hprod (x : Fin n → A) : (∏ j, φ j (x j)) = f (x i)*g (x s)*h (x t) := by
    simp only [φ,prod_mul_distrib,prod_ite_eq',mem_univ,if_true]
  have hφ (j : Fin n) :
      expect p (φ j) = (if j=i then expect p f else 1)*
        (if j=s then expect p g else 1)*(if j=t then expect p h else 1) := by
    by_cases hj : j=i
    · subst j
      simp [φ,his,hit]
    · by_cases hs : j=s
      · subst j
        simp [φ,hj,hst]
      · by_cases ht : j=t
        · subst j
          simp [φ,hj,hs]
        · simp [φ,hj,hs,ht,expect_const hp]
  have hv := expect_iidPMF_prod p φ
  simp only [hprod,hφ,prod_mul_distrib,prod_ite_eq',mem_univ,if_true] at hv
  exact hv

/-- The indicator of an ordered anchor, first group, and second group. -/
def separatedTriple (tag : Fin n → Fin 3) (i s t : Fin n) : ℝ :=
  if tag i=0 ∧ tag s=1 ∧ tag t=2 then 1 else 0

private theorem expect_color_indicator (a : Fin 3) :
    expect (uniformPMF (Fin 3)) (fun x => if x=a then (1:ℝ) else 0) = 1/3 := by
  simp [expect,uniformPMF,ite_mul]

private theorem separatedTriple_expect {n : ℕ} (i s t : Fin n) :
    expect (iidPMF (uniformPMF (Fin 3)) n) (fun tag => separatedTriple tag i s t) =
      if i≠s ∧ i≠t ∧ s≠t then 1/27 else 0 := by
  by_cases hi : i=s
  · subst s
    have he (tag : Fin n → Fin 3) : separatedTriple tag i i t = 0 := by
      unfold separatedTriple
      by_cases h : tag i=0 <;> simp [h]
    simp [he,expect_const (iidPMF_isPMF uniformPMF_isPMF n)]
  · by_cases ht : i=t
    · subst t
      have he (tag : Fin n → Fin 3) : separatedTriple tag i s i = 0 := by
        unfold separatedTriple
        by_cases h : tag i=0 <;> simp [h]
      simp [he,expect_const (iidPMF_isPMF uniformPMF_isPMF n)]
    · by_cases hs : s=t
      · subst t
        have he (tag : Fin n → Fin 3) : separatedTriple tag i s s = 0 := by
          unfold separatedTriple
          by_cases h : tag s=1 <;> simp [h]
        simp [he,expect_const (iidPMF_isPMF uniformPMF_isPMF n)]
      · have he (tag : Fin n → Fin 3) : separatedTriple tag i s t =
            (if tag i=0 then (1:ℝ) else 0)*(if tag s=1 then 1 else 0)*(if tag t=2 then 1 else 0) := by
          unfold separatedTriple
          split_ifs <;> simp_all
        simp_rw [he]
        have hv := iid_expect_three uniformPMF_isPMF hi ht hs
          (fun x : Fin 3 => if x=0 then (1:ℝ) else 0)
          (fun x : Fin 3 => if x=1 then (1:ℝ) else 0)
          (fun x : Fin 3 => if x=2 then (1:ℝ) else 0)
        rw [hv,expect_color_indicator,expect_color_indicator,expect_color_indicator]
        norm_num [hi,ht,hs]

/-- Some deterministic three-way partition captures at least its average
under independent uniform assignment of positions. -/
theorem exists_separatedTriple_sum {n : ℕ} (F : Fin n → Fin n → Fin n → ℝ) :
    ∃ tag : Fin n → Fin 3,
      (1/27:ℝ) * (∑ i, ∑ s, ∑ t, if i≠s ∧ i≠t ∧ s≠t then F i s t else 0) ≤
        ∑ i, ∑ s, ∑ t, F i s t*separatedTriple tag i s t := by
  let G (tag : Fin n → Fin 3) := ∑ i, ∑ s, ∑ t, F i s t*separatedTriple tag i s t
  let p := iidPMF (uniformPMF (Fin 3)) n
  have hp : IsPMF p := iidPMF_isPMF uniformPMF_isPMF n
  have h : expect p G =
      (1/27:ℝ) * (∑ i, ∑ s, ∑ t, if i≠s ∧ i≠t ∧ s≠t then F i s t else 0) := by
    simp only [G]
    simp_rw [expect_sum,expect_const_mul,p,separatedTriple_expect,mul_sum]
    repeat' (apply sum_congr rfl; intro _ _)
    split_ifs <;> ring
  classical
  obtain ⟨u,_,hu⟩ := exists_max_image (univ : Finset (Fin n → Fin 3)) G univ_nonempty
  refine ⟨u,?_⟩
  change _ ≤ G u
  rw [← h,← expect_const hp (G u)]
  exact expect_mono hp.nonneg fun v => hu v (mem_univ v)

end
end DMMAC
