import InfoTheoryLib.Probability.Variance
import DMMACProof.Model
import Mathlib.Data.Fin.Embedding

/-! Balanced message splitting for an unordered two-user decoder. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open Classical
noncomputable section

private abbrev DistinctMessages (N : ℕ) := {p : Fin N × Fin N // p.1 ≠ p.2}

private def moveDistinct {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm (DistinctMessages N) where
  toFun p := ⟨(σ p.val.1,σ p.val.2),fun h => p.property (σ.injective h)⟩
  invFun p := ⟨(σ.symm p.val.1,σ.symm p.val.2),fun h => p.property (σ.symm.injective h)⟩
  left_inv p := Subtype.ext (by simp)
  right_inv p := Subtype.ext (by simp)

private theorem moveDistinct_transitive {N : ℕ} (p q : DistinctMessages N) :
    ∃ σ, moveDistinct σ p = q := by
  let a := Equiv.swap p.val.1 q.val.1
  have h₁ : a p.val.1 = q.val.1 := Equiv.swap_apply_left _ _
  have h₂ : q.val.1 ≠ a p.val.2 := fun h => p.property (a.injective (h₁.trans h))
  let b := Equiv.swap (a p.val.2) q.val.2
  refine ⟨a.trans b,Subtype.ext (Prod.ext ?_ ?_)⟩
  · change b (a p.val.1) = q.val.1
    rw [h₁]
    exact Equiv.swap_apply_of_ne_of_ne h₂ q.property
  · exact Equiv.swap_apply_left _ _

private def precomposePerm {N : ℕ} (τ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Equiv.Perm (Fin N)) where
  toFun σ := τ.trans σ
  invFun σ := τ.symm.trans σ
  left_inv σ := Equiv.ext (fun i => by simp)
  right_inv σ := Equiv.ext (fun i => by simp)

private theorem distinct_pair_permutation_average {N : ℕ}
    (p : DistinctMessages N) (f : DistinctMessages N → ℝ) :
    expect (uniformPMF (Equiv.Perm (Fin N))) (fun σ => f (moveDistinct σ p)) =
      expect (uniformPMF (DistinctMessages N)) f := by
  let F (q : DistinctMessages N) := ∑ σ : Equiv.Perm (Fin N), f (moveDistinct σ q)
  have he (q : DistinctMessages N) : F p = F q := by
    obtain ⟨τ,hτ⟩ := moveDistinct_transitive p q
    calc
      F p = ∑ σ : Equiv.Perm (Fin N), f (moveDistinct (precomposePerm τ σ) p) := by
        exact (Equiv.sum_comp (precomposePerm τ) (fun σ => f (moveDistinct σ p))).symm
      _ = F q := by
        apply sum_congr rfl
        intro σ _
        rw [← hτ]
        rfl
  have hsum : (Fintype.card (DistinctMessages N):ℝ)*F p =
      (Fintype.card (Equiv.Perm (Fin N)):ℝ)*∑ q, f q := by
    calc
      _ = ∑ q : DistinctMessages N, F q := by simp_rw [← he]; simp
      _ = ∑ σ : Equiv.Perm (Fin N), ∑ q : DistinctMessages N, f (moveDistinct σ q) := sum_comm
      _ = _ := by
        simp_rw [fun σ : Equiv.Perm (Fin N) => Equiv.sum_comp (moveDistinct σ) f]
        simp
  unfold expect uniformPMF
  simp_rw [one_div,← sum_mul]
  change F p*(Fintype.card (Equiv.Perm (Fin N)):ℝ)⁻¹ =
    (∑ q, f q)*(Fintype.card (DistinctMessages N):ℝ)⁻¹
  let : Nonempty (DistinctMessages N) := ⟨p⟩
  have h₁ : (Fintype.card (DistinctMessages N):ℝ) ≠ 0 := by positivity
  have h₂ : (Fintype.card (Equiv.Perm (Fin N)):ℝ) ≠ 0 := by positivity
  field_simp
  linarith only [hsum]

private theorem distinct_card (N : ℕ) :
    Fintype.card (DistinctMessages N) = N*N-N := by
  let S := (univ : Finset (Fin N)).offDiag
  let e : DistinctMessages N ≃ S :=
    { toFun := fun p => ⟨p.val, by simpa [S] using p.property⟩
      invFun := fun p => ⟨p.val,(mem_offDiag.mp p.property).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_coe]
  simp [S,offDiag_card]

private theorem distinct_expect_le_all {N : ℕ} (hN : 2 ≤ N)
    (f : Fin N × Fin N → ℝ) (hf : ∀ p, 0 ≤ f p) :
    expect (uniformPMF (DistinctMessages N)) (fun p => f p.val) ≤
      ((N:ℝ)/((N:ℝ)-1))*expect (uniformPMF (Fin N × Fin N)) f := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ)*((N:ℝ)-1) := mul_pos (by linarith) (by linarith)
  let S := (univ : Finset (Fin N)).offDiag
  let e : DistinctMessages N ≃ S :=
    { toFun := fun p => ⟨p.val, by simpa [S] using p.property⟩
      invFun := fun p => ⟨p.val,(mem_offDiag.mp p.property).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum : (∑ p : DistinctMessages N, f p.val) ≤ ∑ p : Fin N × Fin N, f p := by
    rw [← e.symm.sum_comp (fun p : DistinctMessages N => f p.val)]
    change (∑ p : S, f p.val) ≤ _
    rw [Finset.sum_coe_sort]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => hf p)
  unfold expect uniformPMF
  simp only [one_div,← sum_mul,distinct_card,Fintype.card_prod,Fintype.card_fin]
  rw [Nat.cast_sub (show N ≤ N*N by nlinarith),Nat.cast_mul]
  have hcancel : (N:ℝ)/((N:ℝ)-1)*((∑ p, f p)*((N:ℝ)*(N:ℝ))⁻¹) =
      (∑ p, f p)/((N:ℝ)*((N:ℝ)-1)) := by field_simp
  rw [hcancel,show (N:ℝ)*(N:ℝ)-N = (N:ℝ)*((N:ℝ)-1) by ring,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hsum hpos.le

private theorem castAdd_ne_natAdd {m₁ m₂ : ℕ} (i : Fin m₁) (j : Fin m₂) : Fin.castAdd m₂ i ≠ Fin.natAdd m₁ j := by
  intro h
  have h' := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  omega

private def splitPair {m₁ m₂ : ℕ} (σ : Equiv.Perm (Fin (m₁+m₂))) (a : Fin m₁ × Fin m₂) :
    DistinctMessages (m₁+m₂) :=
  ⟨(σ (Fin.castAdd m₂ a.1),σ (Fin.natAdd m₁ a.2)),fun h => castAdd_ne_natAdd a.1 a.2 (σ.injective h)⟩

private theorem split_average {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (f : Fin (m₁+m₂) × Fin (m₁+m₂) → ℝ) :
    expect (uniformPMF (Equiv.Perm (Fin (m₁+m₂)))) (fun σ =>
      expect (uniformPMF (Fin m₁ × Fin m₂)) (fun a => f (splitPair σ a).val)) =
      expect (uniformPMF (DistinctMessages (m₁+m₂))) (fun p => f p.val) := by
  let law := uniformPMF (Fin m₁ × Fin m₂)
  let U := uniformPMF (Equiv.Perm (Fin (m₁+m₂)))
  let : Nonempty (Fin m₁ × Fin m₂) := ⟨(⟨0,h₁⟩,⟨0,h₂⟩)⟩
  have he (a : Fin m₁ × Fin m₂) : expect U (fun σ => f (splitPair σ a).val) =
      expect (uniformPMF (DistinctMessages (m₁+m₂))) (fun p => f p.val) :=
    distinct_pair_permutation_average (splitPair (Equiv.refl _) a) (fun p => f p.val)
  change expect U (fun σ => expect law (fun a => f (splitPair σ a).val)) = _
  calc
    _ = expect law (fun a => expect U (fun σ => f (splitPair σ a).val)) := by
      simp only [expect,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_congr rfl fun _ _ => by ring)
    _ = _ := by
      simp only [he]
      exact expect_const (p := law) uniformPMF_isPMF _

variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- The two transmitters share an encoder. The decoder returns their messages
as a set, which can be a singleton when the messages coincide. -/
structure UnorderedAdderCode (Y : Type*) (n M : ℕ) where
  enc : Fin M → Fin n → Bool
  dec : (Fin n → Y) → Finset (Fin M)

def unorderedAdderPairError {n M : ℕ} (W : Channel Bool Bool Y) (c : UnorderedAdderCode Y n M)
    (a : Fin M × Fin M) : ℝ :=
  expect (W.blockLaw (c.enc a.1) (c.enc a.2)) (fun y => if c.dec y ≠ {a.1,a.2} then 1 else 0)

private theorem unorderedAdderPairError_nonneg {n M : ℕ}
    (W : Channel Bool Bool Y) (c : UnorderedAdderCode Y n M) (a : Fin M × Fin M) :
    0 ≤ unorderedAdderPairError W c a :=
  expect_nonneg (W.blockLaw_isPMF _ _).nonneg (fun _ => by split_ifs <;> norm_num)

private def racSplitCode {n m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (r : UnorderedAdderCode Y n (m₁+m₂))
    (σ : Equiv.Perm (Fin (m₁+m₂))) : Code Bool Bool Y n m₁ m₂ where
  enc₁ a := r.enc (σ (Fin.castAdd m₂ a))
  enc₂ b := r.enc (σ (Fin.natAdd m₁ b))
  dec y := if h : ∃ v : Fin m₁ × Fin m₂, r.dec y = {(splitPair σ v).val.1,(splitPair σ v).val.2}
    then Classical.choose h else (⟨0,h₁⟩,⟨0,h₂⟩)

private theorem racSplitCode_dec {n m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (r : UnorderedAdderCode Y n (m₁+m₂))
    (σ : Equiv.Perm (Fin (m₁+m₂))) (y : Fin n → Y) (a : Fin m₁ × Fin m₂)
    (h : r.dec y = {(splitPair σ a).val.1,(splitPair σ a).val.2}) :
    (racSplitCode h₁ h₂ r σ).dec y = a := by
  have hh : ∃ v : Fin m₁ × Fin m₂, r.dec y = {(splitPair σ v).val.1,(splitPair σ v).val.2} := ⟨a,h⟩
  simp only [racSplitCode,dif_pos hh]
  let z := Classical.choose hh
  have hz := Classical.choose_spec hh
  have hs : {(splitPair σ z).val.1,(splitPair σ z).val.2} =
      ({(splitPair σ a).val.1,(splitPair σ a).val.2} : Finset (Fin (m₁+m₂))) := hz.symm.trans h
  apply Prod.ext
  · have he : (splitPair σ z).val.1 ∈
        ({(splitPair σ a).val.1,(splitPair σ a).val.2} : Finset (Fin (m₁+m₂))) := by
      rw [← hs]
      simp
    rcases mem_insert.mp he with he | he
    · exact (Fin.castAddEmb m₂).injective (σ.injective he)
    · have hall := mem_singleton.mp he
      exact (castAdd_ne_natAdd z.1 a.2 (σ.injective hall)).elim
  · have he : (splitPair σ z).val.2 ∈
        ({(splitPair σ a).val.1,(splitPair σ a).val.2} : Finset (Fin (m₁+m₂))) := by
      rw [← hs]
      simp
    rcases mem_insert.mp he with he | he
    · exact (castAdd_ne_natAdd a.1 z.2 (σ.injective he.symm)).elim
    · exact (Fin.natAddEmb m₁).injective (σ.injective (mem_singleton.mp he))

private theorem racSplitCode_error_le {n m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (W : Channel Bool Bool Y)
    (r : UnorderedAdderCode Y n (m₁+m₂)) (σ : Equiv.Perm (Fin (m₁+m₂))) :
    (racSplitCode h₁ h₂ r σ).avgErrProb W.transition ≤
      expect (uniformPMF (Fin m₁ × Fin m₂)) (fun a => unorderedAdderPairError W r (splitPair σ a).val) := by
  rw [avgErrProb_eq_joint_error]
  unfold expect uniformPMF
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Fintype.sum_prod_type,sum_mul]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  unfold unorderedAdderPairError expect
  rw [sum_mul]
  apply sum_le_sum
  intro y _
  let e := W.blockLaw (r.enc (σ (Fin.castAdd m₂ i))) (r.enc (σ (Fin.natAdd m₁ j))) y
  have he₀ : 0 ≤ e := (W.blockLaw_isPMF _ _).nonneg y
  change (if (racSplitCode h₁ h₂ r σ).dec y ≠ (i,j) then e/((m₁:ℝ)*m₂) else 0) ≤
    (if r.dec y ≠ {(splitPair σ (i,j)).val.1,(splitPair σ (i,j)).val.2} then (1:ℝ) else 0)*
      e*(1/((m₁:ℝ)*m₂))
  by_cases h : r.dec y = {(splitPair σ (i,j)).val.1,(splitPair σ (i,j)).val.2}
  · simp [h,racSplitCode_dec h₁ h₂ r σ y (i,j) h]
  · rw [if_pos h]
    split_ifs <;> simp [div_eq_mul_inv] <;> positivity

/-- Fix a seed and assign complementary groups of the prescribed sizes.
The averaging uses each ordered pair of distinct messages equally often. -/
theorem adderRAC_split_sizes {n m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (W : Channel Bool Bool Y) {R : Type*} [Fintype R] [Nonempty R] (p : R → ℝ) (hp : IsPMF p)
    (r : R → UnorderedAdderCode Y n (m₁+m₂)) :
    ∃ c : Code Bool Bool Y n m₁ m₂,
      c.avgErrProb W.transition ≤ ((m₁+m₂:ℕ):ℝ)/(((m₁+m₂:ℕ):ℝ)-1)*
        expect p (fun s => expect (uniformPMF (Fin (m₁+m₂) × Fin (m₁+m₂)))
          (unorderedAdderPairError W (r s))) := by
  let cost (z : R × Equiv.Perm (Fin (m₁+m₂))) := expect (uniformPMF (Fin m₁ × Fin m₂))
    (fun a => unorderedAdderPairError W (r z.1) (splitPair z.2 a).val)
  let u := uniformPMF (Equiv.Perm (Fin (m₁+m₂)))
  have hU : IsPMF u := uniformPMF_isPMF
  obtain ⟨z,_,hmin⟩ := (univ : Finset (R × Equiv.Perm (Fin (m₁+m₂)))).exists_min_image cost univ_nonempty
  let C := ((m₁+m₂:ℕ):ℝ)/(((m₁+m₂:ℕ):ℝ)-1)
  have hC : 0 ≤ C := by
    have hn : (1:ℝ) ≤ ((m₁+m₂:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ m₁+m₂ by omega)
    dsimp [C]; positivity
  refine ⟨racSplitCode h₁ h₂ (r z.1) z.2,(racSplitCode_error_le h₁ h₂ W _ _).trans ?_⟩
  have hσ (s : R) : cost z ≤ expect u (fun σ => cost (s,σ)) := by
    rw [← expect_const hU (cost z)]
    exact expect_mono hU.nonneg (fun σ => hmin (s,σ) (mem_univ _))
  rw [← expect_const_mul]
  refine (le_of_eq (expect_const hp _).symm).trans (expect_mono hp.nonneg ?_)
  intro s
  let f := unorderedAdderPairError W (r s)
  refine (hσ s).trans ?_
  change expect u (fun σ => expect (uniformPMF (Fin m₁ × Fin m₂)) (fun a => f (splitPair σ a).val)) ≤ _
  rw [split_average h₁ h₂]
  exact distinct_expect_le_all (by omega) f (unorderedAdderPairError_nonneg W (r s))

/-- The Section V reduction with an even common message count. The probability
on the right averages over the shared seed and two independent uniform messages. -/
theorem adderRAC_split {n m : ℕ} (hm : 0 < m) (W : Channel Bool Bool Y)
    {R : Type*} [Fintype R] [Nonempty R] (p : R → ℝ) (hp : IsPMF p)
    (r : R → UnorderedAdderCode Y n (m+m)) :
    ∃ c : Code Bool Bool Y n m m,
      c.avgErrProb W.transition ≤ ((m+m:ℕ):ℝ)/(((m+m:ℕ):ℝ)-1)*
        expect p (fun s => expect (uniformPMF (Fin (m+m) × Fin (m+m)))
          (unorderedAdderPairError W (r s))) ∧
      2*Real.log ((m+m:ℕ):ℝ)-weightedLogSize 1 m m = Real.log 4 := by
  obtain ⟨c,hc⟩ := adderRAC_split_sizes hm hm W p hp r
  refine ⟨c,hc,?_⟩
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [show ((m+m:ℕ):ℝ) = 2*(m:ℝ) by push_cast; ring,Real.log_mul (by norm_num) hmp.ne',
    show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  unfold weightedLogSize
  ring

end
end DMMAC
