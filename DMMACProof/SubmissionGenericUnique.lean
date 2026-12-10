import DMMACProof.ConverseChannel
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Injectivity of the second-user output map

For almost every channel at the sharp output-alphabet threshold, the map
from the second marginal to the output is injective for every first marginal.
The construction below uses a different polynomial chart for each choice of
nonzero coordinates of the two factors in a rank-one kernel vector.
-/

namespace DMMAC.Genericity
open Finset MeasureTheory Filter
open scoped BigOperators MeasureTheory NNReal
open Classical
noncomputable section

/-- A lower-dimensional differentiable parametrization has null image in the
free real coordinates. The dimension and absolute-continuity facts come from mathlib. -/
theorem volume_range_zero_of_card_lt {I J : Type*} [Fintype I] [Fintype J]
    (f : (I → ℝ) → (J → ℝ)) (hf : Differentiable ℝ f) (h : Fintype.card I < Fintype.card J) :
    volume (Set.range f) = 0 := by
  let d := Module.finrank ℝ (J → ℝ)
  apply (Measure.absolutelyContinuous_isAddHaarMeasure volume (Measure.hausdorffMeasure d))
  apply hausdorffMeasure_of_dimH_lt (d := (d : ℝ≥0))
  refine hf.dimH_range_le.trans_lt ?_
  simp only [d, Module.finrank_pi]
  exact_mod_cast h

variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O]

private abbrev Other (i : A) := {u : A // u ≠ i}
private abbrev Others (j k : B) := {v : B // v ≠ j ∧ v ≠ k}
private abbrev Free (i : A) (j k : B) (O : Type*) :=
  (Other (i,j) × O) ⊕ (Other i ⊕ Others j k)

private theorem card_other (i : A) : Fintype.card (Other i) = Fintype.card A - 1 := by
  simp [Other]

private theorem card_others (j k : B) (hjk : j ≠ k) :
    Fintype.card (Others j k) = Fintype.card B - 2 := by
  let S : Finset B := {j,k}
  have hc : Fintype.card (Others j k) = Sᶜ.card := by
    apply Fintype.card_of_subtype
    intro x
    simp [S]
  simp [hc, card_compl, S, hjk]
  omega

private def firstFactor (i : A) (p : Other i → ℝ) (a : A) : ℝ :=
  if h : a = i then 1 else p ⟨a,h⟩

private def secondFactor (j k : B) (z : Others j k → ℝ) (b : B) : ℝ :=
  if hb : b = j then 1 else if hbk : b = k then -1 - ∑ l, z l else z ⟨b,hb,hbk⟩

private def recoverRow (i : A) (j k : B) (t : Free i j k O → ℝ) : ((A × B) × O) → ℝ :=
  fun m => if hr : m.1 = (i,j) then
    -∑ r : Other (i,j), firstFactor i (fun a => t (.inr (.inl a))) r.val.1 *
      secondFactor j k (fun b => t (.inr (.inr b))) r.val.2 * t (.inl (r,m.2))
  else t (.inl (⟨m.1,hr⟩,m.2))

private theorem recoverRow_differentiable (i : A) (j k : B) (hjk : j ≠ k) :
    Differentiable ℝ (recoverRow (O := O) i j k) := by
  apply differentiable_pi.mpr
  intro m
  simp only [recoverRow]
  split_ifs
  · apply Differentiable.neg
    apply Differentiable.fun_sum
    intro r _
    by_cases h₁ : r.val.1 = i <;> by_cases h₂ : r.val.2 = j <;> by_cases h₃ : r.val.2 = k <;>
      simp only [firstFactor, secondFactor, h₁, h₂, h₃, hjk.symm, ↓reduceDIte] <;> fun_prop
  · fun_prop

private theorem recoverRow_volume (i : A) (j k : B) (hjk : j ≠ k)
    (hcard : Fintype.card A + Fintype.card B ≤ Fintype.card O + 2) :
    volume (Set.range (recoverRow (O := O) i j k)) = 0 := by
  apply volume_range_zero_of_card_lt _ (recoverRow_differentiable i j k hjk)
  have ha : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨i⟩
  have hb : 2 ≤ Fintype.card B := Fintype.one_lt_card_iff.mpr ⟨j,k,hjk⟩
  have hab : 0 < Fintype.card A * Fintype.card B := by positivity
  have hprod := Nat.sub_add_cancel (Nat.succ_le_of_lt hab)
  have expand : (Fintype.card A * Fintype.card B - 1) * Fintype.card O + Fintype.card O =
      Fintype.card A * Fintype.card B * Fintype.card O := by
    simpa only [Nat.add_mul, Nat.one_mul] using congrArg (· * Fintype.card O) hprod
  simp only [Free, Fintype.card_sum, Fintype.card_prod, card_other, card_others j k hjk]
  have er := card_other (i,j)
  rw [Fintype.card_prod] at er
  calc
    _ = (Fintype.card A * Fintype.card B - 1) * Fintype.card O +
        (Fintype.card A-1+(Fintype.card B-2)) := by
          convert congrArg (fun n => n * Fintype.card O + (Fintype.card A-1+(Fintype.card B-2))) er using 1
          congr!
    _ < _ := by omega

private theorem split_one {I : Type*} [Fintype I] (i : I) (f : I → ℝ) :
    f i + ∑ r : Other i, f r.val = ∑ r, f r := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun r => r = i) f
  rw [← Finset.sum_subtype {i} (by simp) f] at he
  simpa using he

private theorem split_two (j k : B) (hjk : j ≠ k) (f : B → ℝ) :
    f j + f k + ∑ r : Others j k, f r.val = ∑ r, f r := by
  let S : Finset B := {j,k}
  have er : ∑ r : Others j k, f r.val = ∑ r ∈ Sᶜ, f r :=
    (Finset.sum_subtype Sᶜ (by simp [S]) f).symm
  rw [er, ← Finset.sum_add_sum_compl S f]
  simp [S, hjk]

omit [Fintype O] in
private theorem kernel_mem_chart (x : ((A × B) × O) → ℝ) (i : A) (j k : B)
    (hjk : j ≠ k) (p : A → ℝ) (z : B → ℝ) (hi : p i = 1) (hj : z j = 1)
    (hz : ∑ b, z b = 0)
    (hzero : ∀ o, ∑ r : A × B, p r.1 * z r.2 * x (r,o) = 0) :
    x ∈ Set.range (recoverRow (O := O) i j k) := by
  let t : Free i j k O → ℝ := Sum.elim (fun ro => x (ro.1.val,ro.2))
    (Sum.elim (fun a => p a.val) (fun b => z b.val))
  refine ⟨t, ?_⟩
  have hp (a : A) : firstFactor i (fun r => t (.inr (.inl r))) a = p a := by
    by_cases h : a = i <;> simp [firstFactor,t,h,hi]
  have hs (b : B) : secondFactor j k (fun r => t (.inr (.inr r))) b = z b := by
    by_cases h : b = j
    · simp [secondFactor,h,hj]
    by_cases h' : b = k
    · subst b
      have e := split_two j k hjk z
      rw [hj, hz] at e
      simp only [secondFactor, dite_eq_right hjk.symm, dite_eq_left rfl, t, Sum.elim_inr]
      linarith
    · simp [secondFactor, h,h',t]
  funext ro
  obtain ⟨r,o⟩ := ro
  by_cases hr : r = (i,j)
  · subst r
    have e := split_one (i,j) (fun r => p r.1 * z r.2 * x (r,o))
    rw [hzero o] at e
    simp only [hi,hj,one_mul] at e
    simp only [recoverRow, dite_eq_left rfl, hp, hs, t, Sum.elim_inl]
    convert (eq_neg_of_add_eq_zero_left e).symm using 1
    congr!
  · simp [recoverRow, hr, t]

/-- For almost every array of free row coordinates, no nonzero rank-one
array `p ⊗ z` whose second factor sums to zero annihilates all outputs.
The first factor may lie on any face of the first input simplex. -/
theorem ae_no_rankOne_zeroSum (hcard : Fintype.card A + Fintype.card B ≤ Fintype.card O + 2) :
    ∀ᵐ x : ((A × B) × O) → ℝ ∂volume, ∀ (p : A → ℝ) (z : B → ℝ),
      (∑ b, z b = 0) → (∀ o, ∑ r : A × B, p r.1*z r.2*x (r,o) = 0) →
      p = 0 ∨ z = 0 := by
  have avoid (i : A) (j k : B) : ∀ᵐ x : ((A × B) × O) → ℝ ∂volume,
      j ≠ k → x ∉ Set.range (recoverRow (O := O) i j k) := by
    by_cases h : j = k
    · exact Filter.Eventually.of_forall fun _ hn => (hn h).elim
    have hn := recoverRow_volume (O := O) i j k h hcard
    have e : ∀ᵐ x ∂volume, x ∉ Set.range (recoverRow (O := O) i j k) := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hn
    exact e.mono fun _ hx _ => hx
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ae_all_iff.mpr (avoid i j)))]
    with x hx
  intro p z hz hzero
  by_contra! h
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! hn
    exact h.1 (funext hn)
  obtain ⟨j,hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! hn
    exact h.2 (funext hn)
  obtain ⟨k,hk⟩ : ∃ k, j ≠ k := by
    by_contra! hn
    have e : ∑ b, z b = z j := sum_eq_single j (fun b _ hbj => (hbj (hn b).symm).elim) (by simp)
    exact hj (e.symm.trans hz)
  apply hx i j k hk
  apply kernel_mem_chart x i j k hk (fun a => p a / p i) (fun b => z b / z j)
    (div_self hi) (div_self hj)
  · rw [← sum_div, hz, zero_div]
  · intro o
    calc
      _ = (∑ r : A × B, p r.1*z r.2*x (r,o)) / (p i * z j) := by
        rw [Finset.sum_div]
        exact sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [hzero, zero_div]

/-- The first preliminary in the proof of generic uniqueness. For each first
input law, the second law is identified by the free output coordinates. -/
theorem ae_output_injective_in_second
    (hcard : Fintype.card A + Fintype.card B ≤ Fintype.card O + 2) :
    ∀ᵐ x : ((A × B) × O) → ℝ ∂volume, ∀ (p : A → ℝ) (q q' : B → ℝ),
      InfoTheory.IsPMF p → InfoTheory.IsPMF q → InfoTheory.IsPMF q' →
      (∀ o, ∑ r : A × B, p r.1*q r.2*x (r,o) =
        ∑ r : A × B, p r.1*q' r.2*x (r,o)) → q = q' := by
  filter_upwards [ae_no_rankOne_zeroSum hcard] with x hx
  intro p q q' hp hq hq' he
  have hz : ∑ b, (q b-q' b) = 0 := by rw [sum_sub_distrib,hq.sum_eq_one,hq'.sum_eq_one,sub_self]
  have hkernel (o : O) : ∑ r : A × B, p r.1*(q r.2-q' r.2)*x (r,o) = 0 := by
    simp only [mul_sub, sub_mul, sum_sub_distrib, he o, sub_self]
  rcases hx p _ hz hkernel with h | h
  · have e := hp.sum_eq_one
    simp [h] at e
  · exact funext fun b => sub_eq_zero.mp (congrFun h b)

end
end DMMAC.Genericity

