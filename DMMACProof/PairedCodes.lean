import DMMACProof.PairedChannel
import DMMACProof.Maximum

/-! Exact relabeling of paired codes and one unused channel use. -/
namespace DMMAC

open InfoTheory Finset
open scoped BigOperators
open Classical
noncomputable section

/-- The ordinary positions for a pair indexed by `t` are `2*t` and `2*t+1`. -/
def pairTimeEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2*k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))

/-- Group successive symbols into pairs, with an exact inverse. -/
def pairWordEquiv (T : Type*) (k : ℕ) : (Fin (2*k) → T) ≃ (Fin k → T × T) where
  toFun x t := (x (pairTimeEquiv k (t,0)),x (pairTimeEquiv k (t,1)))
  invFun x i :=
    if ((pairTimeEquiv k).symm i).2 = 0 then (x ((pairTimeEquiv k).symm i).1).1
    else (x ((pairTimeEquiv k).symm i).1).2
  left_inv x := by
    funext i
    obtain ⟨⟨t,j⟩,rfl⟩ := (pairTimeEquiv k).surjective i
    simp only [Equiv.symm_apply_apply]
    fin_cases j <;> simp
  right_inv x := by
    funext t
    simp only [Equiv.symm_apply_apply,Fin.isValue,↓reduceIte,one_ne_zero]

private theorem pairWordEquiv_symm_apply_pairTime {T : Type*} {k : ℕ}
    (x : Fin k → T × T) (t : Fin k) (j : Fin 2) :
    (pairWordEquiv T k).symm x (pairTimeEquiv k (t,j)) =
      if j = 0 then (x t).1 else (x t).2 := by
  change (if ((pairTimeEquiv k).symm (pairTimeEquiv k (t,j))).2 = 0 then
    (x ((pairTimeEquiv k).symm (pairTimeEquiv k (t,j))).1).1 else
    (x ((pairTimeEquiv k).symm (pairTimeEquiv k (t,j))).1).2) = _
  rw [Equiv.symm_apply_apply]

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
  [Nonempty X₁] [Nonempty X₂] [Nonempty Y] {n k M₁ M₂ : ℕ}

theorem Channel.blockLaw_unpair (W : Channel X₁ X₂ Y) (a : Fin k → X₁ × X₁)
    (b : Fin k → X₂ × X₂) (y : Fin k → Y × Y) :
    W.blockLaw ((pairWordEquiv X₁ k).symm a) ((pairWordEquiv X₂ k).symm b)
      ((pairWordEquiv Y k).symm y) = W.paired.blockLaw a b y := by
  let f (i : Fin (2*k)) := W.transition
    ((pairWordEquiv X₁ k).symm a i,(pairWordEquiv X₂ k).symm b i) ((pairWordEquiv Y k).symm y i)
  rw [W.blockLaw_eq_prod,W.paired.blockLaw_eq_prod]
  change (∏ i, f i) = _
  rw [← (pairTimeEquiv k).prod_comp f, Fintype.prod_prod_type]
  apply prod_congr rfl
  intro t _
  rw [Fin.prod_univ_two]
  simp [f,pairWordEquiv_symm_apply_pairTime]

namespace Code

/-- Run a paired code on twice as many uses of the original channel. -/
def unpair (c : Code (X₁ × X₁) (X₂ × X₂) (Y × Y) k M₁ M₂) : Code X₁ X₂ Y (2*k) M₁ M₂ where
  enc₁ i := (pairWordEquiv X₁ k).symm (c.enc₁ i)
  enc₂ j := (pairWordEquiv X₂ k).symm (c.enc₂ j)
  dec y := c.dec (pairWordEquiv Y k y)

/-- Run an ordinary even-length code on the paired channel. -/
def pair (c : Code X₁ X₂ Y (2*k) M₁ M₂) : Code (X₁ × X₁) (X₂ × X₂) (Y × Y) k M₁ M₂ where
  enc₁ i := pairWordEquiv X₁ k (c.enc₁ i)
  enc₂ j := pairWordEquiv X₂ k (c.enc₂ j)
  dec y := c.dec ((pairWordEquiv Y k).symm y)

@[simp] theorem unpair_pair (c : Code X₁ X₂ Y (2*k) M₁ M₂) : c.pair.unpair = c := by
  cases c
  simp [pair,unpair]

@[simp] theorem pair_unpair (c : Code (X₁ × X₁) (X₂ × X₂) (Y × Y) k M₁ M₂) : c.unpair.pair = c := by
  cases c
  simp [pair,unpair]

theorem condErrProb_unpair (W : Channel X₁ X₂ Y)
    (c : Code (X₁ × X₁) (X₂ × X₂) (Y × Y) k M₁ M₂) (i : Fin M₁) (j : Fin M₂) :
    c.unpair.condErrProb W.transition i j = c.condErrProb W.paired.transition i j := by
  let e := pairWordEquiv Y k
  let f (y : Fin (2*k) → Y) :=
    if c.unpair.dec y ≠ (i,j) then W.blockLaw (c.unpair.enc₁ i) (c.unpair.enc₂ j) y else 0
  change (∑ y, f y) =
    ∑ y : Fin k → Y × Y, if c.dec y ≠ (i,j) then W.paired.blockLaw (c.enc₁ i) (c.enc₂ j) y else 0
  rw [← e.symm.sum_comp f]
  apply sum_congr rfl
  intro y _
  simp only [f,e,unpair,Equiv.apply_symm_apply,W.blockLaw_unpair]

theorem avgErrProb_unpair (W : Channel X₁ X₂ Y)
    (c : Code (X₁ × X₁) (X₂ × X₂) (Y × Y) k M₁ M₂) :
    c.unpair.avgErrProb W.transition = c.avgErrProb W.paired.transition := by
  unfold InfoTheory.MACCode.avgErrProb
  simp_rw [condErrProb_unpair W c]

theorem avgErrProb_pair (W : Channel X₁ X₂ Y) (c : Code X₁ X₂ Y (2*k) M₁ M₂) :
    c.pair.avgErrProb W.paired.transition = c.avgErrProb W.transition := by
  rw [← avgErrProb_unpair W c.pair,unpair_pair]

/-- Append a fixed symbol to each encoder and ignore the last output. -/
def appendUnused (c : Code X₁ X₂ Y n M₁ M₂) (a : X₁) (b : X₂) : Code X₁ X₂ Y (n+1) M₁ M₂ where
  enc₁ i := Fin.lastCases a (c.enc₁ i)
  enc₂ j := Fin.lastCases b (c.enc₂ j)
  dec y := c.dec (fun t => y t.castSucc)

end Code

/-- Pull out the last coordinate of a word. -/
private def lastWordEquiv (T : Type*) (k : ℕ) :
    (Fin (k+1) → T) ≃ (Fin k → T) × T where
  toFun y := (fun t => y t.castSucc,y (Fin.last k))
  invFun q := Fin.lastCases q.2 q.1
  left_inv y := by
    funext t
    induction t using Fin.lastCases <;> simp
  right_inv q := by simp

theorem Channel.blockLaw_append (W : Channel X₁ X₂ Y) (x : Fin n → X₁)
    (z : Fin n → X₂) (y : Fin n → Y) (a : X₁) (b : X₂) (v : Y) :
    W.blockLaw (Fin.lastCases a x) (Fin.lastCases b z) (Fin.lastCases v y) =
      W.blockLaw x z y*W.transition (a,b) v := by
  rw [W.blockLaw_eq_prod,W.blockLaw_eq_prod,Fin.prod_univ_castSucc]
  simp

namespace Code

theorem condErrProb_appendUnused (W : Channel X₁ X₂ Y)
    (c : Code X₁ X₂ Y n M₁ M₂) (a : X₁) (b : X₂) (i : Fin M₁) (j : Fin M₂) :
    (c.appendUnused a b).condErrProb W.transition i j = c.condErrProb W.transition i j := by
  let e := lastWordEquiv Y n
  let f (y : Fin (n+1) → Y) :=
    if (c.appendUnused a b).dec y ≠ (i,j) then
      W.blockLaw ((c.appendUnused a b).enc₁ i) ((c.appendUnused a b).enc₂ j) y else 0
  change (∑ y, f y) = ∑ y : Fin n → Y,
    if c.dec y ≠ (i,j) then W.blockLaw (c.enc₁ i) (c.enc₂ j) y else 0
  rw [← e.symm.sum_comp f,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  change (∑ x : Y, if c.dec (fun t => Fin.lastCases x y t.castSucc) ≠ (i,j) then
      W.blockLaw (Fin.lastCases a (c.enc₁ i)) (Fin.lastCases b (c.enc₂ j))
        (Fin.lastCases x y) else 0) = _
  simp only [Fin.lastCases_castSucc,Channel.blockLaw_append]
  by_cases h : c.dec y = (i,j)
  · simp [h]
  · simp only [h,ne_eq,not_false_eq_true,↓reduceIte,← mul_sum,(W.stochastic (a,b)).sum_eq_one,mul_one]

theorem avgErrProb_appendUnused (W : Channel X₁ X₂ Y)
    (c : Code X₁ X₂ Y n M₁ M₂) (a : X₁) (b : X₂) :
    (c.appendUnused a b).avgErrProb W.transition = c.avgErrProb W.transition := by
  unfold InfoTheory.MACCode.avgErrProb
  simp_rw [condErrProb_appendUnused W c a b]

end Code

theorem IsCode.unpair {W : Channel X₁ X₂ Y} {ε : ℝ}
    {c : Code (X₁ × X₁) (X₂ × X₂) (Y × Y) k M₁ M₂} (h : IsCode W.paired ε c) :
    IsCode W ε c.unpair := by
  refine ⟨Nat.mul_pos (by decide) h.blocklength_pos,h.first_size_pos,h.second_size_pos,
    h.error_pos,h.error_lt_one,?_⟩
  rw [Code.avgErrProb_unpair]
  exact h.error_le

theorem IsCode.pair {W : Channel X₁ X₂ Y} {ε : ℝ}
    {c : Code X₁ X₂ Y (2*k) M₁ M₂} (h : IsCode W ε c) :
    IsCode W.paired ε c.pair := by
  have hk : 0 < k := by
    have hlen := h.blocklength_pos
    omega
  refine ⟨hk,h.first_size_pos,h.second_size_pos,
    h.error_pos,h.error_lt_one,?_⟩
  rw [Code.avgErrProb_pair]
  exact h.error_le

theorem IsCode.appendUnused {W : Channel X₁ X₂ Y} {ε : ℝ}
    {c : Code X₁ X₂ Y n M₁ M₂} (h : IsCode W ε c) (a : X₁) (b : X₂) :
    IsCode W ε (c.appendUnused a b) := by
  refine ⟨Nat.succ_pos _,h.first_size_pos,h.second_size_pos,h.error_pos,h.error_lt_one,?_⟩
  rw [Code.avgErrProb_appendUnused]
  exact h.error_le

/-- The finite optima at an even length agree exactly. -/
theorem paired_cStar_even (W : Channel X₁ X₂ Y) (k : {k : ℕ // 0 < k})
    (ε : Set.Ioo (0:ℝ) 1) (α : Set.Ioc (0:ℝ) 1) :
    cStar W ⟨2*k.1,Nat.mul_pos (by decide) k.2⟩ ε α = cStar W.paired k ε α := by
  have hEven := cStar_isGreatest W ⟨2*k.1,Nat.mul_pos (by decide) k.2⟩ ε α
  have hPair := cStar_isGreatest W.paired k ε α
  apply le_antisymm
  · obtain ⟨M₁,M₂,c,hc,hs⟩ := hEven.1
    exact hPair.2 ⟨M₁,M₂,c.pair,hc.pair,hs⟩
  · obtain ⟨M₁,M₂,c,hc,hs⟩ := hPair.1
    exact hEven.2 ⟨M₁,M₂,c.unpair,hc.unpair,hs⟩

/-- A paired optimum is also feasible with one additional unused channel use. -/
theorem paired_cStar_le_odd (W : Channel X₁ X₂ Y) (k : {k : ℕ // 0 < k})
    (ε : Set.Ioo (0:ℝ) 1) (α : Set.Ioc (0:ℝ) 1) :
    cStar W.paired k ε α ≤ cStar W ⟨2*k.1+1,Nat.succ_pos _⟩ ε α := by
  obtain ⟨M₁,M₂,c,hc,hs⟩ := (cStar_isGreatest W.paired k ε α).1
  let a : X₁ := Classical.choice inferInstance
  let b : X₂ := Classical.choice inferInstance
  exact (cStar_isGreatest W ⟨2*k.1+1,Nat.succ_pos _⟩ ε α).2
    ⟨M₁,M₂,c.unpair.appendUnused a b,hc.unpair.appendUnused a b,hs⟩

end
end DMMAC
