import DMMACProof.AdderTriplePartition

/-! The positive term extracted by the three-way partition in Lemma 14. -/
namespace DMMAC

open Finset
noncomputable section

variable {I : Type*} [Fintype I]

def adderRowSquare (K : I → I → ℝ) (i : I) : ℝ := ∑ s, (K i s)^2

def adderRowProductEnergy (K L : I → I → ℝ) : ℝ :=
  ∑ i, adderRowSquare K i * adderRowSquare L i

def adderPairProductSquares (K L : I → I → ℝ) : ℝ :=
  ∑ i, ∑ s, (K i s * L i s)^2

def adderTripleTerm (K L : I → I → ℝ) (i s t : I) : ℝ :=
  K i s*L i t*(K i s*L i t + K i t*L i s)

variable [DecidableEq I]

private theorem adderTriple_per_row (K L : I → I → ℝ) (i : I) :
    (∑ s, ∑ t, if s≠t then adderTripleTerm K L i s t else 0) =
      adderRowSquare K i * adderRowSquare L i +
        (∑ s, K i s*L i s)^2 - 2*(∑ s, (K i s*L i s)^2) := by
  have hdrop (s : I) :
      (∑ t, if s≠t then adderTripleTerm K L i s t else 0) =
        (∑ t, adderTripleTerm K L i s t) - adderTripleTerm K L i s s := by
    calc
      _ = (∑ t, (adderTripleTerm K L i s t -
          (if t=s then adderTripleTerm K L i s t else 0))) := by
        apply sum_congr rfl
        intro t _
        by_cases h : t=s
        · subst t; simp
        · simp [h,Ne.symm h]
      _ = _ := by rw [sum_sub_distrib]; simp
  simp_rw [hdrop,sum_sub_distrib]
  have hdiag : (∑ s, adderTripleTerm K L i s s) = 2*(∑ s, (K i s*L i s)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    unfold adderTripleTerm
    ring
  rw [hdiag]
  congr 1
  unfold adderRowSquare
  have hsum (s t : I) : adderTripleTerm K L i s t =
      (K i s)^2*(L i t)^2 + (K i s*L i s)*(K i t*L i t) := by
    unfold adderTripleTerm
    ring
  simp_rw [hsum,sum_add_distrib]
  rw [pow_two]
  simp only [mul_sum,sum_mul]
  congr 1 <;> exact sum_comm

/-- Equation (triple_main) for the matrices with zero diagonal. -/
theorem adderTriple_sum (K L : I → I → ℝ)
    (hK : ∀ i, K i i = 0) (hL : ∀ i, L i i = 0) :
    (∑ i, ∑ s, ∑ t, if i≠s ∧ i≠t ∧ s≠t then adderTripleTerm K L i s t else 0) =
      adderRowProductEnergy K L + (∑ i, (∑ s, K i s*L i s)^2) -
      2*adderPairProductSquares K L := by
  have hmask (i s t : I) :
      (if i≠s ∧ i≠t ∧ s≠t then adderTripleTerm K L i s t else 0) =
        if s≠t then adderTripleTerm K L i s t else 0 := by
    by_cases hs : i=s
    · subst s
      simp [adderTripleTerm,hK]
    · by_cases ht : i=t
      · subst t
        simp [adderTripleTerm,hL]
      · simp [hs,ht]
  simp_rw [hmask,adderTriple_per_row,sum_sub_distrib,sum_add_distrib,← mul_sum,
    adderRowProductEnergy,adderPairProductSquares]

/-- The deterministic main term of the selected cubic statistic. -/
theorem exists_adderTriple_main {n : ℕ} (K L : Fin n → Fin n → ℝ)
    (hK : ∀ i, K i i = 0) (hL : ∀ i, L i i = 0) :
    ∃ tag : Fin n → Fin 3,
      (adderRowProductEnergy K L - 2*adderPairProductSquares K L)/27 ≤
        ∑ i, ∑ s, ∑ t, adderTripleTerm K L i s t*separatedTriple tag i s t := by
  obtain ⟨tag,h⟩ := exists_separatedTriple_sum (adderTripleTerm K L)
  rw [adderTriple_sum K L hK hL] at h
  refine ⟨tag,?_⟩
  have h₀ : 0 ≤ ∑ i, (∑ s, K i s*L i s)^2 := sum_nonneg fun i _ => sq_nonneg _
  linarith only [h,h₀]

/-- The two Cauchy--Schwarz bounds in (Pi), in squared form. -/
theorem adder_abs_cov_products_sq_le (K L : I → I → ℝ) :
    (∑ i, ∑ s, |K i s*L i s|)^2 ≤ (Fintype.card I:ℝ) * adderRowProductEnergy K L := by
  let R (i : I) := ∑ s, |K i s*L i s|
  have h (i : I) : R i ^ 2 ≤ adderRowSquare K i * adderRowSquare L i := by
    simpa [R,abs_mul,sq_abs,adderRowSquare] using
      sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun s => |K i s|) (fun s => |L i s|)
  calc
    (∑ i, ∑ s, |K i s*L i s|)^2 ≤ (Fintype.card I:ℝ)*(∑ i, R i^2) := by
      simpa [R] using sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun _ => (1:ℝ)) R
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

end
end DMMAC
