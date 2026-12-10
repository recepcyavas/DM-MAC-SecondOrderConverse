import DMMACProof.PartitionLabels
import DMMACProof.RectangleScales
/-! The two initial floor bins of Appendix A. -/
namespace DMMAC
open Finset
open scoped BigOperators
open Classical
noncomputable section

variable {M : Type*} [Fintype M] [DecidableEq M]

def scoreKey (L : M → Fin 2 → ℝ) (m : M) : ℤ × ℤ := (⌊L m 0⌋, ⌊L m 1⌋)

def scorePartition (L : M → Fin 2 → ℝ) : Finpartition (univ : Finset M) :=
  Finpartition.ofSetoid (Setoid.ker (scoreKey L))

theorem initialBins_card (L : M → Fin 2 → ℝ) {N : ℕ} (hN : ∀ m i, |L m i| ≤ N) :
    (scorePartition L).parts.card ≤ (2*N+1)^2 := by
  classical
  let tags := univ.image (scoreKey L)
  let fiber (v : ℤ × ℤ) := univ.filter (fun m => v = scoreKey L m)
  have he : (scorePartition L).parts = tags.image fiber := by
    unfold tags
    rw [image_image]
    change (univ.image (fun m : M => univ.filter (fun x => (Setoid.ker (scoreKey L)).r m x))) = _
    apply Finset.image_congr
    intro m _
    ext x
    simp [fiber, Setoid.ker_def]
  let I := Icc (-(N:ℤ)) (N:ℤ)
  have bounds (m : M) (i : Fin 2) : ⌊L m i⌋ ∈ I := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hN m i)
    apply mem_Icc.mpr
    constructor
    · exact Int.le_floor.mpr (by simpa using hl)
    · simpa using Int.floor_le_floor hu
  have hs : tags ⊆ I ×ˢ I := by
    rintro z hz
    obtain ⟨m,_,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨bounds m 0,bounds m 1⟩
  have hcard : I.card = 2*N+1 := by dsimp [I]; rw [Int.card_Icc]; omega
  rw [he]
  calc _ ≤ tags.card := card_image_le
       _ ≤ (I ×ˢ I).card := card_le_card hs
       _ = _ := by rw [card_product,hcard,pow_two]

theorem initialBins_entropy [Nonempty M] (L : M → Fin 2 → ℝ) {N : ℕ} (hN : ∀ m i, |L m i| ≤ N) :
    partEntropy (scorePartition L) ≤ 2*Real.log (2*(N:ℝ)+1) := by
  rw [← partition_entropy_uniform]
  have hn : 0 < (scorePartition L).parts.card := by
    have x : M := Classical.choice inferInstance
    exact card_pos.mpr ⟨(scorePartition L).part x, (scorePartition L).part_mem.2 (mem_univ _)⟩
  calc _ ≤ Real.log (Fintype.card (scorePartition L).parts) := InfoTheory.entropyRV_le_log_card InfoTheory.uniformPMF_isPMF _
       _ ≤ Real.log (((2*N+1)^2 : ℕ):ℝ) := by
         rw [Fintype.card_coe]
         apply Real.log_le_log (by exact_mod_cast hn)
         exact_mod_cast initialBins_card L hN
       _ = _ := by push_cast; rw [Real.log_pow]; norm_num

omit [Fintype M] [DecidableEq M] in
theorem cellAvg_bounds {D : Finset M} (hD : D.Nonempty) (f : M → ℝ) {a b : ℝ}
    (h : ∀ x ∈ D, a ≤ f x ∧ f x ≤ b) : a ≤ cellAvg D f ∧ cellAvg D f ≤ b := by
  have hpos : 0 < (D.card:ℝ) := by exact_mod_cast hD.card_pos
  constructor
  · apply (le_div_iff₀ hpos).2
    simpa [nsmul_eq_mul,mul_comm] using
      (sum_le_sum (s := D) (fun x hx => (h x hx).1))
  · apply (div_le_iff₀ hpos).2
    simpa [nsmul_eq_mul,mul_comm] using
      (sum_le_sum (s := D) (fun x hx => (h x hx).2))

theorem score_variation (L : M → Fin 2 → ℝ) {P : Finpartition (univ : Finset M)}
    (hP : P ≤ scorePartition L) (m : M) (i : Fin 2) :
    |L m i - cellAvg (P.part m) (fun x => L x i)| ≤ 1 := by
  let D := P.part m
  have hd : D ∈ P.parts := P.part_mem.2 (mem_univ _)
  obtain ⟨J,hJ,hsub⟩ := hP hd
  have hm : m ∈ J := hsub (P.mem_part (mem_univ _))
  have hbin (x) (hx : x ∈ D) : scoreKey L m = scoreKey L x := by
    apply (Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker (scoreKey L))).1
    change x ∈ (scorePartition L).part m
    rw [(scorePartition L).part_eq_of_mem hJ hm]
    exact hsub hx
  let a := (⌊L m i⌋ : ℤ)
  have hb (x) (hx : x ∈ D) : (a:ℝ) ≤ L x i ∧ L x i ≤ (a:ℝ)+1 := by
    have he : a = ⌊L x i⌋ := by
      fin_cases i
      · exact congrArg Prod.fst (hbin x hx)
      · exact congrArg Prod.snd (hbin x hx)
    rw [he]
    exact ⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  have hmean := cellAvg_bounds (P.nonempty_of_mem_parts hd) (fun x => L x i) hb
  have hself := hb m (P.mem_part (mem_univ _))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end DMMAC
