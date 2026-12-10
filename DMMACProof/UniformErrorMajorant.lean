import DMMACProof.RectangleScales

/-! A common error sequence from convergence for every sequence of finite experiments. -/
namespace DMMAC
open Filter Topology Set
noncomputable section

/-- A uniform finite bound and a sequence statement give a deterministic
majorant valid for every experiment at the given blocklength. -/
theorem uniform_error_majorant {U : ℕ → Type*} (e : ∀ n, U n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hE : ∀ n u, 0 ≤ e n u ∧ e n u ≤ C)
    (hConv : ∀ u : ∀ n, Option (U n),
      Tendsto (fun n => (u n).elim 0 (e n)) atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n u, e n u ≤ δ n := by
  classical
  let S (n : ℕ) := Set.range (fun u : Option (U n) => u.elim 0 (e n))
  let δ (n : ℕ) := sSup (S n)
  have hS (n : ℕ) : (S n).Nonempty := ⟨0,none,rfl⟩
  have hBd (n : ℕ) : BddAbove (S n) := by
    refine ⟨C,?_⟩
    rintro _ ⟨u,rfl⟩
    cases u with
    | none => exact hC
    | some u => exact (hE n u).2
  have he (n : ℕ) : 0 ≤ δ n := le_csSup (hBd n) ⟨none,rfl⟩
  have hchoose (n : ℕ) : ∃ u : Option (U n), δ n-(1:(ℝ))/(n+1:ℝ) < u.elim 0 (e n) := by
    have hs : δ n-(1:(ℝ))/(n+1:ℝ) < sSup (S n) := by
      dsimp [δ]
      exact sub_lt_self _ (by positivity)
    obtain ⟨_,⟨u,rfl⟩,hu⟩ := exists_lt_of_lt_csSup (hS n) hs
    exact ⟨u,hu⟩
  choose u hu using hchoose
  have ht := hConv u
  have hf : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
        (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  refine ⟨δ, ?_, fun n x => le_csSup (hBd n) ⟨some x,rfl⟩⟩
  have hu' (n : ℕ) : δ n ≤ (u n).elim 0 (e n)+1/(n+1:ℝ) := by
    linarith only [hu n]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using ht.add hf) he hu'

end
end DMMAC
