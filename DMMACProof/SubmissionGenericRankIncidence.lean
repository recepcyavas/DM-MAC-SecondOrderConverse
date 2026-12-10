import DMMACProof.SubmissionGenericRankTranslation

/-! The column-line incidence forced by a dependency in the one-use
stationarity equations (rank:annihilator and rank:lines of the companion). -/
namespace DMMAC.Genericity
noncomputable section

variable {A B O : Type*}

/-- The multiplier equations after dividing by the probabilities of two
active input symbols. All vector identities are in the free output coordinates. -/
def columnMultiplier (L : A → B → O → ℝ) (c R : B → O → ℝ)
    (x u : A → ℝ) (y v : B → ℝ) (η : O → ℝ) : Prop :=
  ∀ i j k, (x i + y j)*(L i j k-c j k)+(u i+v j)*η k = R j k

/-- Independent column translations leave the directions L(i₁,j)-L(i₀,j)
unchanged. The multiplier equations therefore force these affine lines to
pass through one common vector. -/
theorem multiplier_implies_concurrent (L : A → B → O → ℝ) (r R : B → O → ℝ)
    (Q : O → ℝ) (α : ℝ) (x u : A → ℝ) (y v : B → ℝ) (η : O → ℝ)
    (h : columnMultiplier L (fun j k => (1-α)*r j k+α*Q k) R x u y v η)
    {i₀ i₁ : A} (hd : x i₀ ≠ x i₁) :
    ∃ t : B → ℝ, ∃ C : O → ℝ, ∀ j k,
      L i₀ j k-(1-α)*r j k+t j*(L i₁ j k-L i₀ j k) = C k := by
  refine ⟨fun j => (x i₁+y j)/(x i₁-x i₀),
    fun k => α*Q k-(u i₁-u i₀)/(x i₁-x i₀)*η k,?_⟩
  intro j k
  have h₁ := h i₁ j k
  have h₀ := h i₀ j k
  have hn := sub_ne_zero.mpr (Ne.symm hd)
  field_simp [hn]
  linear_combination h₁ - h₀

/-- Within a column with two repeated x-values, only the common multiplier
can scale the corresponding difference. The right side is independent of
the column. -/
theorem multiplier_repeated_difference (L : A → B → O → ℝ) (c R : B → O → ℝ)
    (x u : A → ℝ) (y v : B → ℝ) (η : O → ℝ)
    (h : columnMultiplier L c R x u y v η) {i₀ i₁ : A} (he : x i₁ = x i₀)
    (j : B) (k : O) :
    (x i₀+y j)*(L i₁ j k-L i₀ j k) = (u i₀-u i₁)*η k := by
  have h₁ := h i₁ j k
  have h₀ := h i₀ j k
  rw [he] at h₁
  linear_combination h₁-h₀

/-- The line incidence has strictly more equations than auxiliary unknowns
for three or more active second-user symbols at the sharp threshold. -/
theorem column_incidence_codimension {a b d : ℕ} (ha : 2 ≤ a) (hb : 3 ≤ b)
    (hd : a+b-2 ≤ d) : a-1+b+d < b*d := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  have hd' : a+b+3 ≤ d := by omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hd'
  have he : 2+a-1 = 1+a := by omega
  rw [he]
  nlinarith [Nat.zero_le (a*b),Nat.zero_le (b*b),Nat.zero_le (b*d)]

end
end DMMAC.Genericity

