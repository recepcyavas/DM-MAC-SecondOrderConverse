import DMMACProof.ChannelRowProjection

/-! Concentration of additive tables under two independent message laws. -/
namespace DMMAC
open InfoTheory
open Finset hiding expect
open scoped BigOperators InnerProductSpace
open Classical
noncomputable section

variable {M N X Z : Type*} [Fintype M] [Fintype N] [Fintype X] [Fintype Z] {n : ℕ}

private theorem table_projection {V : Type*} (u : V → Fin n → X)
    (p : Fin n → X → ℝ) (a : Fin n → X → ℝ) (m : V) :
    (∑ t, a t (u m t)) = ⟪(WithLp.toLp 2 fun i : Fin n × X => a i.1 i.2 :
      EuclideanSpace ℝ (Fin n × X)), centeredIndicatorStack u p m⟫_ℝ +
      ∑ t, ∑ x, p t x*a t x := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Fintype.sum_prod_type,
    centeredIndicatorStack,WithLp.ofLp_toLp,sub_mul,sum_sub_distrib,ite_mul]
  simp

private theorem projected_table_norm (a : Fin n → X → ℝ) (B : Fin n → ℝ)
    (h : ∀ t x, |a t x| ≤ B t) :
    ‖(WithLp.toLp 2 fun i : Fin n × X => a i.1 i.2 : EuclideanSpace ℝ (Fin n × X))‖^2 ≤
      (Fintype.card X:ℝ)*∑ t, (B t)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro t _
  calc
    _ ≤ ∑ _x : X, (B t)^2 := sum_le_sum fun x _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h t x) 2
    _ = _ := by simp

private theorem variance_add_constant {V : Type*} [Fintype V] {p : V → ℝ}
    (hp : IsPMF p) (f : V → ℝ) (c : ℝ) : variance p (fun z => f z+c) = variance p f := by
  unfold variance
  rw [expect_add,expect_const hp]
  congr 1
  funext z
  ring

/-- The bounded-function covariance estimate used for the noise variance. -/
theorem product_table_variance {μ : M → ℝ} {ν : N → ℝ} (hμ : IsPMF μ) (hν : IsPMF ν)
    (x : M → Fin n → X) (z : N → Fin n → Z) (p : Fin n → X → ℝ) (q : Fin n → Z → ℝ)
    (ψ : Fin n → X → Z → ℝ) (B : Fin n → ℝ) (hB : ∀ t a b, |ψ t a b| ≤ B t)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (h₁ : ∀ v : EuclideanSpace ℝ (Fin n × X),
      variance μ (fun m => ⟪v,centeredIndicatorStack x p m⟫_ℝ) ≤ b₁*‖v‖^2)
    (h₂ : ∀ v : EuclideanSpace ℝ (Fin n × Z),
      variance ν (fun j => ⟪v,centeredIndicatorStack z q j⟫_ℝ) ≤ b₂*‖v‖^2) :
    variance (prodDist μ ν) (fun m => ∑ t, ψ t (x m.1 t) (z m.2 t)) ≤
      ((Fintype.card X:ℝ)*b₁+(Fintype.card Z:ℝ)*b₂)*∑ t, (B t)^2 := by
  let f (m : M × N) := ∑ t, ψ t (x m.1 t) (z m.2 t)
  have hv (j : N) : variance μ (fun i => f (i,j)) ≤ b₁*((Fintype.card X:ℝ)*∑ t, (B t)^2) := by
    let a := fun t u => ψ t u (z j t)
    simp_rw [show (fun i => f (i,j)) = (fun i => ∑ t, a t (x i t)) from rfl, table_projection x p a]
    rw [variance_add_constant hμ]
    refine (h₁ _).trans (mul_le_mul_of_nonneg_left (projected_table_norm a B ?_) hb₁)
    exact fun t u => hB t u _
  have hu (i : M) : variance ν (fun j => f (i,j)) ≤ b₂*((Fintype.card Z:ℝ)*∑ t, (B t)^2) := by
    let a := fun t v => ψ t (x i t) v
    simp_rw [show (fun j => f (i,j)) = (fun j => ∑ t, a t (z j t)) from rfl,table_projection z q a]
    rw [variance_add_constant hν]
    refine (h₂ _).trans (mul_le_mul_of_nonneg_left (projected_table_norm a B ?_) hb₂)
    exact fun t v => hB t _ v
  refine (variance_prod_le_cond hμ hν f).trans ?_
  calc
    _ ≤ expect μ (fun _ => b₂*((Fintype.card Z:ℝ)*∑ t, (B t)^2)) +
        expect ν (fun _ => b₁*((Fintype.card X:ℝ)*∑ t, (B t)^2)) :=
      add_le_add (expect_mono hμ.nonneg hu) (expect_mono hν.nonneg hv)
    _ = _ := by rw [expect_const hμ,expect_const hν]; ring

end
end DMMAC
