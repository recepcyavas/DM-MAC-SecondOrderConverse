import DMMACProof.SubmissionGenericRankLines
import DMMACProof.SubmissionGenericity
import Mathlib.MeasureTheory.Function.Jacobian

/-! General position for row-logit differences. -/
namespace DMMAC.Genericity
open InfoTheory Real MeasureTheory Finset
open scoped BigOperators
open Classical
noncomputable section

variable {A B O : Type*} [Fintype A] [Fintype B] [Fintype O]

private def probOfLogit (l : Coordinates A B O) : Coordinates A B O :=
  fun k => inverseOdds (fun o => l (k.1,o)) (some k.2)

private theorem diff_probOfLogit : Differentiable ℝ (probOfLogit (A := A) (B := B) (O := O)) := by
  apply differentiable_pi.mpr
  intro k
  change Differentiable ℝ (fun x : Coordinates A B O => exp (x k)/(1+∑ o, exp (x (k.1,o))))
  have hN : ContDiff ℝ 1 (fun x : Coordinates A B O => exp (x k)) := by fun_prop
  have hD : ContDiff ℝ 1 (fun x : Coordinates A B O => 1+∑ o, exp (x (k.1,o))) := by fun_prop
  exact (hN.div hD (fun x => by positivity)).differentiable (by norm_num)

/-- A null set in free log-odds coordinates remains null in the free
probability coordinates of a positive stochastic array. -/
theorem ae_positive_logit_lift {P : Coordinates A B O → Prop} (h : ∀ᵐ l ∂volume, P l) :
    ∀ᵐ s : Coordinates A B O ∂volume, ∀ (W : A × B → Option O → ℝ), IsChannel W →
      (∀ i y, 0 < W i y) → (∀ i o, s (i,o) = W i (some o)) →
        P (fun k => logOdds (W k.1) k.2) := by
  have hnull : volume {l | ¬ P l} = 0 := ae_iff.mp h
  have he := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    diff_probOfLogit.differentiableOn hnull
  have hev : ∀ᵐ s ∂volume, s ∉ probOfLogit '' {l | ¬ P l} := by
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using he
  filter_upwards [hev] with s hs
  intro W hW hw hcoord
  by_contra hbad
  apply hs
  refine ⟨fun k => logOdds (W k.1) k.2,hbad,?_⟩
  funext k
  exact (congrFun (inverseOdds_logOdds (hW k.1) (hw k.1)) (some k.2)).trans (hcoord _ _).symm

private def diffRows (l : Coordinates A B O) (a a' : A) (b : B) (o : O) := l ((a,b),o)-l ((a',b),o)

private theorem parallelExceptional_null (a a' : A) (b b' : B) (o o' : O)
    (ha : a ≠ a') (hb : b ≠ b') (ho : o ≠ o') :
    ∀ᵐ l : Coordinates A B O ∂volume, diffRows l a a' b o * diffRows l a a' b' o' -
      diffRows l a a' b o' * diffRows l a a' b' o ≠ 0 := by
  have hd (a a' : A) (b : B) (k : O) (z : Coordinates A B O) :
      AnalyticAt ℝ (fun l => diffRows l a a' b k) z :=
    ((ContinuousLinearMap.proj (R := ℝ) ((a,b),k)).analyticAt z).sub
      ((ContinuousLinearMap.proj (R := ℝ) ((a',b),k)).analyticAt z)
  refine Literature.mityagin _ (fun z => ((hd _ _ _ _ z).mul (hd _ _ _ _ z)).sub
    ((hd _ _ _ _ z).mul (hd _ _ _ _ z))) ?_
  refine ⟨fun k => if k=((a,b),o) ∨ k=((a,b'),o') then 1 else 0,?_⟩
  simp [diffRows,Ne.symm ha,hb,Ne.symm hb,ho,Ne.symm ho]

/-- The two ordered row differences arising from distinct columns are
linearly independent, simultaneously over all finite row choices. -/
theorem ae_logit_differences_independent {o o' : O} (ho : o ≠ o') :
    ∀ᵐ s : Coordinates A B O ∂volume, ∀ (W : A × B → Option O → ℝ), IsChannel W →
      (∀ i y, 0 < W i y) → (∀ i k, s (i,k) = W i (some k)) →
      ∀ a a' : A, ∀ b b' : B, a ≠ a' → b ≠ b' → ∀ (c d : ℝ),
      (∀ k, c*(logOdds (W (a,b)) k-logOdds (W (a',b)) k) =
        d*(logOdds (W (a,b')) k-logOdds (W (a',b')) k)) → c = 0 ∧ d = 0 := by
  apply ae_positive_logit_lift (P := fun l => ∀ a a' : A, ∀ b b' : B, a ≠ a' → b ≠ b' →
    ∀ c d : ℝ, (∀ k, c*diffRows l a a' b k = d*diffRows l a a' b' k) → c = 0 ∧ d = 0)
  refine ae_all_iff.mpr fun a => ae_all_iff.mpr fun a' =>
    ae_all_iff.mpr fun b => ae_all_iff.mpr fun b' => ?_
  by_cases ha : a=a'
  · exact Filter.Eventually.of_forall fun _ hn => (hn ha).elim
  by_cases hb : b=b'
  · exact Filter.Eventually.of_forall fun _ _ hn => (hn hb).elim
  filter_upwards [parallelExceptional_null a a' b b' o o' ha hb ho] with l hdet
  intro _ _ c d he
  have h1 := he o
  have h2 := he o'
  constructor
  · apply (mul_eq_zero.mp (show c*(diffRows l a a' b o*diffRows l a a' b' o' -
        diffRows l a a' b o'*diffRows l a a' b' o) = 0 by
      linear_combination diffRows l a a' b' o'*h1-diffRows l a a' b' o*h2)).resolve_right hdet
  · apply (mul_eq_zero.mp (show d*(diffRows l a a' b o*diffRows l a a' b' o' -
        diffRows l a a' b o'*diffRows l a a' b' o) = 0 by
      linear_combination diffRows l a a' b o'*h1-diffRows l a a' b o*h2)).resolve_right hdet

/-- For three or more second-user inputs the row multiplier on each input
vanishes at almost every positive channel, uniformly over all interior
marginals. These are the first h components of the annihilator appearing in
the bordered stationarity derivative. -/
theorem ae_stationarity_multipliers_zero {I : Type*} [Fintype I] [Nonempty I] [Nontrivial B]
    (α : ℝ) (ha : 0 < α) {o o' : O} (ho : o ≠ o')
    (hsize : Fintype.card I+Fintype.card B+Fintype.card O < Fintype.card B*Fintype.card O) :
    ∀ᵐ s : Coordinates (Option I) B O ∂volume, ∀ W : Option I × B → Option O → ℝ,
      IsChannel W → (∀ i y, 0 < W i y) → (∀ i k, s (i,k) = W i (some k)) →
      ∀ p : Option I → ℝ, IsPMF p → (∀ i, 0 < p i) →
      ∀ (R : B → O → ℝ) (Q : O → ℝ) (x u : Option I → ℝ) (y v : B → ℝ) (η : O → ℝ),
      ∑ i, p i*x i = 0 →
      columnMultiplier (fun i j => logOdds (W (i,j)))
        (fun j k => (1-α)*logOdds (mixRow p (fun i => W (i,j))) k+α*Q k) R x u y v η →
      x = 0 ∧ y = 0 := by
  filter_upwards [ae_multipliers_first_constant α ha hsize,
    ae_logit_differences_independent (A := Option I) (B := B) ho] with s hconst hind
  intro W hW hw hc p hp hpp R Q x u y v η hpc hmul
  have hx := hconst W hW hw hc hp hpp R Q x u y v η hmul
  have xz : x = 0 := by
    have hs := calc
      (∑ i, p i*x i) = ∑ i, p i*x none := sum_congr rfl fun i _ => by rw [hx i none]
      _ = x none := by rw [← sum_mul,hp.sum_eq_one,one_mul]
    funext i
    exact (hx i none).trans (hs.symm.trans hpc)
  refine ⟨xz,?_⟩
  let a : Option I := some (Classical.choice ‹Nonempty I›)
  have hna : a ≠ none := Option.some_ne_none _
  funext b
  obtain ⟨b',hbb⟩ := exists_ne b
  have he (j : B) (k : O) := multiplier_repeated_difference (fun i j => logOdds (W (i,j)))
    (fun j k => (1-α)*logOdds (mixRow p (fun i => W (i,j))) k + α*Q k)
    R x u y v η hmul (hx a none) j k
  have hd := hind W hW hw hc a none b b' hna (Ne.symm hbb) (x none+y b) (x none+y b')
    (fun k => (he b k).trans (he b' k).symm)
  simpa [xz] using hd.1

omit [Fintype O] in
/-- If two first-user multipliers coincide, generic nonparallel differences
alone force both centered multipliers to vanish. The coefficients of the
remaining nonzero rows are independent of the second-user symbol. -/
theorem repeated_multiplier_zero [Nontrivial B] (p : A → ℝ) (q : B → ℝ)
    (hpos : ∀ i, 0 < p i) (hq : IsPMF q) (L : A → B → O → ℝ) (c R : B → O → ℝ)
    (x u : A → ℝ) (y v : B → ℝ) (η : O → ℝ)
    (hx : ∑ i, p i*x i=0) (hy : ∑ j, q j*y j=0)
    (hind : ∀ a a' : A, ∀ b b' : B, a≠a' → b≠b' → ∀ m n : ℝ,
      (∀ o, m*(L a b o-L a' b o)=n*(L a b' o-L a' b' o)) → m=0 ∧ n=0)
    (hm : columnMultiplier L c R x u y v η) {a₀ a₁ : A} (ha : a₁≠a₀) (he : x a₁=x a₀) :
    x=0 ∧ y=0 := by
  have first (b : B) : x a₀+y b=0 := by
    obtain ⟨b',hb⟩ := exists_ne b
    apply (hind a₁ a₀ b b' ha (Ne.symm hb) _ _ (fun k =>
      (multiplier_repeated_difference L c R x u y v η hm he b k).trans
        (multiplier_repeated_difference L c R x u y v η hm he b' k).symm)).1
  have ha0 : x a₀=0 := by
    have hh : ∑ b, q b*y b = -x a₀ := by
      calc
        _ = ∑ b, q b*(-x a₀) := sum_congr rfl fun b _ => by
          rw [show y b = -x a₀ by linarith only [first b]]
        _ = _ := by rw [← sum_mul,hq.sum_eq_one,one_mul]
    linarith
  have hy0 : y=0 := funext fun b => by simpa only [ha0,zero_add,Pi.zero_apply] using first b
  have hrow {a : A} (hn : x a≠0) (b : B) (o : O) :
      L a b o = c b o + ((u a₀-u a)/x a)*η o := by
    have h := hm a b o
    have h0 := hm a₀ b o
    simp only [hy0,Pi.zero_apply,ha0,add_zero,zero_mul,zero_add] at h h0
    field_simp [hn]
    linear_combination h - h0
  obtain ⟨b,b',hb⟩ := exists_pair_ne B
  have atMostOne {a a' : A} (hn : x a≠0) (hn' : x a'≠0) : a=a' := by
    by_contra hne
    have h := hind a a' b b' hne hb 1 1 (fun o => by
      rw [hrow hn,hrow hn',hrow hn,hrow hn']; ring)
    exact one_ne_zero h.1
  refine ⟨?_,hy0⟩
  funext a
  by_contra h
  have hne : x a≠0 := h
  have hz : ∑ i, p i*x i=p a*x a := sum_eq_single a
    (fun i _ hi => by
      have hz : x i=0 := by
        by_contra hn
        exact hi (atMostOne hn hne)
      simp [hz])
    (by simp)
  exact (mul_ne_zero (hpos a).ne' hne) (hz.symm.trans hx)

end
end DMMAC.Genericity

