import DMMACProof.SubmissionBinaryRankPlane
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Directional derivatives and second-order coefficients of the score map -/
namespace DMMAC.Genericity.BinaryPlane
open Filter Topology Finset
open scoped BigOperators
open Classical
noncomputable section

def gradCore (α X S a b : ℝ) :=
  a*(Real.log (1+X)-(1-α)*Real.log (1+S)) + a - (1-α)*(1+X)*b/(1+S)

private theorem core_derivative {X S : ℝ → ℝ} {x : ℝ}
    {A B : ℝ} (hX : HasDerivAt X A x) (hS : HasDerivAt S B x)
    (h₁ : 1+X x≠0) (h₂ : 1+S x≠0) (c : ℝ) :
    HasDerivAt (fun z => (1+X z)*(Real.log (1+X z)-(1-c)*Real.log (1+S z)))
      (gradCore c (X x) (S x) A B) x := by
  have hU := hX.const_add 1
  have hT := hS.const_add 1
  have h := hU.mul ((hU.log h₁).sub ((hT.log h₂).const_mul (1-c)))
  convert h using 1
  unfold gradCore
  simp only [Pi.sub_apply]
  field_simp
  ring

private theorem gradCore_derivative_zero (α a b : ℝ) {X S : ℝ → ℝ} {A B : ℝ}
    (hX : HasDerivAt X A 0) (hS : HasDerivAt S B 0) (h₁ : X 0=0) (h₂ : S 0=0) :
    HasDerivAt (fun z => gradCore α (X z) (S z) a b)
      (a*A-(1-α)*(a*B+A*b-b*B)) 0 := by
  have hU := hX.const_add 1
  have hT := hS.const_add 1
  have hu : 1+X 0 ≠ 0 := by simp [h₁]
  have ht : 1+S 0 ≠ 0 := by simp [h₂]
  have h := ((((hU.log hu).sub ((hT.log ht).const_mul (1-α))).const_mul a).add_const a).sub
    (((hU.const_mul (1-α)).mul_const b).div hT ht)
  convert h using 1 <;> first | rfl | (funext z; rfl) |
    (simp only [gradCore,Pi.add_apply,Pi.sub_apply,h₁,h₂,add_zero,mul_one,one_mul,div_one,one_pow]; ring)

def atDir (v a : V) (t : ℝ) : V := fun k => v k+t*a k

theorem linearInput_line (s t lam mu : ℝ) (v a : V) (h : ℝ) (i j) :
    linearInput s t lam mu (atDir v a h) i j =
      linearInput s t lam mu v i j+h*linearInput s t lam mu a i j := by
  unfold linearInput atDir
  ring

theorem linearColumn_line (t mu : ℝ) (v a : V) (h : ℝ) (j) :
    linearColumn t mu (atDir v a h) j = linearColumn t mu v j+h*linearColumn t mu a j := by
  unfold linearColumn atDir
  ring

def grad (s t lam mu α : ℝ) (v a : V) : V := fun r => average s t fun i j =>
  (if r=0 then score s i else score t j) * gradCore α
    (linearInput s t lam mu v i j) (linearColumn t mu v j)
    (linearInput s t lam mu a i j) (linearColumn t mu a j)

private theorem average_deriv {f : ℝ → BIndex → BIndex → ℝ} (s t x : ℝ) (f' : BIndex → BIndex → ℝ)
    (h : ∀ i j, HasDerivAt (fun z => f z i j) (f' i j) x) :
    HasDerivAt (fun z => average s t (f z)) (average s t f') x :=
  HasDerivAt.fun_sum (u := univ) fun i _ => HasDerivAt.fun_sum (u := univ) fun j _ =>
    (h i j).const_mul (law s i*law t j)

private theorem affine_deriv (c d x : ℝ) : HasDerivAt (fun z : ℝ => c+z*d) d x := by
  simpa only [one_mul,id_eq] using ((hasDerivAt_id x).mul_const d).const_add c

private theorem point_zero (v a : V) : atDir v a 0 = v := by funext i; simp [atDir]

theorem phi_line_derivative (s t lam mu α : ℝ) (hs : 0<s) (v a : V) (x : ℝ)
    (hpos : positiveTable s t lam mu (atDir v a x)) (r : Fin 2) :
    HasDerivAt (fun h => phi s t lam mu α (atDir v a h) r)
      (grad s t lam mu α (atDir v a x) a r) x := by
  change HasDerivAt (fun h => average s t (fun i j => _)) (average s t _) x
  apply average_deriv
  intro i j
  simp only [linearInput_line,linearColumn_line] at *
  have hi := (core_derivative (X := fun h => linearInput s t lam mu v i j + h*linearInput s t lam mu a i j)
    (S := fun h => linearColumn t mu v j + h*linearColumn t mu a j)
    (affine_deriv _ _ _) (affine_deriv _ _ _)
    (by simpa only [linearInput_line] using (hpos i j).ne')
    (by simpa only [linearColumn_line] using (positive_column hs hpos j).ne') α).const_mul
    (if r=0 then score s i else score t j)
  convert hi using 1 <;> first | rfl | (funext; ring) | ring

theorem grad_at_zero_derivative (s t lam mu α : ℝ) (a b : V) (r : Fin 2) :
    HasDerivAt (fun h => grad s t lam mu α (atDir 0 b h) a r)
      (hessian s t lam mu α a b r) 0 := by
  change HasDerivAt (fun h => average s t (fun i j => _)) (average s t _) 0
  apply average_deriv
  intro i j
  have h₁ : linearInput s t lam mu 0 i j=0 := by simp [linearInput]
  have h₂ : linearColumn t mu 0 j=0 := by simp [linearColumn]
  have h := (gradCore_derivative_zero α (linearInput s t lam mu a i j) (linearColumn t mu a j)
    (X := fun h => linearInput s t lam mu 0 i j+h*linearInput s t lam mu b i j)
    (S := fun h => linearColumn t mu 0 j+h*linearColumn t mu b j)
    (affine_deriv _ _ _) (affine_deriv _ _ _) (by simp [h₁]) (by simp [h₂])).const_mul
    (if r=0 then score s i else score t j)
  simpa only [linearInput_line,linearColumn_line] using h

private theorem positive_near_zero (s t lam mu : ℝ) (b : V) :
    ∀ᶠ x : ℝ in 𝓝 0, positiveTable s t lam mu (atDir 0 b x) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have he : 0 < 1+linearInput s t lam mu (atDir 0 b 0) i j := by simp [point_zero,linearInput]
  have hc : ContinuousAt (fun x : ℝ => 1+linearInput s t lam mu (atDir 0 b x) i j) 0 := by
    simp only [linearInput_line]
    fun_prop
  exact hc.eventually (lt_mem_nhds he)

theorem phi_zero (s t lam mu α : ℝ) : phi s t lam mu α 0 = 0 := by
  funext r
  simp [phi,average,linearInput,linearColumn]

private theorem normalized_linear_limit {f : ℝ → ℝ} {d : ℝ} (h : HasDerivAt f d 0) :
    Tendsto (fun t => (f t-f 0)/t) (𝓝[>] (0:ℝ)) (𝓝 d) := by
  have he : slope f 0 = (fun t => (f t-f 0)/t) := by
    funext t
    simp [slope_def_field]
  rw [← he]
  exact (hasDerivAt_iff_tendsto_slope_left_right.mp h).2

private theorem normalized_second_limit {f g : ℝ → ℝ} {d : ℝ} (h₀ : f 0=0)
    (hc : ContinuousAt f 0) (hd : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt f (g t) t)
    (hg : HasDerivAt g d 0) :
    Tendsto (fun t => (f t - t*g 0)/t^2) (𝓝[>] (0:ℝ)) (𝓝 (d/2)) := by
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt (fun x => f x-x*g 0) (g t-g 0) t :=
    hd.mono fun t h => by simpa only [one_mul,id_eq,Pi.sub_def] using h.sub ((hasDerivAt_id t).mul_const (g 0))
  have hsq (t : ℝ) : HasDerivAt (fun x : ℝ => x^2) (2*t) t := by
    simpa only [Pi.pow_def,id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using (hasDerivAt_id t).pow 2
  apply HasDerivAt.lhopital_zero_nhdsGT he (Filter.Eventually.of_forall hsq)
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with t ht
    exact mul_ne_zero (by norm_num) ht.ne'
  · have h : ContinuousAt (fun x : ℝ => f x-x*g 0) 0 := hc.sub (continuousAt_id.mul continuousAt_const)
    simpa only [h₀,zero_mul,sub_zero] using (h.continuousWithinAt (s := Set.Ioi 0)).tendsto
  · have hh : ContinuousAt (fun x : ℝ => x^2) 0 := by fun_prop
    simpa using (hh.continuousWithinAt (s := Set.Ioi (0:ℝ))).tendsto
  · convert (normalized_linear_limit hg).div_const 2 using 1
    funext x
    ring

theorem phi_axis_second_limit (s t lam mu α : ℝ) (hs : 0<s) (b : V) (r : Fin 2) :
    Tendsto (fun x => (phi s t lam mu α (atDir 0 b x) r-x*grad s t lam mu α 0 b r)/x^2)
      (𝓝[>] (0:ℝ)) (𝓝 (hessian s t lam mu α b b r / 2)) := by
  have hz := positive_near_zero s t lam mu b
  have hd : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt (fun u => phi s t lam mu α (atDir 0 b u) r)
      (grad s t lam mu α (atDir 0 b x) b r) x :=
    (hz.filter_mono nhdsWithin_le_nhds).mono fun x hx => phi_line_derivative _ _ _ _ _ hs _ _ x hx r
  have hc := phi_line_derivative s t lam mu α hs 0 b 0 (by simp [point_zero,positiveTable,linearInput]) r
  simpa only [point_zero] using normalized_second_limit
    (f := fun x => phi s t lam mu α (atDir 0 b x) r)
    (g := fun x => grad s t lam mu α (atDir 0 b x) b r)
    (by simp [point_zero,phi_zero]) hc.continuousAt hd (grad_at_zero_derivative s t lam mu α b b r)

theorem grad_axis_first_limit (s t lam mu α : ℝ) (a b : V) (r : Fin 2) :
    Tendsto (fun x => (grad s t lam mu α (atDir 0 b x) a r - grad s t lam mu α 0 a r)/x)
      (𝓝[>] (0:ℝ)) (𝓝 (hessian s t lam mu α a b r)) := by
  simpa only [point_zero] using normalized_linear_limit (grad_at_zero_derivative s t lam mu α a b r)

end
end DMMAC.Genericity.BinaryPlane

