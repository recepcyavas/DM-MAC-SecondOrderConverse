import DMMACProof.InformationDensity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Column translations in the one-use rank calculation. Fix the logit
differences between the rows in a column and vary their common logit vector.
The proof computes its directional derivative and eliminates the kernel
by total variance. -/
namespace DMMAC.Genericity
open InfoTheory Real
open Finset hiding expect
noncomputable section

variable {I Y : Type*} [Fintype I] [Fintype Y]

/-- Exponential tilt of a row by a common output score. -/
def tiltRow (w h : Y → ℝ) (t : ℝ) (y : Y) :=
  w y * exp (t*h y) / expect w (fun z => exp (t*h z))

def tiltVelocity (w h : Y → ℝ) (y : Y) := w y * (h y - expect w h)

theorem tiltRow_zero (w : Y → ℝ) (hw : IsPMF w) (h : Y → ℝ) (y : Y) :
    tiltRow w h 0 y = w y := by simp [tiltRow,expect_const hw]

theorem tiltRow_derivative (w : Y → ℝ) (hw : IsPMF w) (h : Y → ℝ) (y : Y) :
    HasDerivAt (fun t => tiltRow w h t y) (tiltVelocity w h y) 0 := by
  have he (z : Y) : HasDerivAt (fun t : ℝ => w z*exp (t*h z)) (w z*h z) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (h z)).exp.const_mul (w z))
  have hden : HasDerivAt (fun t : ℝ => ∑ z, w z*exp (t*h z)) (∑ z, w z*h z) 0 :=
    HasDerivAt.fun_sum fun z _ => he z
  have hd : (∑ z, w z * exp (0*h z)) = 1 := by simp [hw.sum_eq_one]
  have der := (he y).div hden (hd.trans_ne one_ne_zero)
  convert der using 1
  · unfold tiltRow expect
    funext t
    simp only [Pi.div_apply,mul_comm]
  · unfold tiltVelocity expect
    rw [hd]
    simp only [zero_mul,exp_zero,mul_one,one_pow,div_one]
    simp only [mul_comm]
    ring

def mixRow (p : I → ℝ) (w : I → Y → ℝ) (y : Y) := ∑ i, p i*w i y
def mixVelocity (p : I → ℝ) (w : I → Y → ℝ) (h : Y → ℝ) (y : Y) :=
  ∑ i, p i*tiltVelocity (w i) h y

private theorem mixRow_pmf (p : I → ℝ) (w : I → Y → ℝ) (hp : IsPMF p) (hw : ∀ i, IsPMF (w i)) :
    IsPMF (mixRow p w) := by
  constructor
  · intro y
    exact sum_nonneg (fun i _ => mul_nonneg (hp.nonneg i) ((hw i).nonneg y))
  · unfold mixRow
    rw [sum_comm]
    simp only [← mul_sum,(hw _).sum_eq_one,mul_one,hp.sum_eq_one]

private theorem mix_expect (p : I → ℝ) (w : I → Y → ℝ) (f : Y → ℝ) :
    expect (mixRow p w) f = expect p (fun i => expect (w i) f) := by
  unfold expect mixRow
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro y _
  ring

private theorem mix_variance (p : I → ℝ) (w : I → Y → ℝ) (hp : IsPMF p)
    (hw : ∀ i, IsPMF (w i)) (h : Y → ℝ) :
    variance (mixRow p w) h = expect p (fun i => variance (w i) h) +
      variance p (fun i => expect (w i) h) := by
  rw [variance_eq (mixRow_pmf p w hp hw),mix_expect,mix_expect,variance_eq hp]
  simp_rw [variance_eq (hw _)]
  rw [expect_sub]
  ring

private theorem weighted_velocity (p : I → ℝ) (w : I → Y → ℝ) (hw : ∀ i, IsPMF (w i))
    (h : Y → ℝ) :
    ∑ y, h y*mixVelocity p w h y = expect p (fun i => variance (w i) h) := by
  simp_rw [variance_eq (hw _)]
  unfold mixVelocity tiltVelocity expect
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have hs : ∑ y, h y * (p i * (w i y * (h y - ∑ z, h z * w i z))) =
      p i * (∑ y, (h y)^2*w i y) - p i*(∑ z, h z*w i z)^2 := by
    let m := ∑ z, h z*w i z
    calc
      _ = ∑ y, (p i*((h y)^2*w i y)-p i*((h y*w i y)*m)) :=
        sum_congr rfl fun y _ => by dsimp [m]; ring
      _ = _ := by rw [sum_sub_distrib,← mul_sum,← mul_sum,← sum_mul]; dsimp [m]; ring
  calc
    _ = p i * (∑ y, (h y)^2*w i y) - p i*(∑ z, h z*w i z)^2 := hs
    _ = _ := by ring

/-- A common translation changing no column-line offset at first order is
zero (equation rank:translation in the companion). Scores are normalized to
zero at the omitted output symbol. -/
theorem translation_velocity_injective (p : I → ℝ) (w : I → Y → ℝ)
    (hp : IsPMF p) (hw : ∀ i, IsPMF (w i)) (hpos : ∀ y, 0 < mixRow p w y)
    {α : ℝ} (ha : 0 < α) (h : Y → ℝ) (y₀ : Y) (h0 : h y₀ = 0)
    (hk : ∀ y, h y = (1-α) * (mixVelocity p w h y / mixRow p w y -
      mixVelocity p w h y₀ / mixRow p w y₀)) : h = 0 := by
  let r := mixRow p w
  let v := mixVelocity p w h
  have hr := mixRow_pmf p w hp hw
  have hvSum : ∑ y, v y = 0 := by
    dsimp [v,mixVelocity]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [← mul_sum]
    have hi : ∑ y, tiltVelocity (w i) h y = 0 := by
      simp only [tiltVelocity,mul_sub,sum_sub_distrib,← sum_mul,(hw i).sum_eq_one,one_mul,expect]
      simp only [mul_comm,sub_self]
    rw [hi,mul_zero]
  have he (y : Y) : r y*h y = (1-α)*(v y-r y*(v y₀/r y₀)) := by
    conv_lhs => rw [hk y]
    dsimp [r,v]
    field_simp [(hpos y).ne',(hpos y₀).ne']
  let c := (1-α)*(v y₀/r y₀)
  have hm : expect r h = -c := by
    unfold expect
    calc
      _ = ∑ y, r y*h y := sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ y, ((1-α)*v y-r y*c) := sum_congr rfl fun y _ => by rw [he]; dsimp [c]; ring
      _ = -c := by rw [sum_sub_distrib,← mul_sum,← sum_mul,hvSum,hr.sum_eq_one]; ring
  have h2 : expect r (fun y => (h y)^2) =
      (1-α)*(∑ y, h y*v y)-c*expect r h := by
    unfold expect
    calc
      _ = ∑ y, ((1-α)*(h y*v y)-c*(h y*r y)) := by
        apply sum_congr rfl
        intro y _
        have e := congrArg (fun z => h y*z) (he y)
        change _ = (1-α)*(h y*v y)-((1-α)*(v y₀/r y₀))*(h y*r y)
        linear_combination e
      _ = _ := by rw [sum_sub_distrib,← mul_sum,← mul_sum]
  have hvar : variance r h = (1-α)*expect p (fun i => variance (w i) h) := by
    rw [variance_eq hr,h2,hm,show (∑ y, h y*v y) = _ from weighted_velocity p w hw h]
    ring
  have hnn := variance_nonneg hp.nonneg (fun i => expect (w i) h)
  have hnn' := expect_nonneg hp.nonneg (fun i => variance_nonneg (hw i).nonneg h)
  have hdec := mix_variance p w hp hw h
  change variance r h = _ at hdec
  have hsmall : α*expect p (fun i => variance (w i) h) ≤ 0 := by linarith only [hvar,hdec,hnn]
  have hezero := le_antisymm (nonpos_of_mul_nonpos_right hsmall ha) hnn'
  have hzero : variance r h = 0 := by rw [hvar,hezero,mul_zero]
  have hs (y : Y) : h y = expect r h := by
    have hb := single_le_sum (s := univ) (f := fun z => (h z-expect r h)^2*r z)
      (fun z _ => mul_nonneg (sq_nonneg _) (hpos z).le) (mem_univ y)
    change (h y-expect r h)^2*r y ≤ variance r h at hb
    rw [hzero] at hb
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_left hb (hpos y)) (sq_nonneg _)))
  funext y
  exact (hs y).trans ((hs y₀).symm.trans h0)

/-- Offset of the translated line. Adding t*h to the logits multiplies each
probability by exp(t*h) and renormalizes; the omitted coordinate has score zero. -/
def translatedOffset (p : I → ℝ) (w : I → Y → ℝ) (α : ℝ) (h : Y → ℝ) (y₀ y : Y) (t : ℝ) :=
  t*h y - (1-α)*(log (mixRow p (fun i => tiltRow (w i) h t) y) -
    log (mixRow p (fun i => tiltRow (w i) h t) y₀))

theorem translatedOffset_derivative (p : I → ℝ) (w : I → Y → ℝ) (hw : ∀ i, IsPMF (w i))
    (hpos : ∀ y, 0 < mixRow p w y) (α : ℝ) (h : Y → ℝ) (y₀ y : Y) :
    HasDerivAt (translatedOffset p w α h y₀ y)
      (h y - (1-α)*(mixVelocity p w h y/mixRow p w y - mixVelocity p w h y₀/mixRow p w y₀)) 0 := by
  have hder (j : Y) : HasDerivAt (fun t : ℝ => mixRow p (fun i => tiltRow (w i) h t) j)
      (mixVelocity p w h j) 0 :=
    HasDerivAt.fun_sum fun i _ => (tiltRow_derivative (w i) (hw i) h j).const_mul (p i)
  have hzero (j : Y) : mixRow p (fun i => tiltRow (w i) h 0) j = mixRow p w j := by
    simp only [mixRow,tiltRow_zero _ (hw _)]
  have hlog (j : Y) : HasDerivAt (fun t : ℝ => log (mixRow p (fun i => tiltRow (w i) h t) j))
      (mixVelocity p w h j / mixRow p w j) 0 := by
    simpa only [hzero] using ((hder j).log (by rw [hzero]; exact (hpos _).ne'))
  unfold translatedOffset
  convert (((hasDerivAt_id (0:ℝ)).mul_const (h y)).sub (((hlog y).sub (hlog y₀)).const_mul (1-α))) using 1 <;>
    simp [Pi.sub_def]

/-- The derivative in the independently translatable column is injective. -/
theorem translatedOffset_deriv_kernel (p : I → ℝ) (w : I → Y → ℝ)
    (hp : IsPMF p) (hw : ∀ i, IsPMF (w i)) (hpos : ∀ y, 0 < mixRow p w y)
    {α : ℝ} (ha : 0 < α) (h : Y → ℝ) (y₀ : Y) (h0 : h y₀ = 0)
    (hk : ∀ y, deriv (translatedOffset p w α h y₀ y) 0 = 0) : h = 0 := by
  apply translation_velocity_injective p w hp hw hpos ha h y₀ h0
  intro y
  have hy := hk y
  rw [(translatedOffset_derivative p w hw hpos α h y₀ y).deriv] at hy
  exact sub_eq_zero.mp hy

end
end DMMAC.Genericity

