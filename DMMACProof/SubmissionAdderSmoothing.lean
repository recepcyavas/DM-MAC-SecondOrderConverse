import DMMACProof.MACSmoothedNeighborhood
import DMMACProof.OptimalFace
import InfoTheoryLib.RelativeEntropy.Pinsker

/-! The normalized-maximum reference of Section V, equation (smooth).
All statements allow zero probabilities. -/
namespace DMMAC.Submission
open InfoTheory Real
open Finset hiding expect
noncomputable section

variable {T : Type*} [Fintype T]

def floorMass (c : ℝ) (p s : T → ℝ) := ∑ i, max (p i) (c*s i)

def floorPMF (c : ℝ) (p s : T → ℝ) (i : T) := max (p i) (c*s i) / floorMass c p s

theorem floorMass_bounds {c : ℝ} (hc : 0 ≤ c) {p s : T → ℝ} (hp : IsPMF p) (hs : IsPMF s) :
    1 ≤ floorMass c p s ∧ floorMass c p s ≤ 1+c := by
  constructor
  · rw [← hp.sum_eq_one]
    exact sum_le_sum (fun i _ => le_max_left _ _)
  · calc
      _ ≤ ∑ i, (p i + c*s i) := sum_le_sum (fun i _ => max_le
        (le_add_of_nonneg_right (mul_nonneg hc (hs.nonneg i)))
        (le_add_of_nonneg_left (hp.nonneg i)))
      _ = 1+c := by rw [sum_add_distrib,← mul_sum,hp.sum_eq_one,hs.sum_eq_one,mul_one]

theorem floorPMF_isPMF {c : ℝ} (hc : 0 ≤ c) {p s : T → ℝ} (hp : IsPMF p) (hs : IsPMF s) :
    IsPMF (floorPMF c p s) := by
  have hm := zero_lt_one.trans_le (floorMass_bounds hc hp hs).1
  constructor
  · intro i
    exact div_nonneg ((hp.nonneg i).trans (le_max_left _ _)) hm.le
  · simp only [floorPMF,← sum_div]
    exact div_self hm.ne'

theorem floorPMF_eq {p s : T → ℝ} (c : ℝ) (hp : IsPMF p) (h : ∀ i, c*s i ≤ p i) :
    floorPMF c p s = p := by
  funext i
  simp only [floorPMF,floorMass,max_eq_left (h _),hp.sum_eq_one,div_one]

theorem floorPMF_ge {c : ℝ} (hc : 0 ≤ c) {p s : T → ℝ} (hp : IsPMF p) (hs : IsPMF s) (i : T) :
    p i / (1+c) ≤ floorPMF c p s i ∧ c*s i / (1+c) ≤ floorPMF c p s i := by
  obtain ⟨hm,hu⟩ := floorMass_bounds hc hp hs
  have hpos := zero_lt_one.trans_le hm
  constructor
  · exact div_le_div₀ ((hp.nonneg i).trans (le_max_left _ _)) (le_max_left _ _) hpos hu
  · exact div_le_div₀ ((hp.nonneg i).trans (le_max_left _ _)) (le_max_right _ _) hpos hu

/-- The increase in mean log density under the original law is at most
log(1+c), including when p and the reference both vanish at some letters. -/
theorem floorPMF_bias {c : ℝ} (hc : 0 ≤ c) {p s : T → ℝ} (hp : IsPMF p) (hs : IsPMF s) :
    relEntropyReal p (floorPMF c p s) ≤ log (1+c) := by
  rw [relEntropyReal_eq_expect,← expect_const hp (log (1+c))]
  unfold expect
  apply sum_le_sum
  intro i _
  by_cases hz : p i = 0
  · simp [hz]
  · have hpi : 0 < p i := lt_of_le_of_ne (hp.nonneg i) (Ne.symm hz)
    have hd : 0 < 1+c := by linarith
    have h := (floorPMF_ge hc hp hs i).1
    have hq : 0 < floorPMF c p s i := (div_pos hpi hd).trans_le h
    apply mul_le_mul_of_nonneg_right _ hpi.le
    exact log_le_log (div_pos hpi hq) ((div_le_iff₀ hq).2
      (by simpa only [mul_comm] using (div_le_iff₀ hd).1 h))

private theorem log_difference_bound {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |log a-log b| ≤ |a-b|/m := by
  have hu {x y : ℝ} (hx : m ≤ x) (hy : m ≤ y) : log x-log y ≤ |x-y|/m := by
    have hlog := log_le_sub_one_of_pos (div_pos (hm.trans_le hx) (hm.trans_le hy))
    rw [log_div (hm.trans_le hx).ne' (hm.trans_le hy).ne'] at hlog
    calc
      _ ≤ x/y-1 := hlog
      _ = (x-y)/y := by rw [sub_div,div_self (hm.trans_le hy).ne']
      _ ≤ |x-y|/y := div_le_div_of_nonneg_right (le_abs_self _) (hm.trans_le hy).le
      _ ≤ |x-y|/m := div_le_div_of_nonneg_left (abs_nonneg _) hm hy
  have h := hu hb ha
  rw [abs_sub_comm b a] at h
  exact abs_le.mpr ⟨by linarith only [h],hu ha hb⟩

/-- At each letter with positive reference mass the log denominator is
Lipschitz on the entire probability simplex. The same bound applies to
the change of the information density for fixed x_1, x_2 and y. -/
theorem log_floorPMF_lipschitz {c : ℝ} (hc : 0 < c) {p q s : T → ℝ}
    (hp : IsPMF p) (hq : IsPMF q) (hs : IsPMF s) (i : T) (hi : 0 < s i) :
    |log (floorPMF c p s i) - log (floorPMF c q s i)| ≤
      |p i-q i|/(c*s i) + l1Dist p q := by
  have hf := mul_pos hc hi
  have h1 := (floorMass_bounds hc.le hp hs).1
  have h2 := (floorMass_bounds hc.le hq hs).1
  have hn := log_difference_bound hf (le_max_right (p i) _) (le_max_right (q i) _)
  have hz := log_difference_bound zero_lt_one h1 h2
  have hz' : |floorMass c p s-floorMass c q s| ≤ l1Dist p q := by
    unfold floorMass l1Dist
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ =>
      abs_max_sub_max_le_abs (p y) (q y) (c*s y))
  rw [div_one] at hz
  rw [floorPMF,floorPMF,
    log_div (hf.trans_le (le_max_right _ _)).ne' (zero_lt_one.trans_le h1).ne',
    log_div (hf.trans_le (le_max_right _ _)).ne' (zero_lt_one.trans_le h2).ne']
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (hn.trans (div_le_div_of_nonneg_right
    (abs_max_sub_max_le_abs _ _ _) hf.le)) (hz.trans hz'))

/-- Both channel reference laws are exactly unchanged in a common
neighborhood of the full-support optimizer for every c ≤ 1/2. -/
theorem floorPMF_near {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
    [Nonempty A] [Nonempty B] [Nonempty Y] (W : Channel A B Y)
    {u : A → ℝ} {v : B → ℝ} (hu : IsPMF u) (hv : IsPMF v)
    (huf : ∀ a, 0 < u a) (hvf : ∀ b, 0 < v b) :
    ∃ r : ℝ, 0 < r ∧ ∀ {p : A → ℝ} {q : B → ℝ}, IsPMF p → IsPMF q →
      pmfL2Distance p u + pmfL2Distance q v ≤ r → ∀ c : ℝ, c ≤ 1/2 →
      floorPMF c (outputLaw W p q) (outputLaw W u v) = outputLaw W p q ∧
      ∀ b, floorPMF c (outputGivenSecond W p b) (outputGivenSecond W u b) =
        outputGivenSecond W p b := by
  obtain ⟨r,hr,h⟩ := outputRefs_ge_half_near W hu hv huf hvf
  refine ⟨r,hr,?_⟩
  intro p q hp hq hd c hc
  obtain ⟨h1,h2⟩ := h hp hq hd
  exact ⟨floorPMF_eq _ (outputLaw_isPMF W hp hq) (fun y =>
    (mul_le_mul_of_nonneg_right hc ((outputLaw_isPMF W hu hv).nonneg y)).trans (h1 y)),
    fun b => floorPMF_eq _ (outputGivenSecond_isChannel W hp b) (fun y =>
      (mul_le_mul_of_nonneg_right hc ((outputGivenSecond_isChannel W hu b).nonneg y)).trans (h2 b y))⟩

/-- Choice of the single fixed floor in Section V. For every product input
the bias of each reference, including each user-conditioned output law, is
bounded by half of the weighted capacity deficit. -/
theorem exists_floor_half_deficit {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
    [Nonempty A] [Nonempty B] [Nonempty Y] (W : Channel A B Y)
    (α : Set.Ioc (0:ℝ) 1) {u : A → ℝ} {v : B → ℝ}
    (hopt : IsUniqueProductMaximizer W α u v) (hu : ∀ a, 0 < u a) (hv : ∀ b, 0 < v b) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/2 ∧ ∀ p q, IsPMF p → IsPMF q →
      let d := (weightedCapacity W α - productObjective W α.1 p q)/2
      relEntropyReal (outputLaw W p q) (floorPMF c (outputLaw W p q) (outputLaw W u v)) ≤ d ∧
      ∀ b, relEntropyReal (outputGivenSecond W p b)
        (floorPMF c (outputGivenSecond W p b) (outputGivenSecond W u b)) ≤ d := by
  obtain ⟨r,hr,hnear⟩ := floorPMF_near W hopt.first_pmf hopt.second_pmf hu hv
  obtain ⟨g,hg,hsep⟩ := productDeficit_separated W α hopt hr
  let c := min (1/2:ℝ) (g/2)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc' : c ≤ 1/2 := min_le_left _ _
  refine ⟨c,hc,hc',?_⟩
  intro p q hp hq
  dsimp only
  by_cases hd : pmfL2Distance p u + pmfL2Distance q v ≤ r
  · obtain ⟨h1,h2⟩ := hnear hp hq hd c hc'
    rw [h1,relEntropyReal_self]
    have h := sub_nonneg.mpr (productObjective_le_weightedCapacity W α hp hq)
    constructor
    · positivity
    · intro b
      rw [h2 b,relEntropyReal_self]
      positivity
  · have hs := hsep p q hp hq (le_of_not_ge hd)
    have hc'' : c ≤ g/2 := min_le_right _ _
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+c)
    have h : log (1+c) ≤ (weightedCapacity W α - productObjective W α.1 p q)/2 := by linarith
    exact ⟨(floorPMF_bias hc.le (outputLaw_isPMF W hp hq)
      (outputLaw_isPMF W hopt.first_pmf hopt.second_pmf)).trans h, fun b =>
      (floorPMF_bias hc.le (outputGivenSecond_isChannel W hp b)
        (outputGivenSecond_isChannel W hopt.first_pmf b)).trans h⟩

end
end DMMAC.Submission

