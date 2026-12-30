import Nilpotent.AppEDigamma
import Nilpotent.AppEGrowth

/-! Appendix E. Differential proof along the m² = 0 envelope. -/
noncomputable section
namespace Nilpotent.AppE
open Real Set Filter Vertical Signals
open scoped Topology

def coth (y : ℝ) := cosh y / sinh y

lemma coth_big {y : ℝ} (hy : 0 < y) : 1 < coth y :=
  (one_lt_div (sinh_pos_iff.mpr hy)).mpr (sinh_lt_cosh _)

lemma coth_half {y : ℝ} (hy : 0 < y) :
    coth (y/2) = 1 + 2/(exp y - 1) := by
  have hp := sinh_pos_iff.mpr (show 0 < y/2 by positivity)
  have he : 0 < exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
  rw [coth, div_eq_iff hp.ne']
  field_simp
  rw [sinh_eq, cosh_eq, show exp y = exp (y/2)*exp (y/2) by
    rw [←exp_add]; congr 1; ring, exp_neg]
  field_simp
  ring

lemma edge_lower (μ : ℝ) : 3/2 ≤ free μ := by
  rw [free, edge, le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg μ]

lemma gt_mu {μ : ℝ} (hμ : 0 < μ) : μ < free μ := by
  rw [free, edge, lt_sqrt hμ.le]
  linarith

lemma free_deriv (μ : ℝ) : HasDerivAt free (μ / free μ) μ := by
  have h := (((hasDerivAt_id' μ).fun_pow 2).add_const (9/4 : ℝ)).sqrt
    (by dsimp; positivity)
  convert h using 1
  · rfl
  unfold free edge
  norm_num
  ring

lemma log_expand {μ : ℝ} (hμ : 0 < μ) :
    2*log (√(Q μ (free μ))) =
    log 2 + 2*log (sinh (π*free μ/2)) - (log μ + log (sinh (2*π*μ)))
      - (2*log (weight μ) - (log (weight (free μ+μ)) + log (weight (free μ-μ)))) := by
  have hf := free_pos μ
  have hp := sinh_pos_iff.mpr (show 0 < π*free μ/2 by positivity)
  have hq := sinh_pos_iff.mpr (show 0 < 2*π*μ by positivity)
  rw [log_sqrt (Qpos hμ hf).le, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Q, log_div (Cpos hμ hf).ne' (Rpos _ _).ne', C, log_div (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity), log_pow, log_mul hμ.ne' hq.ne', R,
      log_div (pow_pos (wpos _) _).ne' (mul_pos (wpos _) (wpos _)).ne',
      log_pow, log_mul (wpos _).ne' (wpos _).ne']
  norm_num

def logSlope (μ : ℝ) :=
  let x := free μ
  let r := μ/x;
  -1/μ - 2*π*coth (2*π*μ) + 2*I (μ/2) + π*r*coth (π*x/2)
    - (1+r)*I ((x+μ)/2) + (1-r)*I ((x-μ)/2)

theorem envelope_derivative {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (fun u => 2 * log (√(Q u (free u)))) (logSlope μ) μ := by
  have hf := free_pos μ
  have hp := sinh_pos_iff.mpr (show 0 < π*free μ/2 by positivity)
  have hq := sinh_pos_iff.mpr (show 0 < 2*π*μ by positivity)
  have h1 := (((((free_deriv μ).const_mul π).div_const 2).sinh.log hp.ne').const_mul 2).const_add (log 2)
  have h2 := (hasDerivAt_log hμ.ne').fun_add
    (((hasDerivAt_id' μ).const_mul (2*π)).sinh.log hq.ne')
  have h3 := (weight_log_deriv μ).const_mul 2
  have h4 := (weight_log_deriv (free μ + μ)).comp_of_eq μ ((free_deriv μ).fun_add (hasDerivAt_id' μ)) rfl
  have h5 := (weight_log_deriv (free μ - μ)).comp_of_eq μ ((free_deriv μ).fun_sub (hasDerivAt_id' μ)) rfl
  have h := (h1.fun_sub h2).fun_sub (h3.fun_sub (h4.fun_add h5))
  apply (h.congr_deriv (g':=logSlope μ) (by unfold logSlope coth; ring)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hμ] with u hu
  exact log_expand hu

def slopeUpper (μ : ℝ) :=
  let x := free μ
  let r := μ/x;
  -1/μ - π/2*(1-r) + 2*π*r/(exp (π*x)-1)

lemma envelope_estimate {μ : ℝ} (hμ : 0 < μ) :
    logSlope μ < slopeUpper μ := by
  let x := free μ
  let r := μ/x
  have hx : 0 < x := free_pos _
  have hmx : μ < x := gt_mu hμ
  have hr : 0 < r := div_pos hμ hx
  have hr' : 0 < 1-r := sub_pos.mpr ((div_lt_one hx).mpr hmx)
  have h₁ := mul_lt_mul_of_pos_left (coth_big (show 0 < 2*π*μ by positivity))
    (show 0 < 2*π by positivity)
  have h₂ := psi_small (show 0 < μ/2 by positivity)
  have h₃ := mul_pos (show 0 < 1+r by positivity)
    (psi_bound (show 0 < (x+μ)/2 by positivity)).1
  have h₄ := mul_lt_mul_of_pos_left (psi_small (show 0 < (x-μ)/2 by linarith)) hr'
  change -1/μ - 2*π*coth (2*π*μ) + 2*I (μ/2) + π*r*coth (π*x/2)
    - (1+r)*I ((x+μ)/2) + (1-r)*I ((x-μ)/2) < -1/μ - π/2*(1-r) + 2*π*r/(exp (π*x)-1)
  rw [coth_half (mul_pos pi_pos hx)]
  simp only [div_eq_mul_inv] at *
  linarith only [h₁,h₂,h₃,h₄]

lemma slope_negative {μ : ℝ} (hμ : 0 < μ) : slopeUpper μ < 0 := by
  let x := free μ
  let r := μ/x
  have hx : 0 < x := free_pos _
  have hv : 3/2 ≤ x := edge_lower μ
  have hmx : μ < x := gt_mu hμ
  have hr : 0 < r := div_pos hμ hx
  have hr' : 0 < 1-r := sub_pos.mpr ((div_lt_one hx).mpr hmx)
  have he : 2 < π*x := by nlinarith [two_le_pi]
  have hb : 2*π*x < exp (π*x)-1 := by
    nlinarith [quadratic_le_exp_of_nonneg (mul_pos pi_pos hx).le]
  have h₁ : 2*π*r / (exp (π*x)-1) < r/x := by
    apply lt_of_lt_of_eq (div_lt_div_of_pos_left (by positivity : 0 < 2*π*r) (by positivity) hb)
    field_simp
  have h₂ : r/x < 1/μ := by
    unfold r
    field_simp
    nlinarith
  change -1/μ - π/2*(1-r) + 2*π*r/(exp (π*x)-1) < 0
  rw [neg_div]
  linarith only [h₁,h₂,mul_pos (half_pos pi_pos) hr']

theorem envelope_slope {μ : ℝ} (hμ : 0 < μ) :
    2 * deriv (fun u => log (√(Q u (free u)))) μ = logSlope μ ∧
    logSlope μ < slopeUpper μ ∧ slopeUpper μ < 0 := by
  have hd := (envelope_derivative hμ).div_const 2
  simp only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hd
  exact ⟨by rw [hd.deriv]; ring, envelope_estimate hμ, slope_negative hμ⟩

/-- Equation (E.1) on the distinct oscillatory branch pair of Section 6.1. -/
theorem E1 {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (h : 9/4 < m+l^2) (hu : 1 ≤ √(Q (√(m+l^2-9/4)) l)) :
    0 < √(m+l^2-9/4) ∧ √(m+l^2-9/4) ≤ critical ∧
      0.548705 < critical ∧ critical < 0.548715 :=
  unit_bound (sqrt_pos.mpr (sub_pos.mpr h)) hl hm (sq_sqrt (sub_nonneg.mpr h.le)) hu

theorem gammaDen_formula (μ l : ℝ) :
    gammaDen μ l = ‖Complex.Gamma (z (3/4) ((l+μ)/2)) *
      Complex.Gamma (z (3/4) ((l-μ)/2))‖ := by
  rw [gammaDen,weight,weight,W,W,←mul_pow,sqrt_sq (by positivity),norm_mul]

theorem bound_chain {μ l : ℝ} (hμ : 0 < μ) (hl : 0 ≤ l) (hm : 0 ≤ μ^2+9/4-l^2) :
    let x := free μ
    √(Q μ l) / √(Q μ x) ≤ exp (π*(x-l)/2) * (sinh (π*l/2) / sinh (π*x/2)) ∧
    exp (π*(x-l)/2) * (sinh (π*l/2) / sinh (π*x/2)) = D l / D x ∧ D l / D x ≤ 1 := by
  have h : l ≤ free μ := by
    rw [free, edge, le_sqrt hl (by positivity)]
    linarith
  have ha := amplitude_comparison hμ hl (free_pos μ) h
  dsimp only
  rw [ratio_sinh (free_pos μ)]
  exact ⟨ha.1,rfl,ha.2⟩

theorem strict_via_derivatives :
    StrictAntiOn (fun u => 2 * log (√(Q u (free u)))) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun u hu => (envelope_derivative hu).continuousAt.continuousWithinAt
  intro u hu
  have h := interior_subset hu
  rw [(envelope_derivative h).deriv]
  exact (envelope_estimate h).trans (slope_negative h)

section band
open MeasureTheory intervalIntegral
variable {r M b H : ℝ}

lemma x_strict (hr : 0 < r) :
    StrictMonoOn (abscissa r M) (Ici 0) := by
  intro p hp q _ hpq
  apply sub_lt_sub_right
  apply sqrt_lt_sqrt (by positivity)
  have hp' : 0 ≤ p := hp
  gcongr

lemma x_ends (hr : 0 < r) (hb : 0 < b) (he : b + M^2 = r^2) :
    abscissa r M 0 = 0 ∧ abscissa r M (√b) = b := by
  have h₀ := inverse_x (M:=M) hr (le_refl (0:ℝ))
  have ht := inverse_x (M:=M) hr hb.le
  rw [show momentum r M 0 = 0 by simp [momentum]] at h₀
  rw [show momentum r M b = √b by
    rw [momentum, he, sqrt_mul hb.le, sqrt_sq hr.le, mul_div_cancel_right₀ _ hr.ne']] at ht
  exact ⟨h₀,ht⟩

theorem x_bijection (hr : 0 < r) (hb : 0 < b) (he : b + M^2 = r^2) :
    BijOn (abscissa r M) (Icc 0 (√b)) (Icc 0 b) := by
  obtain ⟨h₀,ht⟩ := x_ends hr hb he
  have hs := x_strict (M:=M) hr
  refine ⟨fun p hp => ?_, fun p hp q hq h => hs.injOn hp.1 hq.1 h, ?_⟩
  · exact ⟨h₀.ge.trans (hs.monotoneOn (mem_Ici.mpr le_rfl) hp.1 hp.1),
      (hs.monotoneOn hp.1 (sqrt_nonneg _) hp.2).trans ht.le⟩
  · intro x hx
    have h₁ := hx.1
    have hp : 0 ≤ momentum r M x := by unfold momentum; positivity
    refine ⟨momentum r M x,⟨hp, ?_⟩,inverse_x hr hx.1⟩
    rw [le_sqrt hp hb.le, momentum_sq hr hx.1, div_le_iff₀ (by positivity), ←he]
    gcongr <;> exact hx.2

theorem unstable (hr : 0 < r) (hb : 0 < b) (he : b + M^2 = r^2)
    {p : ℝ} (hp : 0 < p) (hpt : p < √b) :
    omegaSq r M p < 0 := by
  obtain ⟨h₀,ht⟩ := x_ends hr hb he
  have hs := x_strict (M:=M) hr
  have hx := h₀.ge.trans_lt (hs (mem_Ici.mpr le_rfl) hp.le hp)
  have hx' := (hs hp.le (sqrt_nonneg _) hpt).trans_le ht.le
  have hf := growth_factor hr he hx.le
  rw [inverse_p hr hp.le] at hf
  exact neg_pos.mp (hf.symm ▸ div_pos (mul_pos hx (sub_pos.mpr hx')) (sq_pos_of_pos hr))

theorem integrable_rates (hr : 0 < r) (hM : 0 < M) (hb : 0 < b) (hH : 0 < H)
    (h : b + M^2 = r^2) :
    IntervalIntegrable (fun p => √(-omegaSq r M p)/(H*p)) volume 0 (√b) ∧
    IntervalIntegrable (xIntegrand b M r H) volume 0 b := by
  have hp : 0 < r-M := by nlinarith
  constructor
  · apply intervalIntegrable_of_integral_ne_zero
    rw [band_integral hr hM hb hH h]
    positivity
  · apply intervalIntegrable_of_integral_ne_zero
    rw [←growth_substitute hr hH hb h,band_integral hr hM hb hH h]
    positivity

end band
end Nilpotent.AppE
