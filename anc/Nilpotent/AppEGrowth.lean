import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Appendix E. Growth integral for the lower dispersion branch.
Here b = p_t² = -m², M = m_eff, r = ρ. -/
noncomputable section
namespace Nilpotent.AppE
open Real Set intervalIntegral MeasureTheory Filter

def omegaSq (r M p : ℝ) := p^2 + M^2 / 2 - √(M^4/4 + r^2*p^2)
def abscissa (r M p : ℝ) := √(M^4/4 + r^2*p^2) - M^2/2
def momentum (r M x : ℝ) := √(x * (x + M^2)) / r

variable {b M r H : ℝ}

lemma momentum_sq (_hr : 0 < r) (hx : 0 ≤ x) :
    momentum r M x ^ 2 = x * (x + M^2) / r^2 := by
  rw [momentum, div_pow, sq_sqrt (by positivity)]

lemma inverse_x (hr : 0 < r) (hx : 0 ≤ x) :
    abscissa r M (momentum r M x) = x := by
  rw [abscissa, momentum_sq hr hx, mul_div_cancel₀ _ (by positivity),
    show M^4/4 + x * (x + M^2) = (x + M^2/2)^2 by ring,
    sqrt_sq (by positivity)]
  ring

lemma inverse_p (hr : 0 < r) (hp : 0 ≤ p) :
    momentum r M (abscissa r M p) = p := by
  have he : abscissa r M p * (abscissa r M p + M^2) = (p*r)^2 := by
    unfold abscissa
    nlinarith [sq_sqrt (show 0 ≤ M^4/4 + r^2*p^2 by positivity)]
  rw [momentum, he, sqrt_sq (by positivity), mul_div_cancel_right₀ _ hr.ne']

lemma growth_factor (hr : 0 < r) (h : b + M^2 = r^2) (hx : 0 ≤ x) :
    -omegaSq r M (momentum r M x) = x * (b-x) / r^2 := by
  have ha := inverse_x (M:=M) hr hx
  unfold abscissa at ha
  rw [omegaSq, show √(M^4/4+r^2*momentum r M x ^ 2) = x+M^2/2 by linarith,
    momentum_sq hr hx]
  field_simp
  linear_combination -2 * x * h

lemma momentum_deriv (hr : 0 < r) (hx : 0 < x) :
    HasDerivAt (momentum r M) (momentum r M x * (1/x + 1/(x+M^2)) / 2) x := by
  have ha : 0 < x * (x + M^2) := by positivity
  convert (((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).add_const (M^2))).sqrt
    ha.ne').div_const r using 1
  · rfl
  unfold momentum
  field_simp
  rw [sq_sqrt ha.le]

def xIntegrand (b M r H x : ℝ) :=
  √(x * (b-x)) * (1/x + 1/(x+M^2)) / (2*H*r)

theorem growth_substitute (hr : 0 < r) (hH : 0 < H)
    (hb : 0 < b) (h : b + M^2 = r^2) :
    (∫ p in (0:ℝ)..√b, √(-omegaSq r M p)/(H*p)) =
    ∫ x in (0:ℝ)..b, xIntegrand b M r H x := by
  let d := fun x => momentum r M x * (1/x + 1/(x+M^2)) / 2
  have eq := integral_comp_mul_deriv_of_deriv_nonneg (a:=0) (b:=b)
    (f:=momentum r M) (f':=d) (g:=fun p => √(-omegaSq r M p)/(H*p))
    (by unfold momentum; fun_prop)
    (by rw [min_eq_left hb.le, max_eq_right hb.le]; exact fun _ hx => momentum_deriv hr hx.1)
    (by
      rw [min_eq_left hb.le, max_eq_right hb.le]
      intro x hx
      have := hx.1
      unfold d momentum
      positivity)
  rw [show momentum r M 0 = 0 by simp [momentum],
    show momentum r M b = √b by
      rw [momentum, h, sqrt_mul hb.le, sqrt_sq hr.le, mul_div_cancel_right₀ _ hr.ne']] at eq
  rw [←eq]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with x hx
  rw [uIoc_of_le hb.le] at hx
  have hx0 := hx.1
  have hm : 0 < momentum r M x := by unfold momentum; positivity
  simp only [Function.comp_apply, d, growth_factor hr h hx0.le, xIntegrand,
    sqrt_div (mul_nonneg hx0.le (sub_nonneg.mpr hx.2)), sqrt_sq hr.le]
  field_simp

def xx (b t : ℝ) := b * sin t ^ 2
def angleIntegrand (b M r H t : ℝ) :=
  (b - xx b t + (r^2 - xx b t - r^2*M^2/(M^2+xx b t))) / (H*r)

lemma theta_change (hr : 0 < r) (hH : 0 < H) (hM : 0 < M)
    (hb : 0 < b) (h : b + M^2 = r^2) :
    (∫ x in (0:ℝ)..b, xIntegrand b M r H x) =
    ∫ t in (0:ℝ)..π/2, angleIntegrand b M r H t := by
  have pp : 0 < π/2 := by positivity
  have eq := integral_comp_mul_deriv_of_deriv_nonneg (a:=0) (b:=π/2)
    (f:=xx b) (f':=fun t => b*(2*sin t*cos t)) (g:=xIntegrand b M r H)
    (by unfold xx; fun_prop)
    (by
      intro t _
      unfold xx
      simpa only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
        ((hasDerivAt_sin t).pow 2).const_mul b)
    (by
      rw [min_eq_left pp.le, max_eq_right pp.le]
      intro t ht
      have h₁ := sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith))
      have h₂ := cos_pos_of_mem_Ioo (x:=t) ⟨by linarith [ht.1], ht.2⟩
      positivity)
  simp only [xx, sin_zero, sin_pi_div_two, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at eq
  rw [←eq]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with t ht
  rw [uIoc_of_le pp.le] at ht
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_lt (by linarith))
  have hc := cos_nonneg_of_mem_Icc (x:=t) ⟨by linarith [ht.1],ht.2⟩
  have ht' : b*sin t^2 * (b - b*sin t^2) = (b*sin t*cos t)^2 := by
    linear_combination -b^2 * sin t ^ 2 * sin_sq_add_cos_sq t
  simp only [Function.comp_apply, angleIntegrand, xx, xIntegrand, ht', sqrt_sq (by positivity :
    0 ≤ b * sin t * cos t)]
  rw [add_comm (M^2) _]
  field_simp
  rw [show cos t^2 = 1-sin t^2 by linarith [sin_sq_add_cos_sq t], ←h]
  ring

/-- A smooth representative of arctan ((ρ/M) tan θ) on the closed interval. -/
def phase (r M t : ℝ) :=
  t + arctan ((r-M) * sin t * cos t / (M*cos t^2 + r*sin t^2))

lemma phase_deriv (hr : 0 < r) (hM : 0 < M)
    (h : b + M^2 = r^2) (t : ℝ) :
    HasDerivAt (phase r M) (r*M/(M^2+xx b t)) t := by
  have hp : 0 < M*cos t^2 + r*sin t^2 := by
    rcases lt_or_eq_of_le (sq_nonneg (cos t)) with hn|hn
    · positivity
    rw [←hn,show sin t^2 = 1 by linarith [sin_sq_add_cos_sq t]]
    simp [hr]
  have hm : 0 < M^2+xx b t := by
    rw [xx, show b = r^2 - M^2 by linarith, show M^2 + (r^2-M^2)*sin t^2 =
      M^2*cos t^2+r^2*sin t^2 by linear_combination -M^2*sin_sq_add_cos_sq t]
    rcases lt_or_eq_of_le (sq_nonneg (cos t)) with hn|hn
    · positivity
    rw [←hn,show sin t^2 = 1 by linarith [sin_sq_add_cos_sq t]]
    simp [sq_pos_of_pos hr]
  have hs := hasDerivAt_sin t
  have hc := hasDerivAt_cos t
  have hd := ((hs.const_mul (r-M)).fun_mul hc).fun_div
    (((hc.pow 2).const_mul M).fun_add ((hs.pow 2).const_mul r)) hp.ne'
  convert (hasDerivAt_id' t).fun_add hd.arctan using 1
  · rfl
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hfrac : 1 + ((r-M)*sin t*cos t / (M*cos t^2+r*sin t^2))^2 =
      (M^2+xx b t)/(M*cos t^2+r*sin t^2)^2 := by
    field_simp
    rw [xx, show b = r^2-M^2 by linarith,
      show cos t^2 = 1-sin t^2 by linarith [sin_sq_add_cos_sq t]]
    ring
  rw [hfrac]
  field_simp
  simp only [xx, show b = r^2 - M^2 by linarith]

  simp only [show cos t^2 = 1-sin t^2 by linarith [sin_sq_add_cos_sq t]]
  ring

lemma phase_ends (r M : ℝ) :
    phase r M 0 = 0 ∧ phase r M (π/2) = π/2 := by simp [phase]

theorem angle_integral (hr : 0 < r) (hM : 0 < M) (hb : 0 < b)
    (h : b + M^2 = r^2) :
    (∫ t in (0:ℝ)..π/2, 1 / (M^2 + xx b t)) = π / (2*r*M) := by
  have hd (t : ℝ) : HasDerivAt (fun s => phase r M s / (r*M)) (1/(M^2+xx b t)) t := by
    convert (phase_deriv hr hM h t).div_const (r*M) using 1
    field_simp
  have hint : Continuous (fun t => 1 / (M^2 + xx b t)) := by
    unfold xx
    have hne : ∀ t : ℝ, M^2 + b * sin t^2 ≠ 0 := fun _ => by positivity
    fun_prop (disch := exact hne _)
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hint.intervalIntegrable _ _),
    (phase_ends r M).2, (phase_ends r M).1]
  ring

lemma angle_deriv (hr : 0 < r) (hM : 0 < M)
    (h : b + M^2 = r^2) (t : ℝ) :
    HasDerivAt (fun s => (b * (sin s * cos s) + r^2 * s - r*M * phase r M s) / (H*r))
      (angleIntegrand b M r H t) t := by
  have hd := ((((hasDerivAt_sin t).fun_mul (hasDerivAt_cos t)).const_mul b).fun_add
    ((hasDerivAt_id' t).const_mul (r^2))).fun_sub ((phase_deriv hr hM h t).const_mul (r*M))
  convert hd.div_const (H*r) using 1
  simp only [angleIntegrand, xx, show cos t*cos t = 1 - sin t^2 by
    linarith [sin_sq_add_cos_sq t]]
  ring

/-- Growth of the actual lower branch, integrating over physical momentum. -/
theorem band_integral (hr : 0 < r) (hM : 0 < M) (hb : 0 < b) (hH : 0 < H)
    (h : b + M^2 = r^2) :
    (∫ p in (0:ℝ)..√b, √(-omegaSq r M p)/(H*p)) = π * (r-M)/(2*H) := by
  have hc : Continuous (angleIntegrand b M r H) := by
    unfold angleIntegrand xx
    have hne : ∀ t : ℝ, M^2 + b * sin t^2 ≠ 0 := fun _ => by positivity
    fun_prop (disch := exact hne _)
  rw [growth_substitute hr hH hb h, theta_change hr hH hM hb h,
    integral_eq_sub_of_hasDerivAt (fun t _ => angle_deriv (H:=H) hr hM h t)
      (hc.intervalIntegrable _ _),
    (phase_ends r M).2, (phase_ends r M).1, sin_zero, cos_pi_div_two]
  field_simp
  ring

/-- Equation (6.8), with signed bare mass squared m. -/
theorem growth (m : ℝ) (hm : m < 0) (hr : 0 < r) (hH : 0 < H)
    (heff : 0 < m+r^2) :
    (∫ p in (0:ℝ)..√(-m), √(-omegaSq r (√(m+r^2)) p)/(H*p)) =
      π / (2*H) * (r - √(m+r^2)) := by
  rw [band_integral hr (sqrt_pos.2 heff) (neg_pos.mpr hm) hH
    (by rw [sq_sqrt heff.le]; ring)]
  ring

end Nilpotent.AppE
