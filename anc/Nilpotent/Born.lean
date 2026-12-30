import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The first-order conversion integral in Appendix B.1

Fourier inversion of the continuous one-sided function t exp(-2πht)
evaluates the absolutely convergent double pole. The simple pole is
treated only on finite intervals, with its endpoint sent to zero.
-/
noncomputable section
namespace Nilpotent.Born
open MeasureTheory Complex Filter Set
open scoped FourierTransform Real Topology

private theorem gamma2 {a : ℂ} (ha : a.re < 0) :
    (∫ t : ℝ in Ioi 0, (t:ℂ)*exp (a*t)) = 1 / a^2 := by
  have hn : a ≠ 0 := by rintro rfl; simp at ha
  have hi : IntegrableOn (fun t : ℝ => (t:ℂ)*exp (a*t)) (Ioi 0) := by
    have he := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ)<1)
      (by norm_num : (0:ℝ)<1) (neg_pos.mpr ha)
    apply he.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [norm_exp,norm_real,Real.norm_eq_abs,abs_of_pos (show 0<t from ht)]
  have hl : Tendsto (fun t : ℝ => (t:ℂ)*exp (a*t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop (neg_pos.mpr ha))).div_const (-a.re)
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp [norm_exp,Real.norm_eq_abs,abs_of_pos ht]
    field_simp [ha.ne]
  have hz : Tendsto (fun t : ℝ => exp (a*t)) atTop (𝓝 0) := by
    simpa [Complex.tendsto_exp_nhds_zero_iff] using tendsto_const_nhds.neg_mul_atTop ha tendsto_id
  have hh := (hl.div_const a).sub (hz.div_const (a^2))
  have hd (t : ℝ) (_ : t ∈ Ici (0:ℝ)) :
      HasDerivAt (fun t : ℝ => (t:ℂ)*exp (a*t)/a - exp (a*t)/a^2) ((t:ℂ)*exp (a*t)) t := by
    have h := ((hasDerivAt_id' (t:ℂ)).const_mul a).cexp
    apply ((((hasDerivAt_id' (t:ℂ)).mul h).div_const a).sub (h.div_const (a^2))).comp_ofReal.congr_deriv
    field_simp
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hh]
  simp

def axis (h x : ℝ) : ℂ := x + h*I
def pulse (h t : ℝ) : ℂ := ↑(max t 0 * Real.exp (-(2*π*h)*t))

private theorem pulse_integrable {h : ℝ} (hh : 0<h) : Integrable (pulse h) := by
  have hi : IntegrableOn (fun t : ℝ => t * Real.exp (-(2*π*h)*t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ)<1)
      (by norm_num : (0:ℝ)<1) (by positivity : 0 < 2*π*h)
  apply ((hi.ofReal (𝕜:=ℂ)).integrable_indicator measurableSet_Ioi).congr
  filter_upwards with t
  by_cases ht : 0<t
  · simp [ht,pulse,max_eq_left ht.le]
  simp [ht,pulse,max_eq_right (le_of_not_gt ht)]

theorem axis_ne {h : ℝ} (hh : 0<h) (x : ℝ) : axis h x ≠ 0 := by
  intro e
  have := congrArg im e
  simp [axis] at this
  exact hh.ne' this

private theorem inv_pulse {h : ℝ} (hh : 0<h) (x : ℝ) :
    𝓕⁻ (pulse h) x = -(2*(π:ℂ))⁻¹ ^ 2 / axis h x^2 := by
  let a := 2*π*I*axis h x
  have ha : a.re < 0 := by simp [a,axis]; positivity
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
  have he : (fun t : ℝ => exp (↑(-2 * π * t * -x) * I) • pulse h t) =
      (Ioi 0).indicator (fun t : ℝ => (t:ℂ)*exp (a*t)) := by
    funext t
    by_cases ht : 0<t
    · rw [indicator_of_mem ht,pulse,max_eq_left ht.le,ofReal_mul t,ofReal_exp,smul_eq_mul,
        mul_left_comm,← exp_add]
      unfold a axis
      push_cast
      congr 2
      linear_combination -2*π*(h:ℂ)*t*I_sq
    simp [pulse,max_eq_right (le_of_not_gt ht),ht]
  rw [he,integral_indicator measurableSet_Ioi,gamma2 ha]
  unfold a
  rw [mul_pow,mul_pow,I_sq]
  ring

theorem axis_integrable {h : ℝ} (hh : 0<h) :
    Integrable (fun x : ℝ => (axis h x ^ 2)⁻¹) := by
  apply ((integrable_inv_one_add_mul_sq (inv_ne_zero hh.ne')).const_mul ((h^2)⁻¹)).mono'
  · exact (show Continuous (fun x : ℝ => (axis h x ^ 2)⁻¹) by
      exact ((show Continuous (axis h) by unfold axis; fun_prop).pow 2).inv₀
        (fun x => pow_ne_zero _ (axis_ne hh x))).aestronglyMeasurable
  filter_upwards with x
  rw [norm_inv,norm_pow,Complex.sq_norm]
  have he : normSq (axis h x) = h^2 * (1+(h⁻¹*x)^2) := by
    simp [axis,normSq_apply]
    field_simp;ring
  rw [he,mul_inv]

def pole (h δ x : ℝ) := exp (-I*δ*axis h x) / axis h x ^ 2

theorem norm_phase (h δ x : ℝ) : ‖exp (-I*δ*axis h x)‖ = Real.exp (δ*h) := by
  simp [norm_exp,axis]

theorem pole_integrable {h : ℝ} (hh : 0<h) (δ : ℝ) : Integrable (pole h δ) := by
  apply ((axis_integrable hh).norm.const_mul (Real.exp (δ*h))).mono'
  · exact (show Continuous (pole h δ) by
      unfold pole
      apply Continuous.div _ _ (fun x => pow_ne_zero _ (axis_ne hh x))
      all_goals unfold axis; fun_prop).aestronglyMeasurable
  filter_upwards with x
  rw [pole,norm_div,norm_phase,norm_inv,div_eq_mul_inv]

private theorem pulse_inv_int {h : ℝ} (hh : 0<h) : Integrable (𝓕⁻ (pulse h)) := by
  rw [funext (inv_pulse hh)]
  simpa [div_eq_mul_inv] using (axis_integrable hh).const_mul (-(2*(π:ℂ))⁻¹ ^ 2)

private theorem conv_pulse {h : ℝ} (hh : 0<h) (δ : ℝ) :
    (∫ x : ℝ, pole h δ x) =
    (-(2*(π:ℂ))^2 * ↑(Real.exp (δ*h))) * 𝓕 (𝓕⁻ (pulse h)) (δ / (2*π)) := by
  let u := δ / (2*π)
  let c := -(2*(π:ℂ))^2 * ↑(Real.exp (δ*h))
  have hn := ofReal_ne_zero.mpr Real.pi_pos.ne'
  change _ = c * 𝓕 (𝓕⁻ (pulse h)) u
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,inv_pulse hh,pole]
  have he : -I * δ * axis h x = ↑(-2 * π * x * u) * I + ↑(δ*h:ℝ) := by
    unfold axis u
    push_cast
    field_simp
    linear_combination -(δ:ℂ)*h*I_sq
  rw [he,exp_add,← ofReal_exp]
  unfold c
  field_simp [axis_ne hh x]

private theorem pulse_eval (h δ : ℝ) :
    (-(2*(π:ℂ))^2 * ↑(Real.exp (δ*h))) * pulse h (δ/(2*π)) = ↑(-2*π*max δ 0 : ℝ) := by
  have hn := ofReal_ne_zero.mpr Real.pi_pos.ne'
  unfold pulse
  rw [ofReal_mul (max _ _),← mul_assoc, mul_right_comm _ (↑(Real.exp _):ℂ),mul_assoc,
    ← ofReal_mul (Real.exp _),← Real.exp_add,
    show δ*h + -(2*π*h)*(δ/(2*π)) = 0 by field_simp;ring,Real.exp_zero,ofReal_one,mul_one]
  rcases le_total 0 δ with hp|hp
  · rw [max_eq_left hp,max_eq_left (div_nonneg hp (by positivity))]
    push_cast
    field_simp
  rw [max_eq_right hp,max_eq_right (div_nonpos_of_nonpos_of_nonneg hp (by positivity))]
  simp

theorem double_pole {h : ℝ} (hh : 0<h) (δ : ℝ) :
    (∫ x : ℝ, pole h δ x) = ↑(-2*π*max δ 0 : ℝ) := by
  have hc : Continuous (pulse h) := by unfold pulse; fun_prop
  have hp : Integrable (𝓕 (pulse h)) := by
    simpa [Real.fourierInv_eq_fourier_neg] using (pulse_inv_int hh).comp_neg
  have he := hc.fourier_fourierInv_eq (pulse_integrable hh) hp
  rw [conv_pulse hh,he,pulse_eval]

def wave (h δ x : ℝ) := exp (-I*δ*axis h x) / axis h x

def integrand (h c d x : ℝ) :=
  exp (I*(c-d)*axis h x) * (2*I*c/axis h x - 1/axis h x ^ 2)

theorem residue (c d : ℝ) :
    HasDerivAt (fun z : ℂ => exp (I*(c-d)*z) * (2*I*c*z - 1)) (I*(c+d)) 0 := by
  apply ((((hasDerivAt_id' (0:ℂ)).const_mul (I*(c-d))).cexp).mul
    (((hasDerivAt_id' (0:ℂ)).const_mul (2*I*c)).sub_const 1)).congr_deriv
  simp
  ring

private theorem dwave {h : ℝ} (hh : 0 < h) (δ x : ℝ) :
    HasDerivAt (wave h δ)
      (exp (-I*δ*axis h x) * ((-I*δ)/axis h x - 1/axis h x ^ 2)) x := by
  have ha : HasDerivAt (axis h) 1 x := ((hasDerivAt_id' (x:ℂ)).add_const (h*I)).comp_ofReal
  apply (((ha.const_mul (-I*δ)).cexp).div ha (axis_ne hh x)).congr_deriv
  field_simp [axis_ne hh x]

private theorem wave_limit (h δ : ℝ) :
    Tendsto (fun x : ℝ => wave h δ x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => wave h δ (-x)) atTop (𝓝 0) := by
  have ht (f : ℝ → ℝ) (hf : ∀ x, (f x)^2=x^2) :
      Tendsto (fun x => wave h δ (f x)) atTop (𝓝 0) := by
    have hn : Tendsto (fun x => ‖axis h (f x)‖) atTop atTop := by
      apply tendsto_atTop_mono' atTop _ tendsto_id
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [Complex.sq_norm,normSq_apply]
      simp [axis,← sq,hf,sq_nonneg]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [wave,norm_div,norm_phase] using hn.const_div_atTop (Real.exp (δ*h))
  exact ⟨ht id (fun _ => rfl),ht Neg.neg neg_sq⟩

private theorem finite {h c d : ℝ} (hh : 0<h) (hcd : c ≠ d) (a b : ℝ) :
    (∫ x in b..a, integrand h c d x) =
      (2*(c:ℂ)/(d-c)) * (wave h (d-c) b - wave h (d-c) a) +
      (((c:ℂ)+d)/(d-c)) * (∫ x in a..b, pole h (d-c) x) := by
  have hn := ofReal_ne_zero.mpr (sub_ne_zero.mpr hcd.symm)
  rw [ofReal_sub] at hn
  let f := fun x => exp (-I*↑(d-c)*axis h x) *
    ((-I*↑(d-c))/axis h x - 1/axis h x ^ 2)
  have hcont : Continuous f := by
    have hc : Continuous (axis h) := by unfold axis;fun_prop
    have hn : ∀ x, axis h x ^ 2 ≠ 0 := fun x => pow_ne_zero 2 (axis_ne hh x)
    unfold f
    fun_prop (disch:= first | apply axis_ne hh | apply hn)
  have hi : IntervalIntegrable f volume a b := hcont.intervalIntegrable a b
  have he : integrand h c d = fun x =>
      -((2*(c:ℂ)/(d-c))*f x + (((c:ℂ)+d)/(d-c))*pole h (d-c) x) := by
    funext x
    unfold integrand pole f
    rw [ofReal_sub,show I*((c:ℂ)-d) = -I*(d-c) by ring]
    field_simp [axis_ne hh x]
    ring
  have ht : (∫ x in a..b, f x) = wave h (d-c) b - wave h (d-c) a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dwave hh _ x) hi
  rw [intervalIntegral.integral_symm,he,intervalIntegral.integral_neg,neg_neg,
    intervalIntegral.integral_add (hi.const_mul _) (((pole_integrable hh (d-c)).intervalIntegrable (a:=a) (b:=b)).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,ht]

theorem integral {h c d : ℝ} (hh : 0<h) (hcd : c ≠ d) :
    Tendsto (fun x : ℝ => ∫ t in x..-x, integrand h c d t) atTop
      (𝓝 (if c<d then -2*(π:ℂ)*(c+d) else 0)) := by
  have ht := intervalIntegral_tendsto_integral (pole_integrable hh (d-c))
    tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨h₁,h₂⟩ := wave_limit h (d-c)
  have hu := ((h₁.sub h₂).const_mul (2*(c:ℂ)/(d-c))).add
    (ht.const_mul (((c:ℂ)+d)/(d-c)))
  rw [double_pole hh,sub_zero,mul_zero,zero_add] at hu
  simp_rw [finite hh hcd]
  convert hu using 2
  · rfl
  rcases hcd.lt_or_gt with hd|hd
  · rw [ite_eq_left hd,max_eq_left (sub_nonneg.mpr hd.le)]
    have hn := ofReal_ne_zero.mpr (sub_pos.mpr hd).ne'
    rw [ofReal_sub] at hn
    push_cast
    field_simp
  simp [ite_eq_right hd.not_gt,max_eq_right (sub_nonpos.mpr hd.le)]

/-- The normalized coefficient of the first-order driving term. -/
theorem conversion {h c d H : ℝ} (hh : 0<h) (hc : 0<c) (hd : 0<d) (hH : 0<H)
    (hcd : c ≠ d) (A : ℝ) :
    Tendsto (fun x : ℝ => (A:ℂ) / (2*I*H*Real.sqrt (d*c)) *
      (∫ t in x..-x, integrand h c d t)) atTop
      (𝓝 (if c<d then I*π*A/H*((c:ℂ)+d)/Real.sqrt (d*c) else 0)) := by
  have h := (integral hh hcd).const_mul ((A:ℂ)/(2*I*H*Real.sqrt (d*c)))
  convert h using 2
  split
  · have hu := ofReal_ne_zero.mpr hH.ne'
    have hv := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hd hc)).ne'
    field_simp [I_ne_zero]
    ring_nf
    rw [I_sq]
    ring
  simp

end Nilpotent.Born
