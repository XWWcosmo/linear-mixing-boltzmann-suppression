import Nilpotent.Legendre
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.LinearCombination

/-! # The half-line moment recurrence and its oscillatory boundary -/
noncomputable section
namespace Nilpotent.Legendre
open MeasureTheory Set Filter Topology Complex

def L (w : ℝ → ℝ) (s : ℂ) := ∫ t in Ioi (0:ℝ), (u t : ℂ) * (d t : ℂ)^s * (w t : ℂ)

def powD (s : ℂ) (t : ℝ) := (d t : ℂ)^s
def test (s : ℂ) (t : ℝ) := (u t : ℂ) * (d t : ℂ)^s
def test' (s : ℂ) (t : ℝ) := ((2*s+1)*(d t:ℂ)-2*s) * (d t : ℂ)^s

theorem dderiv (t : ℝ) : HasDerivAt d (-2*u t*d t) t := by
  apply (((du t).pow 2).const_sub 1).congr_deriv
  norm_num

theorem dpowD (s : ℂ) (t : ℝ) :
    HasDerivAt (powD s) (-2*s*u t*(d t:ℂ)^s) t := by
  have hp := d_pos t
  have hl := (dderiv t).log hp.ne'
  have he := (hl.ofReal_comp.mul_const s).cexp
  have hh : powD s = fun y => exp (↑(Real.log (d y)) * s) := by
    funext y
    rw [powD, cpow_def_of_ne_zero (ofReal_ne_zero.mpr (d_pos y).ne'),
      ← ofReal_log (d_pos y).le]
  rw [hh]
  apply he.congr_deriv
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hp.ne'), ← ofReal_log hp.le,
    mul_div_cancel_right₀ _ hp.ne']
  push_cast
  ring

theorem dtest (s : ℂ) (t : ℝ) : HasDerivAt (test s) (test' s t) t := by
  apply ((du t).ofReal_comp.fun_mul (dpowD s t)).congr_deriv
  simp only [test', powD, d, ofReal_sub, ofReal_one, ofReal_pow]
  ring

theorem dtest' (s : ℂ) (t : ℝ) :
    HasDerivAt (test' s) ((4*s^2 - (2*s+1)*(2*s+2)*(d t:ℂ))*test s t) t := by
  apply ((((dderiv t).ofReal_comp.const_mul (2*s+1)).sub_const (2*s)).fun_mul
    (dpowD s t)).congr_deriv
  simp only [test, powD]
  push_cast
  ring

theorem uform (t : ℝ) : u t = (1 - Real.exp (-2*t))/(1 + Real.exp (-2*t)) := by
  unfold u
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
    show -2*t = -(t+t) by ring, Real.exp_neg, Real.exp_add]
  field_simp

theorem dform (t : ℝ) : d t = (1+u t)^2 * Real.exp (-2*t) := by
  unfold d
  rw [uform]
  field_simp
  ring

theorem ulimit : Tendsto u atTop (𝓝 1) := by
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0))
  simp only [Function.comp_def, id_eq] at h
  simpa [show u = _ from funext uform] using!
    ((h.const_sub 1).div (h.const_add 1) (by norm_num))

theorem dlimit : Tendsto d atTop (𝓝 0) := by
  simpa using! (ulimit.pow 2).const_sub 1

theorem powD_zero (s : ℂ) (hs : 0 < s.re) : Tendsto (powD s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [powD, norm_cpow_eq_rpow_re_of_pos (d_pos _)]
  simpa [Real.zero_rpow hs.ne'] using dlimit.rpow_const (p := s.re) (Or.inr hs.le)

theorem powD_integrable (s : ℂ) (hs : 0 < s.re) : IntegrableOn (powD s) (Ioi 0) := by
  have hc : Continuous (powD s) := continuous_iff_continuousAt.mpr fun t => (dpowD s t).continuousAt
  have hn : -2*s.re < 0 := by linarith
  refine ((integrableOn_exp_mul_Ioi hn 0).const_mul ((4:ℝ)^s.re)).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [powD, norm_cpow_eq_rpow_re_of_pos (d_pos _),
    show -2*s.re*t = (-2*t)*s.re by ring, Real.exp_mul,
    ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (Real.exp_pos _).le]
  apply Real.rpow_le_rpow (d_pos _).le _ hs.le
  rw [dform]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  unfold u
  nlinarith [Real.neg_one_lt_tanh t, Real.tanh_lt_one t]

variable {q ρ : ℝ} (f : Sol q ρ)
def Sol.bracket (s : ℂ) (t : ℝ) := test s t * f.v t - test' s t * f.w t

theorem Sol.dbracket (s : ℂ) (t : ℝ) :
    HasDerivAt (f.bracket s)
      ((q + (2*s+1)*(2*s+2)) * (test (s+1) t * f.w t) -
       (4*s^2 + ρ^2) * (test s t * f.w t)) t := by
  apply (((dtest s t).fun_mul (f.dv t).ofReal_comp).fun_sub
    ((dtest' s t).fun_mul (f.dw t).ofReal_comp)).congr_deriv
  unfold test
  rw [cpow_add _ _ (ofReal_ne_zero.mpr (d_pos t).ne'), cpow_one]
  push_cast
  ring

variable (hb : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |f.w t| ≤ C ∧ |f.v t| ≤ C)
include hb

theorem Sol.integrable (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun t => test s t * ↑(f.w t)) (Ioi (0:ℝ)) := by
  obtain ⟨C,h⟩ := hb
  have hc : Continuous (fun t => test s t * ↑(f.w t)) := continuous_iff_continuousAt.mpr
    fun t => ((dtest s t).fun_mul (f.dw t).ofReal_comp).continuousAt
  refine ((powD_integrable s hs).norm.mul_const C).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [norm_mul, test, powD, norm_real, Real.norm_eq_abs]
  exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_tanh_lt_one t).le)
    (h t ht.out.le).1 (abs_nonneg _) (norm_nonneg _)

private theorem Sol.zero_times {g : ℝ → ℂ} (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t => g t * (f.w t:ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun t => g t * (f.v t:ℂ)) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := hb
  constructor
  · apply hg.zero_mul_isBoundedUnder_le
    apply isBoundedUnder_of_eventually_le (a := C)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa using (h t ht).1
  apply hg.zero_mul_isBoundedUnder_le
  apply isBoundedUnder_of_eventually_le (a := C)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simpa using (h t ht).2

omit hb in
private theorem Sol.at_zero (s : ℂ) : f.bracket s 0 = 0 := by
  simp [Sol.bracket, test, u, f.w0]

theorem Sol.recur (s : ℂ) (hs : 0 < s.re) :
    (4*s^2 + ρ^2) * L f.w s = (q + (2*s+1)*(2*s+2)) * L f.w (s+1) := by
  have ht : Tendsto (test s) atTop (𝓝 0) := by
    simpa using! ulimit.ofReal.mul (powD_zero s hs)
  have hd : Tendsto (test' s) atTop (𝓝 0) := by
    simpa using! (((dlimit.ofReal.const_mul (2*s+1)).sub_const (2*s)).mul (powD_zero s hs))
  have hz : Tendsto (f.bracket s) atTop (𝓝 0) := by
    simpa using! ((f.zero_times hb ht).2.sub (f.zero_times hb hd).1)
  have h₁ := (f.integrable hb (s+1) (by simp; linarith)).const_mul
    ((q:ℂ) + (2*s+1)*(2*s+2))
  have h₂ := (f.integrable hb s hs).const_mul (4*s^2 + (ρ:ℂ)^2)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => f.dbracket s t)
    (h₁.sub h₂) hz
  rw [f.at_zero, sub_zero, integral_sub h₁ h₂, integral_const_mul, integral_const_mul] at he
  exact (sub_eq_zero.mp he).symm

omit hb in
private theorem phase_fact (ρ t : ℝ) :
    (d t : ℂ)^(I*ρ/2) =
      (↑((1+u t)^2 : ℝ) : ℂ)^(I*ρ/2) * exp (-I*ρ*t) := by
  have hp : 0 < 1 + u t := by unfold u; linarith [Real.neg_one_lt_tanh t]
  have ha : 0 < (1+u t)^2 := by positivity
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (d_pos t).ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne'),
    ← ofReal_log (d_pos t).le, ← ofReal_log ha.le, ← exp_add, dform,
    Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp]
  push_cast
  congr 1
  ring

private theorem Sol.limit_bracket {ℓ : ℂ} (hl : Tendsto f.out atTop (𝓝 ℓ)) :
    Tendsto (f.bracket (I*ρ/2)) atTop (𝓝 ((4:ℂ)^(I*ρ/2) * ℓ)) := by
  let s : ℂ := I*ρ/2
  have hp : Tendsto (fun t => (↑((1+u t)^2 : ℝ) : ℂ)^s) atTop (𝓝 ((4:ℂ)^s)) := by
    have h := (((ulimit.const_add 1).pow 2).ofReal).cpow (tendsto_const_nhds (x:=s))
      (ofReal_mem_slitPlane.mpr (by norm_num))
    norm_num at h
    simpa using h
  have hu : Tendsto (fun t => (u t:ℂ)-1) atTop (𝓝 0) := by
    simpa using ulimit.ofReal.sub_const 1
  have hd : Tendsto (fun t => (2*s+1)*(d t:ℂ)) atTop (𝓝 0) := by
    simpa using dlimit.ofReal.const_mul (2*s+1)
  have hpow : IsBoundedUnder (· ≤ ·) atTop ((fun z : ℂ => ‖z‖) ∘ powD s) := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards with t
    rw [Function.comp_apply, powD, norm_cpow_eq_rpow_re_of_pos (d_pos t)]
    simp [s]
  have hu' := (f.zero_times hb (hu.zero_mul_isBoundedUnder_le hpow)).2
  have hd' := (f.zero_times hb (hd.zero_mul_isBoundedUnder_le hpow)).1
  have hmain := ((hp.mul hl).add hu').sub hd'
  rw [add_zero, sub_zero] at hmain
  apply hmain.congr'
  filter_upwards with t
  simp only [Sol.bracket, Sol.out, test, test', powD, s, phase_fact]
  ring

theorem Sol.boundary {ℓ : ℂ} (hl : Tendsto f.out atTop (𝓝 ℓ)) :
    let s := I*ρ/2
    (q + (2*s+1)*(2*s+2)) * L f.w (s+1) = (4:ℂ)^s * ℓ := by
  intro s
  have hs : 4*s^2 + (ρ:ℂ)^2 = 0 := by
    unfold s
    linear_combination (ρ:ℂ)^2 * I_sq
  have hd (t : ℝ) : HasDerivAt (f.bracket s)
      (((q:ℂ)+(2*s+1)*(2*s+2)) * (test (s+1) t * f.w t)) t := by
    simpa only [hs, zero_mul, sub_zero] using f.dbracket s t
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t)
    ((f.integrable hb (s+1) (by simp [s])).const_mul _) (f.limit_bracket hb hl)
  rw [f.at_zero, sub_zero, integral_const_mul] at he
  exact he

end Nilpotent.Legendre
