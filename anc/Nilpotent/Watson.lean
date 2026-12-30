import Nilpotent.Legendre
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim

noncomputable section
namespace Nilpotent.Legendre
open MeasureTheory Filter Set Real
open scoped Topology

def time (y x : ℝ) := (log (2*y-x)-log x)/2
def wave (a t : ℝ) := Complex.exp (Complex.I*a*t)
def boost (a y : ℝ) := wave a (log (2*y)/2)
def integral (f : ℝ → ℂ) (y : ℝ) :=
  ∫ t in Ioi (0:ℝ), ↑(y * d t * exp (y*u t-y)) * f t

lemma wave_norm (a t : ℝ) : ‖wave a t‖ = 1 := by simp [wave,Complex.norm_exp]
lemma boost_norm (a y : ℝ) : ‖boost a y‖ = 1 := wave_norm _ _

lemma time_pos {x y : ℝ} (hx : 0 < x) (hxy : x < y) : 0 < time y x :=
  div_pos (sub_pos.mpr (log_lt_log hx (by linarith))) (by norm_num)

lemma tanh_aux (t : ℝ) : u t = (exp (2*t)-1)/(exp (2*t)+1) := by
  rw [u,tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,exp_neg,two_mul,exp_add]
  field_simp

lemma back {x y : ℝ} (hx : 0 < x) (hxy : x < y) : y*(1-u (time y x)) = x := by
  have := hx.trans hxy
  rw [tanh_aux,time,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),exp_sub,exp_log (by linarith),exp_log hx]
  field_simp
  ring

lemma im_time {y : ℝ} (hy : 0 < y) : time y '' Ioo 0 y = Ioi 0 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact time_pos hx.1 hx.2
  intro t ht
  have ht' : 0 < t := ht
  have he : 1 < exp (2*t) := one_lt_exp_iff.mpr (by positivity)
  let x := 2*y/(exp (2*t)+1)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < y := by
    unfold x; rw [div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨x,⟨hx,hx'⟩,?_⟩
  rw [time,← log_div (by linarith : 2*y-x ≠ 0) hx.ne',
      show (2*y-x)/x = exp (2*t) by unfold x; field_simp; ring,log_exp]
  ring

lemma time_der {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    HasDerivAt (time y) (-(y*d (time y x))⁻¹) x := by
  have hi := hx.trans hxy
  have h2 : 0 < 2*y-x := by linarith
  have eq : u (time y x) = 1-x/y := by field_simp; linarith [back hx hxy]
  apply (((((hasDerivAt_id' x).const_sub (2*y)).log h2.ne').sub
    ((hasDerivAt_id' x).log hx.ne')).div_const 2).congr_deriv
  rw [d,eq,show 1-(1-x/y)^2 = x*(2*y-x)/y^2 by field_simp; ring]
  field_simp; ring

lemma subst (f : ℝ → ℂ) {y : ℝ} (hy : 0 < y) :
    integral f y = ∫ x in Ioo (0:ℝ) y, (exp (-x) : ℂ)*f (time y x) := by
  have hi : InjOn (time y) (Ioo 0 y) := by
    intro a ha b hb he
    rw [← back ha.1 ha.2,he,back hb.1 hb.2]
  rw [integral,← im_time hy,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x hx => (time_der hx.1 hx.2).hasDerivWithinAt) hi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have h := d_pos (time y x)
  dsimp only
  rw [abs_neg,abs_of_pos (by positivity),Complex.real_smul,
     show y*u (time y x)-y = -x by linarith [back hx.1 hx.2]]
  push_cast
  have := Complex.ofReal_ne_zero.mpr hy.ne'
  have := Complex.ofReal_ne_zero.mpr h.ne'
  field_simp

lemma time_top (x : ℝ) : Tendsto (fun y => time y x) atTop atTop := by
  have p : Tendsto (fun y : ℝ => 2*y-x) atTop atTop :=
    tendsto_atTop_add_const_right _ (-x) (tendsto_id.const_mul_atTop (by norm_num))
  exact (tendsto_atTop_add_const_right _ (-(log x)) (tendsto_log_atTop.comp p)).atTop_div_const
    (by norm_num)

lemma arg_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y => time y x - log (2*y)/2) atTop (𝓝 (-log x/2)) := by
  have u : Tendsto (fun y : ℝ => 2*y) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have a := (((u.const_div_atTop x).const_sub 1).log (by norm_num)).sub_const (log x)
  norm_num at a
  apply (a.div_const 2).congr'
  filter_upwards [eventually_gt_atTop x] with y hy
  have hy0 := hx.trans hy
  rw [show 1-x/(2*y)=(2*y-x)/(2*y) by field_simp,
      log_div (by linarith) (by linarith),time]
  ring

lemma wavlim {x : ℝ} (hx : 0 < x) (a : ℝ) :
    Tendsto (fun y => boost (-a) y * wave a (time y x)) atTop
      (𝓝 ((x:ℂ)^(-Complex.I*(a/2:ℝ)))) := by
  have h := ((Complex.continuous_ofReal.tendsto _).comp (arg_limit hx)).const_mul
    (Complex.I*a)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),← Complex.ofReal_log hx.le,
      show (↑(log x):ℂ)*(-Complex.I*(a/2:ℝ)) = Complex.I*a*↑(-log x/2) by push_cast;ring]
  apply ((Complex.continuous_exp.tendsto _).comp h).congr
  intro y
  simp only [Function.comp_apply,boost,wave,← Complex.exp_add]
  congr 1; push_cast; ring

lemma dom {f : ℝ → ℂ} (cf : Continuous f) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ t, 0 ≤ t → ‖f t‖ ≤ C) {p : ℝ → ℂ} (hp : ∀ y, ‖p y‖ = 1)
    {l : ℝ → ℂ} (hl : ∀ x : ℝ, 0 < x → Tendsto (fun y => p y * f (time y x)) atTop (𝓝 (l x))) :
    Tendsto (fun y => p y * integral f y) atTop
      (𝓝 (∫ x in Ioi (0:ℝ), (exp (-x) : ℂ)*l x)) := by
  let T (y : ℝ) := (Iio y).indicator fun x => (exp (-x) : ℂ)*(p y * f (time y x))
  have b : IntegrableOn (fun x : ℝ => exp (-x)*C) (Ioi 0) := by
    have g : IntegrableOn (fun x : ℝ => exp (-x)) (Ioi 0) := by
      simpa using Real.GammaIntegral_convergent one_pos
    exact g.mul_const _
  have e : ∀ᶠ y in atTop, ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), ‖T y x‖ ≤ exp (-x)*C := by
    apply Eventually.of_forall
    intro y
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    by_cases hy : x < y
    · rw [show T y x = _ from indicator_of_mem (show x ∈ Iio y from hy) _,norm_mul,
        norm_mul,hp,one_mul,Complex.norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hf _ (time_pos hx hy).le) (exp_pos _).le
    · simp only [T,indicator_of_notMem (show x ∉ Iio y from hy),norm_zero]
      positivity
  have m : ∀ᶠ y in atTop, AEStronglyMeasurable (T y) (volume.restrict (Ioi 0)) := by
    apply Eventually.of_forall
    intro y
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ measurableSet_Iio
    have mt : Measurable (time y) := by unfold time; fun_prop
    exact (by fun_prop : Measurable (fun x : ℝ => (exp (-x):ℂ))).mul
      (measurable_const.mul (cf.measurable.comp mt))
  have k : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), Tendsto (fun y => T y x) atTop
      (𝓝 ((exp (-x):ℂ)*l x)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    apply ((hl x hx).const_mul _).congr'
    filter_upwards [eventually_gt_atTop x] with y hy
    simp [T,hy]
  apply (tendsto_integral_filter_of_dominated_convergence _ m e b k).congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  unfold T; rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      inter_comm,Ioi_inter_Iio,subst f hy,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  dsimp; ring

lemma watson {f : ℝ → ℂ} (cf : Continuous f) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ t, 0 ≤ t → ‖f t‖ ≤ C) {a : ℝ} {l : ℂ}
    (hl : Tendsto (fun t => f t * wave (-a) t) atTop (𝓝 l)) :
    Tendsto (fun y => boost (-a) y * integral f y) atTop
      (𝓝 (l * Complex.Gamma (1-Complex.I*(a/2:ℝ)))) := by
  have e : 0 < (1-Complex.I*(a/2:ℝ) : ℂ).re := by simp
  rw [Complex.Gamma_eq_integral e,Complex.GammaIntegral,← integral_const_mul]
  simp_rw [show (1-Complex.I*(a/2:ℝ):ℂ)-1 = -Complex.I*(a/2:ℝ) by ring,
    mul_left_comm l]
  apply dom cf hc hf (boost_norm _)
  intro x hx
  apply ((hl.comp (time_top x)).mul (wavlim hx a)).congr
  intro y
  simp only [Function.comp_apply]
  rw [mul_mul_mul_comm,show wave (-a) (time y x)*wave a (time y x)=1 by
    unfold wave; rw [← Complex.exp_add];push_cast;ring_nf;simp, mul_one, mul_comm]
end Nilpotent.Legendre
