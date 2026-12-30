import Nilpotent.Watson
import Nilpotent.Laplace
noncomputable section
namespace Nilpotent.Legendre
open Real Filter MeasureTheory Set
open scoped Topology

def negE (x : ℝ) := exp (-x)
def side (b : Bool) := if b then cosh else sinh
def sign (b : Bool) : ℝ := if b then 1 else -1

lemma side_cont (b : Bool) : Continuous (side b) := by cases b <;> simp [side] <;> fun_prop
lemma pos_u {t : ℝ} (h : 0 ≤ t) : 0 ≤ u t := by
  rw [tanh_aux]
  exact div_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))) (by positivity)

lemma side_eq (b : Bool) (w : ℝ → ℝ) (hw : Regular w) (n : ℕ) (y : ℝ) :
    2*K (side b) w n y = K exp w n y + sign b * K negE w n y := by
  have hn := kernel_sum (by unfold negE; fun_prop : Continuous negE) hw n y
  unfold K
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (kernel_sum continuous_exp hw n y) (hn.const_mul _)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  cases b <;> simp [kernel,side,sign,negE,cosh_eq,sinh_eq] <;> ring

private lemma mul_one_aux {r s : ℝ} (a : r ≤ 1) (b : 0 ≤ s) (c : s ≤ 1) : r*s ≤ 1 :=
  (mul_le_of_le_one_left b a).trans c
lemma K_neg {w : ℝ → ℝ} (hw : Regular w) (n : ℕ) :
    Tendsto (fun y => y*exp (-y)*K negE w n y) atTop (𝓝 0) := by
  have g : Tendsto (fun y : ℝ => y*exp (-y)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  apply g.zero_mul_isBoundedUnder_le
  obtain ⟨C,h⟩ := hw.2
  apply isBoundedUnder_of_eventually_le (a:=∫ t in Ioi (0:ℝ), d t*C)
  filter_upwards [eventually_ge_atTop 0] with y hy
  apply norm_integral_le_of_norm_le (d_sum.mul_const C)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have a : |u t| ≤ 1 := (Real.abs_tanh_lt_one t).le
  have b : negE (y*u t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hy (pos_u (le_of_lt ht))))
  rw [kernel,norm_mul,norm_mul,norm_mul,norm_pow,norm_eq_abs,abs_of_pos (d_pos _),
    norm_eq_abs,norm_eq_abs,norm_eq_abs,abs_of_pos (show 0 < negE _ from exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (d_pos _).le
  exact (mul_le_of_le_one_left (abs_nonneg _) (mul_one_aux
    (pow_le_one₀ (abs_nonneg _) a) (exp_pos _).le b)).trans (h _ (le_of_lt ht))

lemma K_decay {w : ℝ → ℝ} (hw : Regular w) (n : ℕ) (b : Bool) :
    Tendsto (fun y => exp (-y)*K (side b) w n y) atTop (𝓝 0) := by
  obtain ⟨C,h⟩ := hw.2
  have e : Tendsto (fun y => exp (-y)*K exp w n y) atTop (𝓝 0) := by
    let F := fun y t => exp (-y)*kernel exp w n y t
    have a : ∀ᶠ y in atTop, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖F y t‖ ≤ d t*C := by
      filter_upwards [eventually_ge_atTop 0] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have k : exp (-y)*exp (y*u t) ≤ 1 := by
        rw [← exp_add,exp_le_one_iff]
        nlinarith [show u t < 1 from Real.tanh_lt_one _]
      have z : |u t| ≤ 1 := (Real.abs_tanh_lt_one t).le
      rw [show F y t = d t * ((u t^n*(exp (-y)*exp (y*u t)))*w t) by unfold F kernel; ring]
      rw [norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos (d_pos _),abs_of_pos (by positivity : 0 < exp _ * exp _)]
      apply mul_le_mul_of_nonneg_left _ (d_pos _).le
      exact (mul_le_of_le_one_left (abs_nonneg _) (mul_one_aux
        (pow_le_one₀ (abs_nonneg _) z) (by positivity) k)).trans (h _ (le_of_lt ht))
    have lim (t : ℝ) : Tendsto (fun y => F y t) atTop (𝓝 0) := by
      have e : 0 < 1-u t := sub_pos.mpr (tanh_lt_one t)
      have r := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const e)).mul_const
        (d t*u t^n*w t)
      rw [zero_mul] at r
      apply r.congr; intro y
      simp only [Function.comp_apply,id_eq,F,kernel,show -(y*(1-u t)) = -y+y*u t by ring,exp_add]
      ring
    have r := tendsto_integral_filter_of_dominated_convergence (F:=F) (f:=fun _ => 0) _
      (.of_forall fun y => (kernel_meas continuous_exp hw n y).const_mul _)
      a (d_sum.mul_const C) (.of_forall lim)
    simpa [F,K,integral_const_mul] using r
  have g := (K_neg hw n).div_atTop tendsto_id
  have r := (e.add (g.const_mul (sign b))).div_const 2
  norm_num at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  have he := side_eq b w hw n y
  field_simp
  linear_combination -he

variable {q ρ : ℝ} (f : Sol q ρ)

def function (n : ℕ) (t : ℝ) : ℂ :=
  ↑(u t ^ n) * (↑(f.v t) + Complex.I*ρ*f.w t)

lemma integral_K (hw : Regular f.w) (hv : Regular f.v) (n : ℕ) (y : ℝ) :
    integral (function f n) y =
      ↑(y*exp (-y)) * (↑(K exp f.v n y)+Complex.I*ρ*K exp f.w n y) := by
  have iw := (kernel_sum continuous_exp hw n y).ofReal (𝕜:=ℂ)
  have iv := (kernel_sum continuous_exp hv n y).ofReal (𝕜:=ℂ)
  unfold K
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add (by exact iv) (by exact iw.const_mul (Complex.I*ρ)),← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [function,kernel,exp_sub,exp_neg]
  push_cast
  ring

def goal (ρ : ℝ) (l : ℂ) := l * Complex.Gamma (1-Complex.I*(ρ/2:ℝ))
def mul (ρ y : ℝ) := boost (-ρ) y * ↑(exp (-y))

lemma combo_limit (hw : Regular f.w) (hv : Regular f.v) {l : ℂ}
    (hl : Tendsto f.out atTop (𝓝 l)) (b c : Bool) (n : ℕ) :
    Tendsto (fun y => mul ρ y * ↑y *
      (↑(K (side b) f.v n y)+Complex.I*ρ*K (side c) f.w n y)) atTop (𝓝 (goal ρ l/2)) := by
  have cf : Continuous (function f n) := by
    have := hw.1
    have := hv.1
    have : Continuous u := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
    unfold function; fun_prop
  obtain ⟨C,hc⟩ := hw.2
  obtain ⟨D,hd⟩ := hv.2
  have cp := (abs_nonneg _).trans (hc 0 le_rfl)
  have dp := (abs_nonneg _).trans (hd 0 le_rfl)
  have bound (t : ℝ) (ht : 0 ≤ t) : ‖function f n t‖ ≤ D+|ρ| *C := by
    rw [function,norm_mul,Complex.norm_real,norm_eq_abs,abs_pow]
    apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _)
      (Real.abs_tanh_lt_one _).le)).trans
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
      Complex.norm_real,norm_eq_abs,norm_eq_abs,norm_eq_abs]
    exact add_le_add (hd _ ht) (mul_le_mul_of_nonneg_left (hc _ ht) (abs_nonneg _))
  have e : Tendsto (fun t => function f n t * wave (-ρ) t) atTop (𝓝 l) := by
    have g := ((Complex.continuous_ofReal.tendsto _).comp (u_one.pow n)).mul hl
    rw [one_pow,Complex.ofReal_one,one_mul] at g
    apply g.congr
    intro t
    simp [function,Sol.out,wave,mul_assoc]
  have a := watson cf (by positivity) bound e
  have t := ((Complex.continuous_ofReal.tendsto _).comp (K_neg hv n)).const_mul (sign b : ℂ)
  have k := ((Complex.continuous_ofReal.tendsto _).comp (K_neg hw n)).const_mul
    (Complex.I*ρ*sign c)
  have h := (t.add k)
  simp only [Complex.ofReal_zero,mul_zero,add_zero] at h
  have z := h.zero_mul_isBoundedUnder_le (g:=boost (-ρ))
    (isBoundedUnder_of_eventually_le (a:=1) (.of_forall fun _ => (boost_norm _ _).le))
  have r := (a.add z).div_const 2
  rw [add_zero] at r
  apply r.congr
  intro y
  simp only [Function.comp_apply,integral_K f hw hv,mul]
  push_cast
  have eq (w : ℝ → ℝ) (h : Regular w) (p : Bool) :
      (K (side p) w n y:ℂ) = (↑(K exp w n y)+↑(sign p)*↑(K negE w n y))/2 := by
    have ec := congrArg Complex.ofReal (side_eq p w h n y)
    push_cast at ec; linear_combination ec/2
  rw [eq _ hv,eq _ hw]
  ring
end Nilpotent.Legendre
