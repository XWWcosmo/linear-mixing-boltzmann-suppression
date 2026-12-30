import Nilpotent.Transform
import Nilpotent.LegendreODE

/-! # Hyperbolic transform of the real auxiliary wave
Differentiation is local in the transform variable. All integrations by parts
are on the open half-line with both endpoint contributions evaluated.
-/
noncomputable section
namespace Nilpotent.Legendre
open MeasureTheory Real Filter Topology Set

theorem u_one : Tendsto u atTop (𝓝 1) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
  have hh := (h.const_sub 1).div (h.const_add 1) (by norm_num)
  norm_num at hh
  apply hh.congr
  intro x
  rw [Pi.div_apply,u,tanh_eq,exp_neg]
  field_simp

theorem d_zero : Tendsto d atTop (𝓝 0) := by
  unfold d
  simpa using (u_one.pow 2).const_sub 1

theorem d_sum : Integrable d (volume.restrict (Ioi 0)) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ => du t) (fun t _ => (d_pos t).le) u_one

theorem d_deriv (t : ℝ) : HasDerivAt d (-2*u t*d t) t := by
  apply (((du t).pow 2).const_sub 1).congr_deriv
  norm_num

def Regular (w : ℝ → ℝ) := Continuous w ∧ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |w t| ≤ C

variable {g g' w : ℝ → ℝ}

theorem kernel_major (hg : Continuous g) (hw : Regular w) (n : ℕ) (y : ℝ) :
    ∃ C, ∀ t : ℝ, 0 ≤ t → ∀ z ∈ Metric.ball y 1,
      ‖u t^n * g (z*u t) * w t‖ ≤ C := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (-(|y|+1)) (|y|+1)) hg.continuousOn
  obtain ⟨B,hB⟩ := hw.2
  refine ⟨1*A*B,fun t ht z hz => ?_⟩
  have ht' : |u t| ≤ 1 := (Real.abs_tanh_lt_one t).le
  have e : z*u t ∈ Icc (-(|y|+1)) (|y|+1) := by
    rw [mem_Icc,← abs_le,abs_mul]
    rw [Metric.mem_ball,Real.dist_eq] at hz
    nlinarith [abs_sub_abs_le_abs_sub z y, mul_le_mul_of_nonneg_left ht' (abs_nonneg z)]
  have h₁ := hA _ e
  have h₂ := hB t ht
  rw [norm_mul,norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs (w t)]
  exact mul_le_mul (mul_le_mul (pow_le_one₀ (abs_nonneg _) ht') h₁ (norm_nonneg _) zero_le_one)
    h₂ (abs_nonneg _) (mul_nonneg zero_le_one ((norm_nonneg _).trans h₁))

theorem kernel_meas (hg : Continuous g) (hw : Regular w) (n : ℕ) (y : ℝ) :
    AEStronglyMeasurable (kernel g w n y) (volume.restrict (Ioi 0)) := by
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun t => (du t).continuousAt
  have hd : Continuous d := continuous_iff_continuousAt.mpr fun t => (d_deriv t).continuousAt
  have hc := hw.1
  apply Continuous.aestronglyMeasurable
  unfold kernel
  fun_prop

theorem kernel_bound (hg : Continuous g) (hw : Regular w) (n : ℕ) (y : ℝ) :
    ∃ C, ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ z ∈ Metric.ball y 1,
      ‖kernel g w n z t‖ ≤ d t * C := by
  obtain ⟨C,hC⟩ := kernel_major hg hw n y
  refine ⟨C, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
  rw [kernel,norm_mul,Real.norm_eq_abs,abs_of_pos (d_pos t)]
  exact mul_le_mul_of_nonneg_left (hC t (le_of_lt ht) z hz) (d_pos t).le

theorem kernel_sum (hg : Continuous g) (hw : Regular w) (n : ℕ) (y : ℝ) :
    Integrable (kernel g w n y) (volume.restrict (Ioi 0)) := by
  obtain ⟨C,hC⟩ := kernel_bound hg hw n y
  exact (d_sum.mul_const C).mono' (kernel_meas hg hw n y)
    (hC.mono fun _ ht => ht y (Metric.mem_ball_self one_pos))

theorem kernel_lim (hg : Continuous g) (hw : Regular w) (n : ℕ) (y : ℝ) :
    Tendsto (kernel g w n y) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := kernel_major hg hw n y
  apply d_zero.zero_mul_isBoundedUnder_le
  apply isBoundedUnder_of_eventually_le
  filter_upwards [eventually_ge_atTop 0] with t ht using hC t ht y (Metric.mem_ball_self one_pos)

theorem derivative_K (hg : ∀ x, HasDerivAt g (g' x) x) (hc : Continuous g')
    (hw : Regular w) (n : ℕ) (y : ℝ) :
    HasDerivAt (K g w n) (K g' w (n+1) y) y := by
  have cg := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  obtain ⟨C,hC⟩ := kernel_bound hc hw (n+1) y
  have dh (t z : ℝ) : HasDerivAt (fun z => kernel g w n z t) (kernel g' w (n+1) z t) z := by
    have h := (hg (z*u t)).comp (h:=fun x : ℝ => x * u t) z ((hasDerivAt_id' z).mul_const (u t))
    unfold kernel
    apply (((h.const_mul (u t^n)).mul_const (w t)).const_mul (d t)).congr_deriv
    ring
  have e := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=kernel g w n)
    (F':=kernel g' w (n+1)) (Metric.ball_mem_nhds y one_pos)
    (Eventually.of_forall (kernel_meas cg hw n)) (kernel_sum cg hw n y)
    (kernel_meas hc hw (n+1) y) hC (d_sum.mul_const C) (Eventually.of_forall fun t z _ => dh t z)
  exact e.2

theorem sum_int {a b : ℝ → ℝ} {μ : Measure ℝ} (ha : Integrable a μ) (hb : Integrable b μ) :
    Integrable (fun x => a x + b x) μ := ha.add hb

namespace Sol
variable {q ρ : ℝ} (f : Sol q ρ) (hw : Regular f.w) (hv : Regular f.v)

include hw hv

theorem intC (y : ℝ) :
    2*K cosh f.w 1 y + y*(K sinh f.w 2 y - K sinh f.w 0 y) = K cosh f.v 0 y := by
  let g (t : ℝ) := -2 * kernel cosh f.w 1 y t +
    y * (kernel sinh f.w 0 y t - kernel sinh f.w 2 y t) + kernel cosh f.v 0 y t
  have hd (t : ℝ) (_ : t ∈ Ici 0) : HasDerivAt (kernel cosh f.w 0 y) (g t) t := by
    have h := (d_deriv t).mul (((du t).const_mul y).cosh.mul (f.dw t))
    unfold kernel; simp only [pow_zero,one_mul]
    apply h.congr_deriv
    simp only [g,kernel,d,Pi.mul_apply]
    ring
  have a := kernel_sum continuous_cosh hw 1 y
  have b := kernel_sum continuous_sinh hw 0 y
  have c := kernel_sum continuous_sinh hw 2 y
  have e := kernel_sum continuous_cosh hv 0 y
  have ab := sum_int (a.const_mul (-2)) ((b.sub' c).const_mul y)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (ab.add e)
    (kernel_lim continuous_cosh hw 0 y)
  unfold g at h
  rw [integral_add ab e,integral_add (a.const_mul (-2)) ((b.sub' c).const_mul y),
    integral_const_mul,integral_const_mul,integral_sub b c] at h
  rw [show kernel cosh f.w 0 y 0 = 0 by simp [kernel,f.w0]] at h
  unfold K
  linear_combination -h

theorem intS (y : ℝ) :
    q*(K sinh f.w 2 y-K sinh f.w 0 y) + 2*K sinh f.v 1 y +
    y*(K cosh f.v 2 y-K cosh f.v 0 y) = -ρ^2*K sinh f.w 0 y := by
  let g (t : ℝ) := -2 * kernel sinh f.v 1 y t +
    y * (kernel cosh f.v 0 y t - kernel cosh f.v 2 y t) +
    q * (kernel sinh f.w 0 y t - kernel sinh f.w 2 y t) - ρ^2*kernel sinh f.w 0 y t
  have hd (t : ℝ) (_ : t ∈ Ici 0) : HasDerivAt (kernel sinh f.v 0 y) (g t) t := by
    have h := (d_deriv t).mul (((du t).const_mul y).sinh.mul (f.dv t))
    unfold kernel; simp only [pow_zero,one_mul]
    apply h.congr_deriv
    simp only [g,kernel,d,Pi.mul_apply]
    ring
  have a := kernel_sum continuous_sinh hv 1 y
  have b := kernel_sum continuous_cosh hv 0 y
  have c := kernel_sum continuous_cosh hv 2 y
  have e := kernel_sum continuous_sinh hw 0 y
  have r := kernel_sum continuous_sinh hw 2 y
  have ab := sum_int (a.const_mul (-2)) ((b.sub' c).const_mul y)
  have er := (e.sub' r).const_mul q
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((sum_int ab er).sub (e.const_mul (ρ^2)))
    (kernel_lim continuous_sinh hv 0 y)
  unfold g at h
  rw [integral_sub (sum_int ab er) (e.const_mul (ρ^2)),integral_add ab er,
    integral_add (a.const_mul (-2)) ((b.sub' c).const_mul y),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub b c,integral_sub e r] at h
  rw [show kernel sinh f.v 0 y 0 = 0 by simp [kernel,u]] at h
  unfold K
  linear_combination -h

theorem dA (y : ℝ) : HasDerivAt f.A (f.Ap y) y := by
  apply ((((derivative_K hasDerivAt_sinh continuous_cosh hw 0 y).const_mul q).add
    ((hasDerivAt_id' y).mul (derivative_K hasDerivAt_cosh continuous_sinh hv 0 y))
    ).div_const ρ).congr_deriv
  simp [Ap,add_assoc]

omit hv in
theorem dB (y : ℝ) : HasDerivAt f.B (f.Bp y) y := by
  apply ((hasDerivAt_id' y).mul (derivative_K hasDerivAt_sinh continuous_cosh hw 0 y)).congr_deriv
  simp [Bp]

theorem dAp (hρ : 0 < ρ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt f.Ap (f.A y - ρ * f.B y / y) y := by
  apply (((((derivative_K hasDerivAt_cosh continuous_sinh hw 1 y).const_mul q).add
    (derivative_K hasDerivAt_cosh continuous_sinh hv 0 y)).add
    ((hasDerivAt_id' y).mul (derivative_K hasDerivAt_sinh continuous_cosh hv 1 y))
    ).div_const ρ).congr_deriv
  unfold A B
  field_simp
  linear_combination f.intS hw hv y

theorem dBp (hρ : 0 < ρ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt f.Bp (f.B y - q*f.B y/y^2 + ρ * f.A y/y) y := by
  apply ((derivative_K hasDerivAt_sinh continuous_cosh hw 0 y).add
    ((hasDerivAt_id' y).mul (derivative_K hasDerivAt_cosh continuous_sinh hw 1 y))).congr_deriv
  unfold A B
  field_simp
  linear_combination y * f.intC hw hv y

omit hw hv in
theorem at_zero : f.A 0 = 0 ∧ f.B 0 = 0 ∧ f.Bp 0 = 0 := by simp [A,B,Bp,K,kernel]

theorem slope : f.Ap 0 = (q+2)/ρ * f.moment := by
  have h := f.intC hw hv 0
  simp only [zero_mul,add_zero] at h
  have e : K cosh f.w 1 0 = f.moment := by
    unfold K moment
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by simp [kernel]; ring
  unfold Ap
  rw [← h, e]
  ring

omit hw hv in
theorem regular (hq : 0 < q) (hρ : 0 < ρ) : Regular f.w ∧ Regular f.v := by
  obtain ⟨C,hC⟩ := f.bounded hq hρ
  exact ⟨⟨continuous_iff_continuousAt.mpr fun t => (f.dw t).continuousAt, C,
    fun t ht => (hC t ht).1⟩, ⟨continuous_iff_continuousAt.mpr fun t => (f.dv t).continuousAt,
    C,fun t ht => (hC t ht).2⟩⟩

omit hw hv in
theorem Ap_zero (hq : 0 < q) (hρ : 0 < ρ) : f.Ap 0 = (q+2)/ρ * f.moment :=
  f.slope (f.regular hq hρ).1 (f.regular hq hρ).2

theorem Ap_cont : Continuous f.Ap := by
  apply continuous_iff_continuousAt.mpr
  intro y
  exact (((((derivative_K hasDerivAt_cosh continuous_sinh hw 1 y).const_mul q).add
    (derivative_K hasDerivAt_cosh continuous_sinh hv 0 y)).add
    ((hasDerivAt_id' y).mul (derivative_K hasDerivAt_sinh continuous_cosh hv 1 y))
    ).div_const ρ).continuousAt

omit hv in
theorem Bp_cont : Continuous f.Bp := by
  apply continuous_iff_continuousAt.mpr
  intro y
  exact ((derivative_K hasDerivAt_sinh continuous_cosh hw 0 y).add
    ((hasDerivAt_id' y).mul (derivative_K hasDerivAt_cosh continuous_sinh hw 1 y))).continuousAt
