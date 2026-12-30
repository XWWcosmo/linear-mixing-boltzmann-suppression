import Nilpotent.RaysLimit
import Nilpotent.Critical

/-! Appendix E. Amplitude asymptotics and the finite-mass bound, in units H = 1.
The input m is the signed bare mass squared. We first use μ as the
coordinate along the fixed-mass curve, then express the limits in terms of the mixing. -/
noncomputable section
namespace Nilpotent.AppE
open Vertical Signals Real Filter Set
open scoped Topology

lemma weight_zero : weight 0 = (Gamma (3/4))^2 := by
  rw [weight, W, z, zero_div, Complex.ofReal_zero, zero_mul, add_zero, Complex.Gamma_ofReal,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma gap {μ l m : ℝ} (hμ : 0 < μ) (hl : 0 ≤ l) (h : μ^2 = m+l^2-9/4) :
    l-μ = (9/4-m)/(l+μ) := by
  rw [eq_div_iff (by positivity)]
  nlinarith

lemma edge_top (c : ℝ) : Tendsto (edge c) atTop atTop := by
  simpa using tendsto_id.atTop_add (edge_shift c)

lemma edge_ratio (c : ℝ) :
    Tendsto (fun μ => (edge c μ + μ) / (2*μ)) atTop (𝓝 1) := by
  have h := (((edge_shift c).div_atTop tendsto_id).div_const 2).add_const 1
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with μ hμ
  field_simp
  ring

lemma gamma_scaled :
    Tendsto (fun x => E x / √(x/2)) atTop (𝓝 (2*π)) := by
  have h := (Elim.mul_const ((2*π)^2)).sqrt
  rw [one_mul, sqrt_sq (by positivity)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hE := Epos x
  rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ←sq, div_pow, sq_sqrt (by positivity)]
  field_simp

lemma vertical_gamma :
    Tendsto (fun t => W (3/4) t * exp (π*t) / √t) atTop (𝓝 (2*π)) := by
  have h : Tendsto (fun t : ℝ => 2*t) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  apply (gamma_scaled.comp h).congr
  intro t
  simp only [Function.comp_apply, E, weight, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    show π*(2*t)/2 = π*t by ring]

lemma R_scaled (μ l : ℝ) :
    R μ l * exp (-(π*(l-μ)/2)) = E μ ^ 2 / (E (l+μ) * weight (l-μ)) := by
  unfold R E
  rw [mul_pow, sq (exp _), ← exp_add,
    show -(π*(l-μ)/2) = (π*μ/2+π*μ/2) - π*(l+μ)/2 by ring, exp_sub]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- First display for the clock rms, prior to taking λ - μ → 0. -/
theorem rms_gamma_asymptotic (m : ℝ) :
    Tendsto (fun μ => let l := edge (9/4-m) μ;
                        √(R μ l) * √(√((l+μ)/2)) / √μ * exp (-(π*(l-μ)/4))) atTop
      (𝓝 (√π/Gamma (3/4))) := by
  let c := 9/4-m
  have h1 := Elim.mul_const (2*π^2)
  have htop := (edge_top c).atTop_add_atTop
    (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  have h2 := gamma_scaled.comp htop
  have h3 := (contW.tendsto 0).comp (edge_shift c)
  rw [weight_zero] at h3
  have Gp := Gamma_pos_of_pos (by norm_num : (0:ℝ) < 3/4)
  have h4 := (h1.div (h2.mul h3) (by positivity)).sqrt
  rw [show 1*(2*π^2)/(2*π*Gamma (3/4)^2) = π/Gamma (3/4)^2 by field_simp,
     sqrt_div pi_pos.le, sqrt_sq Gp.le] at h4
  apply h4.congr'
  filter_upwards [eventually_gt_atTop 0, (edge_top c).eventually (eventually_gt_atTop 0)]
    with μ hμ hl
  let l := edge c μ
  change 0 < l at hl
  change √(E μ ^ 2 / (2 * π^2 * μ) * (2 * π^2) /
    (E (l+μ) / √((l+μ)/2) * weight (l-μ))) =
    √(R μ l) * √(√((l+μ)/2)) / √μ * exp (-(π*(l-μ)/4))
  have hR := Rpos μ l
  have he := Epos (l+μ)
  have hw := wpos (l-μ)
  rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ←sq,
    mul_pow, div_pow, mul_pow, sq_sqrt hR.le, sq_sqrt (by positivity), sq_sqrt hμ.le,
    sq (exp _), ←exp_add, show -(π*(l-μ)/4) + -(π*(l-μ)/4) = -(π*(l-μ)/2) by ring,
    show R μ l * √((l+μ)/2) / μ * exp (-(π*(l-μ)/2)) =
      (R μ l * exp (-(π*(l-μ)/2))) * √((l+μ)/2) / μ by ring, R_scaled]
  field_simp

theorem rms_at_mass (m : ℝ) :
    Tendsto (fun μ => √(R μ (edge (9/4-m) μ)) / √(√μ)) atTop
      (𝓝 (√π / Gamma (3/4))) := by
  let c := 9/4-m
  have ha := ((edge_ratio c).sqrt.sqrt).mul
    ((((edge_shift c).const_mul π).div_const 4).neg.exp)
  norm_num [←Real.exp_eq_exp_ℝ] at ha
  have hh := (rms_gamma_asymptotic m).div ha one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0, (edge_top c).eventually (eventually_gt_atTop 0)]
    with μ hμ hl
  let l := edge c μ
  change 0 < l at hl
  change (√(R μ l) * √(√((l+μ)/2)) / √μ * exp (-(π*(l-μ)/4))) /
    (√(√((l+μ)/(2*μ))) * exp (-(π*(l-μ)/4))) = √(R μ l) / √(√μ)
  rw [show √(√((l+μ)/(2*μ))) = √(√((l+μ)/2)) / √(√μ) by
    rw [show (l+μ)/(2*μ) = ((l+μ)/2)/μ by ring, sqrt_div ((show 0 < (l+μ)/2 by positivity).le),
      sqrt_div' _ (sqrt_nonneg μ)]]
  field_simp
  rw [sq_sqrt (by positivity)]

theorem amplitude_at_mass (m : ℝ) :
    Tendsto (fun μ => √(Q μ (edge (9/4-m) μ)) * (√μ * √(√μ)) * exp (π*μ/2)) atTop
      (𝓝 (Gamma (3/4)/√π)) := by
  have Gp := Gamma_pos_of_pos (by norm_num : (0:ℝ) < 3/4)
  have h := (half_boltzmann m).div (rms_at_mass m) (by positivity)
  rw [one_div, inv_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with μ hx
  rw [Q,sqrt_div' _ (Rpos _ _).le]
  simp only [Pi.div_apply, div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- The second limit allows *any* simultaneous growth of μ and λ - μ. -/
theorem rms_large_gap {l : ℝ → ℝ} (h : Tendsto (fun μ => l μ - μ) atTop atTop) :
    Tendsto (fun μ => √(R μ (l μ)) * √(√((l μ)^2-μ^2)) /
      (√μ * exp (π*(l μ - μ)/2))) atTop (𝓝 1) := by
  have ht := (high_power h).sqrt
  rw [sqrt_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with μ hm
  rw [sqrt_div' _ (by positivity), sqrt_mul (Rpos _ _).le, sqrt_mul hm.le, ←exp_half]

theorem exponent_comparison (l : ℝ → ℝ) :
    Tendsto (fun μ => μ * (π*(l μ-μ)/2 - π*(l μ-√(μ^2+9/4))/2)) atTop
      (𝓝 (9*π/16)) := by
  have hh := (edge_shift_scaled 0).const_mul (π/2)
  rw [show π/2*((9/4-(0:ℝ))/2) = 9*π/16 by ring] at hh
  apply hh.congr
  intro μ
  rw [sub_zero, edge]
  ring

lemma transfer {c L : ℝ} {f : ℝ → ℝ → ℝ}
    (h : Tendsto (fun μ => f μ (edge c μ)) atTop (𝓝 L)) :
    Tendsto (fun l => f (edge (-c) l) l) atTop (𝓝 L) := by
  apply (h.comp (edge_top (-c))).congr'
  filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop c] with l hl hc
  have h₁ : edge c (edge (-c) l) = l := by
    unfold edge
    rw [sq_sqrt (by nlinarith : 0 ≤ l^2 + -c), neg_add_cancel_right, sqrt_sq (by linarith)]
  simp only [Function.comp_apply, h₁]

/-- (6.6): limits with λ, rather than μ, tending to infinity. -/
theorem strong_mixing (m : ℝ) :
    Tendsto (fun l => let μ := √(m+l^2-9/4); √(C μ l) * √μ * exp (π*μ/2)) atTop (𝓝 1) ∧
    Tendsto (fun l => let μ := √(m+l^2-9/4); √(R μ l) / √(√μ)) atTop (𝓝 (√π/Gamma (3/4))) ∧
    Tendsto (fun l => let μ := √(m+l^2-9/4); √(Q μ l) * (√μ * √(√μ)) * exp (π*μ/2))
      atTop (𝓝 (Gamma (3/4)/√π)) := by
  have he (l : ℝ) : √(m+l^2-9/4) = edge (-(9/4-m)) l := by unfold edge; congr 1; ring
  simp only [he]
  exact ⟨transfer (c:=9/4-m) (f:=fun μ l => √(C μ l)*√μ*exp (π*μ/2))
    (half_boltzmann m), transfer (c:=9/4-m) (f:=fun μ l => √(R μ l) / √(√μ))
      (rms_at_mass m), transfer (c:=9/4-m)
        (f:=fun μ l => √(Q μ l)*(√μ*√(√μ))*exp (π*μ/2)) (amplitude_at_mass m)⟩

def gammaDen (μ l : ℝ) := √(weight (l+μ) * weight (l-μ))

theorem denominator_bound (μ : ℝ) {l x : ℝ} (h : l ≤ x) :
    gammaDen μ l / gammaDen μ x ≤ exp (π*(x-l)/2) := by
  have hl := mul_pos (wpos (l+μ)) (wpos (l-μ))
  have hx := mul_pos (wpos (x+μ)) (wpos (x-μ))
  have hp := growth (add_le_add_left h μ)
  have hn := growth (sub_le_sub_right h μ)
  have hu := mul_le_mul hp hn (wpos _).le (mul_pos (wpos _) (exp_pos _)).le
  rw [mul_mul_mul_comm, ←exp_add, show π*(x+μ-(l+μ))/2+π*(x-μ-(l-μ))/2 =
    π*(x-l)/2+π*(x-l)/2 by ring, exp_add, ←sq] at hu
  rw [gammaDen,gammaDen, div_le_iff₀ (sqrt_pos.2 hx), sqrt_le_iff]
  exact ⟨by positivity, by rw [mul_pow,sq_sqrt hx.le,mul_comm (exp _ ^ 2)]; exact hu⟩

lemma ratio_sinh {l x : ℝ} (hx : 0 < x) :
    exp (π*(x-l)/2) * (sinh (π*l/2)/sinh (π*x/2)) = D l/D x := by
  have hE (u : ℝ) : sinh (π*u/2) = exp (π*u/2) * D u / 2 := by
    rw [sinh_eq, D, mul_sub, mul_one, ←exp_add]
    ring_nf
  have := Dpos hx
  rw [hE,hE,show π*(x-l)/2 = π*x/2 - π*l/2 by ring, exp_sub]
  field_simp

theorem amplitude_comparison {μ l x : ℝ} (hμ : 0 < μ) (hl : 0 ≤ l) (hx : 0 < x)
    (h : l ≤ x) : √(Q μ l) / √(Q μ x) ≤ D l / D x ∧ D l / D x ≤ 1 := by
  have dx := Dpos hx
  have dl : 0 ≤ D l := Dzero ▸ Dmono.monotone hl
  have qx := Qpos hμ hx
  have ql : 0 ≤ Q μ l := Qzero μ ▸ (Qmono hμ).monotoneOn (le_refl (0:ℝ)) hl hl
  refine ⟨?_, (div_le_one dx).mpr (Dmono.monotone h)⟩
  rw [←sq_le_sq₀ (by positivity) (by positivity), div_pow, sq_sqrt ql, sq_sqrt qx.le,
    div_pow, div_le_div_iff₀ qx (by positivity), Qexp,Qexp,
    div_mul_eq_mul_div, ←mul_div_assoc]
  have d4 := Dpos (show 0 < 4*μ by positivity)
  have hp := Epos μ
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = D l ^ 2 * D x ^ 2 * (E (l+μ) * E (l-μ)) := by ring
    _ ≤ D l ^ 2 * D x ^ 2 * (E (x+μ) * E (x-μ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (Emono (add_le_add_left h μ))
        (Emono (sub_le_sub_right h μ)) (Epos _).le (Epos _).le) (by positivity)
    _ = _ := by ring

/-- Positive-frequency clock signal with nonnegative bare mass squared, (E.1). -/
theorem unit_bound {μ l m : ℝ} (hμ : 0 < μ) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (h : μ^2 = m+l^2-9/4) (hu : 1 ≤ √(Q μ l)) :
    0 < μ ∧ μ ≤ critical ∧ 0.548705 < critical ∧ critical < 0.548715 := by
  have hq := one_le_sqrt.mp hu
  exact ⟨hμ, ((window hμ hl).mp ⟨hq, by linarith⟩).1, Cert.bracket⟩

theorem zero_mass_curve :
    StrictAntiOn (fun μ => √(Q μ (free μ))) (Ioi 0) ∧
    (∀ μ : ℝ, 0 < μ → (√(Q μ (free μ)) = 1 ↔ μ = critical)) := by
  have hs := at_mass (c:=9/4) le_rfl
  refine ⟨fun x hx y hy h => sqrt_lt_sqrt (Qpos hy (free_pos y)).le (hs hx hy h),
    fun μ hμ => ⟨fun ha => ?_, fun h => by rw [h, critical_spec.2, sqrt_one]⟩⟩
  apply hs.injOn hμ critical_spec.1
  change Q μ (free μ) = Q critical (free critical)
  rw [critical_spec.2, ←sq_sqrt (Qpos hμ (free_pos μ)).le, ha, one_pow]

end Nilpotent.AppE
