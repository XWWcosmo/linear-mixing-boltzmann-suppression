import Nilpotent.Readout
import Nilpotent.Contours

/-! # The two leading heavy powers as the frequency tends to zero -/
noncomputable section
namespace Nilpotent.Signals
open Real Filter Topology Vertical

theorem near_C (l : ℝ) :
    Tendsto (fun μ => μ^2 * C μ l) (𝓝[>] 0) (𝓝 (sinh (π*l/2)^2/π)) := by
  have h : Tendsto (fun μ => sinh (2*π*μ)/μ) (𝓝[>] 0) (𝓝 (2*π)) := by
    have hd := ((((hasDerivAt_id' (0:ℝ)).const_mul (2*π)).sinh).tendsto_slope_zero).mono_left
      (nhdsGT_le_nhdsNE _)
    simpa only [zero_add, mul_zero,sinh_zero,cosh_zero,one_mul,mul_one,sub_zero,smul_eq_mul,
      inv_mul_eq_div] using hd
  have lim := (tendsto_const_nhds (x:=2*sinh (π*l/2)^2)).div h (by positivity)
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have hp : 0 < μ := hμ
  rw [Pi.div_apply,C]
  have hk : 0 < sinh (2*π*μ) := Real.sinh_pos_iff.mpr (by positivity)
  field_simp

theorem near_R (l : ℝ) :
    Tendsto (fun μ => R μ l) (𝓝[>] 0) (𝓝 (R 0 l)) := by
  have h : Continuous (fun μ => R μ l) := by
    unfold R
    exact (contW.pow 2).div ((contW.comp (continuous_const.add continuous_id)).mul
      (contW.comp (continuous_const.sub continuous_id))) fun x =>
        (mul_pos (wpos _) (wpos _)).ne'
  exact (h.tendsto 0).mono_left nhdsWithin_le_nhds

theorem near_Q (l : ℝ) :
    Tendsto (fun μ => μ^2 * Q μ l) (𝓝[>] 0) (𝓝 (sinh (π*l/2)^2/π / R 0 l)) := by
  apply ((near_C l).div (near_R l) (Rpos 0 l).ne').congr
  intro μ
  rw [Pi.div_apply,Q,mul_div_assoc]

theorem near_magnitudes {l : ℝ} (hl : 0 < l) :
    Tendsto (fun μ => μ * √(C μ l)) (𝓝[>] 0) (𝓝 (sinh (π*l/2)/√π)) ∧
    Tendsto (fun μ => μ * √(Q μ l)) (𝓝[>] 0) (𝓝 (sinh (π*l/2)/√π / √(R 0 l))) := by
  have h : 0 < sinh (π*l/2) := sinh_pos_iff.mpr (by positivity)
  have hr := Rpos 0 l
  have a := (near_C l).sqrt
  have b := (near_Q l).sqrt
  rw [sqrt_div (by positivity),sqrt_sq h.le] at a
  rw [sqrt_div (by positivity),sqrt_div (by positivity),sqrt_sq h.le] at b
  constructor
  · apply a.congr'
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    rw [sqrt_mul (sq_nonneg _),sqrt_sq (le_of_lt hμ)]
  · apply b.congr'
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    rw [sqrt_mul (sq_nonneg _),sqrt_sq (le_of_lt hμ)]

theorem unit_cutoff :
    Tendsto (fun μ => Frobenius.Modes.cutoff μ (threshold 1 μ) 1 /
      (4*Real.exp (-(2*π*μ)))) atTop (𝓝 1) := by
  apply Frobenius.Modes.asymptotic_cutoff
  simpa [scale] using threshold_limit (T:=1) one_pos
end Nilpotent.Signals

namespace Nilpotent.Coalescence
open Filter Topology Complex
open scoped ComplexConjugate
open Frobenius.Modes

def regular (μ L : ℝ) := Real.cos (μ * L)
def logBranch (μ L : ℝ) := Real.sin (μ * L) / μ

theorem regular_limit (L : ℝ) : Tendsto (fun μ => regular μ L) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (fun μ => regular μ L) := by unfold regular; fun_prop
  simpa [regular] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))

theorem log_limit (L : ℝ) : Tendsto (fun μ => logBranch μ L) (𝓝[>] 0) (𝓝 L) := by
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const L).sin.tendsto_slope_zero).mono_left
    (nhdsGT_le_nhdsNE _)
  simpa only [logBranch,zero_add, zero_mul,Real.sin_zero,Real.cos_zero,one_mul,sub_zero,smul_eq_mul,
    inv_mul_eq_div] using h

def pair (μ t : ℝ) (a : ℂ) := (Real.exp (-3*t/2):ℂ)*lead μ a t
def constCoeff (a : ℂ) := a + conj a
def logCoeff (μ : ℝ) (a : ℂ) := I * μ * (conj a - a)

theorem split {μ : ℝ} (hμ : 0 < μ) (t : ℝ) (a : ℂ) :
    pair μ t a = (Real.exp (-3*t/2):ℂ) *
      (constCoeff a * regular μ (-t) + logCoeff μ a * logBranch μ (-t)) := by
  have hn := ofReal_ne_zero.mpr hμ.ne'
  unfold pair lead phase constCoeff logCoeff regular logBranch
  rw [← exp_conj,map_mul,conj_ofReal,conj_I,mul_neg,mul_neg,Real.cos_neg,Real.sin_neg,
    ← neg_mul,exp_mul_I,exp_mul_I,cos_neg,sin_neg,ofReal_cos,ofReal_div,ofReal_neg,ofReal_sin]
  field_simp
  ring

theorem pair_limit {a : ℝ → ℂ} {p b : ℂ}
    (hp : Tendsto (fun μ => constCoeff (a μ)) (𝓝[>] 0) (𝓝 p))
    (hb : Tendsto (fun μ => logCoeff μ (a μ)) (𝓝[>] 0) (𝓝 b)) (t : ℝ) :
    Tendsto (fun μ => pair μ t (a μ)) (𝓝[>] 0)
      (𝓝 ((Real.exp (-3*t/2):ℂ) * (p + b * ↑(-t)))) := by
  have h := ((hp.mul (regular_limit (-t)).ofReal).add (hb.mul
    (log_limit (-t)).ofReal)).const_mul (Real.exp (-3*t/2):ℂ)
  rw [ofReal_one,mul_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  exact (split hμ t (a μ)).symm
