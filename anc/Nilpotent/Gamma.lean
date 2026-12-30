import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A vertical-line Gamma estimate by the Euler product. No complex Stirling
formula or large-argument estimate is assumed. -/
noncomputable section
namespace Nilpotent.Vertical
open Filter Real Finset
open scoped Topology ComplexConjugate

def z (a t : ℝ) : ℂ := (a : ℂ) + t * Complex.I
def W (a t : ℝ) := ‖Complex.Gamma (z a t)‖ ^ 2

theorem Gne {a : ℝ} (ha : 0 < a) (t : ℝ) : Complex.Gamma (z a t) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by simpa [z] using ha)

theorem positive {a : ℝ} (ha : 0 < a) (t : ℝ) : 0 < W a t :=
  pow_pos (norm_pos_iff.mpr (Gne ha t)) _

lemma norm2 (a t : ℝ) : ‖z a t‖^2 = a^2+t^2 := by
  rw [Complex.sq_norm]; simp [Complex.normSq_apply, z, sq]

def factor (t : ℝ) (j : ℕ) : ℝ :=
  ‖(z (3/4) t + j)^2 - 1/4‖ / ‖z (3/4) t + j‖^2

lemma log_factor {t : ℝ} (ht : 1 ≤ t) (j : ℕ) :
    0 < factor t j ∧ |log (factor t j)| ≤ 2/(t+j) - 2/(t+↑(j+1)) := by
  let b := ‖z (3/4) t + j‖^2
  have hb : b = (3/4 + j : ℝ)^2 + t^2 := by
    unfold b; rw [Complex.sq_norm]; simp [Complex.normSq_apply, z, sq]
  have b1 : 1 ≤ b := by rw [hb]; nlinarith [sq_nonneg (3/4 + j : ℝ)]
  have bp : 0 < b := by linarith
  let a := ‖(z (3/4) t + j)^2 - 1/4‖
  have ab : |a-b| ≤ 1/4 := by
    have h := abs_norm_sub_norm_le ((z (3/4) t + j)^2 - 1/4) ((z (3/4) t + j)^2)
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, norm_pow] at h
    norm_num at h
    exact h
  rw [abs_le] at ab
  have ap : 0 < a := by linarith
  change 0 < a/b ∧ |log (a/b)| ≤ _
  refine ⟨by positivity, le_trans (b := 1/(2*b)) (abs_le.mpr ⟨?_,?_⟩) ?_⟩
  · have g := log_le_sub_one_of_pos (show 0 < b/a by positivity)
    rw [← inv_div, log_inv, inv_div] at g
    have w : b/a - 1 ≤ 1/(2*b) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right (show b-a ≤ 1/4 by linarith) bp.le]
    linarith
  · refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith
  · push_cast
    have ht0 : 0 < t := by linarith
    field_simp
    rw [hb]
    nlinarith [sq_nonneg (t-j), show 0 ≤ (j : ℝ) by positivity]

lemma seq_prod {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖Complex.GammaSeq (z (3/4) t) n ^ 2 /
      (Complex.GammaSeq (z (1/4) t) n * Complex.GammaSeq (z (5/4) t) n)‖ =
      ∏ j ∈ range (n+1), factor t j := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hc : ((n : ℂ) ^ z (3/4) t)^2 =
      (n : ℂ) ^ z (1/4) t * (n : ℂ) ^ z (5/4) t := by
    rw [sq, ← Complex.cpow_add _ _ hn0, ← Complex.cpow_add _ _ hn0]
    congr 1; unfold z; push_cast; ring
  have hn1 : (n : ℂ) ^ z (1/4) t ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hn0)
  have hn2 : (n : ℂ) ^ z (5/4) t ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hn0)
  have hn3 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have unit : ((n : ℂ) ^ z (3/4) t * n.factorial)^2 =
      ((n : ℂ) ^ z (1/4) t * n.factorial) * ((n : ℂ) ^ z (5/4) t * n.factorial) := by
    rw [mul_pow, hc]; ring
  unfold Complex.GammaSeq
  rw [div_pow, unit, div_mul_div_comm, div_div_div_comm, div_self (
      mul_ne_zero (mul_ne_zero hn1 hn3) (mul_ne_zero hn2 hn3)), one_div, inv_div,
      ← prod_mul_distrib, ← prod_pow, ← prod_div_distrib, norm_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [show (z (1/4) t + i)*(z (5/4) t + i) = (z (3/4) t + i)^2-1/4 by
        unfold z; push_cast; ring, norm_div, norm_pow]
  rfl

def mid (t : ℝ) := ‖Complex.Gamma (z (3/4) t) ^ 2 /
      (Complex.Gamma (z (1/4) t) * Complex.Gamma (z (5/4) t))‖

theorem mid_pos (t : ℝ) : 0 < mid t := by
  apply norm_pos_iff.mpr
  exact div_ne_zero (pow_ne_zero _ (Gne (by norm_num) _))
    (mul_ne_zero (Gne (by norm_num) _) (Gne (by norm_num) _))

theorem mid_bound {t : ℝ} (ht : 1 ≤ t) : |log (mid t)| ≤ 2/t := by
  have l := Complex.GammaSeq_tendsto_Gamma
  have H := ((((l (z (3/4) t)).pow 2).div ((l (z (1/4) t)).mul (l (z (5/4) t)))
    (mul_ne_zero (Gne (by norm_num) _) (Gne (by norm_num) _))).norm.log (mid_pos t).ne').abs
  apply le_of_tendsto H
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  rw [seq_prod hn, log_prod (fun i _ => (log_factor ht i).1.ne')]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => (log_factor ht i).2)).trans ?_)
  rw [sum_range_sub' (fun j : ℕ => 2/(t+j))]
  have ht0 : 0 < t := by linarith
  simp only [Nat.cast_zero, add_zero]
  exact sub_le_self _ (by positivity)

theorem mid_limit : Tendsto mid atTop (𝓝 1) := by
  have h : Tendsto (fun t => log (mid t)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop tendsto_id (a := (2:ℝ)))
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact mid_bound ht
  have u := (Real.continuous_exp.tendsto _).comp h
  simpa [Function.comp_def, exp_log (mid_pos _)] using u

lemma sine (t : ℝ) : ‖Complex.sin (π * z (1/4) t)‖^2 = cosh (2*π*t) / 2 := by
  rw [Complex.sq_norm]
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, ← Complex.sin_conj]
  let w := (π : ℂ) * z (1/4) t
  have a : w + conj w = π / 2 := by
    simp [w,z,map_ofNat]; ring
  have b : w - conj w = ↑(2*π*t) * Complex.I := by
    simp [w,z,map_ofNat]; ring
  have e := Complex.cos_sub w (conj w)
  have f := Complex.cos_add w (conj w)
  rw [a, Complex.cos_pi_div_two] at f
  rw [b, Complex.cos_mul_I, ← Complex.ofReal_cosh] at e
  change Complex.sin w * Complex.sin (conj w) = _
  rw [Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination (f - e) / 2

theorem reflected (t : ℝ) : W (1/4) t * W (3/4) t = 2*π^2 / cosh (2*π*t) := by
  have e := congrArg (fun w : ℂ => ‖w‖^2) (Complex.Gamma_mul_Gamma_one_sub (z (1/4) t))
  have u : 1 - z (1/4) t = conj (z (3/4) t) := by simp [z,map_ofNat]; ring
  rw [u, Complex.Gamma_conj, norm_mul, Complex.norm_conj, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos, mul_pow, div_pow, sine] at e
  unfold W
  rw [e]; ring

theorem vertical_id (t : ℝ) : W (3/4) t ^ 2 =
    mid t * (2*π^2 / cosh (2*π*t)) * ‖z (1/4) t‖ := by
  have hn : z (1/4) t ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num [z] at this
  have m := norm_pos_iff.mpr (Gne (show (0:ℝ)<1/4 by norm_num) t)
  have n := norm_pos_iff.mpr (Gne (show (0:ℝ)<3/4 by norm_num) t)
  have r := norm_pos_iff.mpr hn
  rw [← reflected]
  unfold W mid
  rw [show z (5/4) t = z (1/4) t + 1 by unfold z; push_cast; ring,
      Complex.Gamma_add_one _ hn, norm_div, norm_pow, norm_mul, norm_mul]
  field_simp

lemma z_limit : Tendsto (fun t => ‖z (1/4) t‖ / t) atTop (𝓝 1) := by
  have w : Tendsto (fun t : ℝ => (1/4)/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := ((w.pow 2).add_const 1).sqrt
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [div_pow, div_pow, div_pow, norm2]
  field_simp

/-- Squared modulus squared. The leading term at argument x/2 is
2 π² x exp(-πx). -/
def weight (x : ℝ) := W (3/4) (x/2)
def correction (x : ℝ) := weight x ^ 2 / (2*π^2*x*exp (-(π*x)))

theorem correction_limit : Tendsto correction atTop (𝓝 1) := by
  have u : Tendsto (fun x : ℝ => x/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have v : Tendsto (fun x : ℝ => 2 * π * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have r := ((mid_limit.comp u).mul (z_limit.comp u)).div
    ((tendsto_exp_neg_atTop_nhds_zero.comp v).const_add 1) (by norm_num)
  norm_num at r
  apply r.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Pi.div_apply, correction, weight, vertical_id, cosh_eq,
    show 2*π*(x/2) = π*x by ring, show 2*π*x = π*x+π*x by ring, exp_neg, exp_add]
  have := pi_pos
  field_simp

end Nilpotent.Vertical
