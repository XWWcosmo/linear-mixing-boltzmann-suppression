import Nilpotent.VolterraSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Work in a basis of the skew generator with signed frequencies ν_i/H
(labelled by i). M here stands for the constant operator M_bulk²/H²−2I,
with no commutation assumption. -/
noncomputable section
namespace Nilpotent.Volterra
open Complex MeasureTheory Filter Set Metric
open scoped Topology Real

theorem log_sector {r : ℝ} (hr : 0 < r) : ContinuousOn log (sector r) := by
  intro z hz
  by_cases ha : z ∈ slitPlane
  · exact (continuousAt_clog ha).continuousWithinAt
  rw [mem_slitPlane_iff] at ha
  push Not at ha
  have hb : z.re < 0 := lt_of_le_of_ne ha.1 (fun he =>
    (norm_pos_iff.mp (hr.trans_le hz.1)) (Complex.ext he ha.2))
  exact (continuousWithinAt_log_of_re_neg_of_im_zero hb ha.2).mono (fun _ h => h.2)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Space (ι : Type*) := ι → ℂ
abbrev Op (ι : Type*) [Fintype ι] := Space ι →L[ℂ] Space ι

def diag (i : ι) : Op ι :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).smulRight (Pi.single i (1:ℂ))

def rot (a : ι → ℝ) (z : ℂ) : Op ι :=
  ∑ i, exp (I * (a i : ℂ) * log z) • diag i

theorem rot_apply (a : ι → ℝ) (z : ℂ) (v : Space ι) (i : ι) :
    rot a z v i = exp (I * (a i : ℂ) * log z) * v i := by
  simp [rot, diag, Finset.sum_apply, Pi.single_apply]

theorem inverse (a : ι → ℝ) (z : ℂ) (v : Space ι) :
    rot (-a) z (rot a z v) = v := by
  ext i
  rw [rot_apply, rot_apply, ← mul_assoc, ← exp_add]
  simp

def rotBound (a : ι → ℝ) :=
  ∑ i, Real.exp (|a i| * π) * ‖diag i‖

theorem rot_bound (a : ι → ℝ) (z : ℂ) : ‖rot a z‖ ≤ rotBound a := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_smul, norm_exp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
    sub_zero, zero_add, zero_sub, log_im]
  exact (neg_le_abs _).trans (by rw [abs_mul]; gcongr; exact abs_arg_le_pi z)

def potential (a : ι → ℝ) (M : Op ι) (z : ℂ) :=
  (z^2)⁻¹ • (rot (-a) z).comp (M.comp (rot a z))

def size (a : ι → ℝ) (M : Op ι) := rotBound (-a) * (‖M‖ * rotBound a)

theorem size_nonneg (a : ι → ℝ) (M : Op ι) : 0 ≤ size a M := by
  unfold size rotBound
  positivity

theorem rot_cont (a : ι → ℝ) {r : ℝ} (hr : 0 < r) : ContinuousOn (rot a) (sector r) :=
  continuousOn_finsetSum _ fun _i _ =>
    (continuousOn_const.mul (log_sector hr)).cexp.smul continuousOn_const

theorem rot_diff (a : ι → ℝ) (r : ℝ) : DifferentiableOn ℂ (rot a) (inside r) := by
  have hl : DifferentiableOn ℂ log (inside r) :=
    differentiableOn_id.clog (fun z hz => mem_slitPlane_iff.mpr (Or.inr hz.2.ne'))
  unfold rot
  apply DifferentiableOn.fun_sum
  intro i _
  exact ((differentiableOn_const _).mul hl).cexp.smul (differentiableOn_const _)

theorem potential_spec (a : ι → ℝ) (M : Op ι) {r : ℝ} (hr : size a M < r) :
    Potential (potential a M) (size a M) r := by
  have hp := (size_nonneg a M).trans_lt hr
  have hn : ∀ z ∈ sector r, z^2 ≠ 0 := fun z hz =>
    pow_ne_zero _ (norm_pos_iff.mp (hp.trans_le hz.1))
  refine ⟨size_nonneg a M, hr, ?_, ?_, ?_⟩
  · exact ((continuousOn_id.pow 2).inv₀ hn).smul
      ((rot_cont (-a) hp).clm_comp (continuousOn_const.clm_comp (rot_cont a hp)))
  · exact ((differentiableOn_id.pow 2).inv (fun z hz => hn z (inside_sub _ hz))).smul
      ((rot_diff (-a) r).clm_comp ((differentiableOn_const _).clm_comp (rot_diff a r)))
  intro z hz
  rw [potential, norm_smul, norm_inv, norm_pow, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (rot_bound _ _)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (rot_bound _ _) (norm_nonneg _))) (norm_nonneg _)
    ((norm_nonneg (rot (-a) z)).trans (rot_bound (-a) z)))

/-- On the upper lip of the negative real ray, L is the rotation at −1. -/
theorem turn (a : ι → ℝ) {x : ℝ} (hx : 0 < x) (v : Space ι) :
    rot a (-(x:ℂ)) v = rot a x (rot a (-1) v) := by
  have hlog : log (-(x:ℂ)) = log (x:ℂ) + log (-1) := by
    simpa [mul_neg_one, Complex.ofReal_log hx.le] using
      log_ofReal_mul hx (by norm_num : (-1:ℂ) ≠ 0)
  ext i
  rw [rot_apply, rot_apply, rot_apply, hlog, mul_add, exp_add, mul_assoc]

theorem half_phase (a : ι → ℝ) (v : Space ι) (i : ι) :
    rot a (-1) v i = Real.exp (-(π * a i)) * v i := by
  rw [rot_apply, log_neg_one, ofReal_exp]
  push_cast
  rw [show I * (↑(a i):ℂ) * (↑π * I) = -(↑π * (a i : ℂ)) by
    rw [show I * (↑(a i):ℂ) * (↑π * I) = I^2 * (↑π * (a i : ℂ)) by ring, I_sq]; ring]

theorem turned_potential (a : ι → ℝ) (M : Op ι) {x : ℝ} (hx : 0 < x) (v : Space ι) :
    rot a (-1) (potential a M (-(x:ℂ)) v) = potential a M x (rot a (-1) v) := by
  have hcomm (w : Space ι) : rot (-a) x (rot (-a) (-1) w) =
      rot (-a) (-1) (rot (-a) x w) := by
    ext i
    simp only [rot_apply, mul_left_comm]
  have hinv (w : Space ι) : rot a (-1) (rot (-a) (-1) w) = w := by
    simpa using inverse (-a) (-1) w
  simp only [potential, smul_apply, ContinuousLinearMap.comp_apply,
    neg_sq, map_smul, turn _ hx, hcomm, hinv]

end Nilpotent.Volterra
