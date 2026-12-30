import Nilpotent.Strip
import Nilpotent.Reflection
import Mathlib.Tactic.Module

/-! Nonresonant normal form for finite-channel scattering in the upper half plane.
The logarithm used in the phase is −τ, with its cut rotated away from both real rays. -/
noncomputable section
namespace Nilpotent.Normal
open Complex Matrix
open Incoming (τ τder)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Vec" => ι → ℂ
local notation "Mat" => Matrix ι ι ℂ

def D (d : ι → ℝ) : Mat := diagonal (fun i => I * ↑(d i))
def K (d : ι → ℝ) (B : Mat) : Mat := Matrix.of fun i j =>
  if d i = d j then 0 else B i j / (I*d i - I*d j)
def T (d : ι → ℝ) (B : Mat) (z : ℂ) (v : Vec) : Vec := v + z⁻¹ • (K d B *ᵥ v)
def block (d ν : ι → ℝ) (B : Mat) := ∀ i j, d i = d j → B i j = D ν i j
def Sol (d : ι → ℝ) (B C : Mat) (X : ℂ → Vec) := ∀ z, -I*z ∈ slitPlane →
  HasDerivAt X (D d *ᵥ X z + z⁻¹ • B *ᵥ X z + (z⁻¹)^2 • C *ᵥ X z) z
def Y (d ν : ι → ℝ) (B : Mat) (h : ℝ) (X : ℂ → Vec) (z : ℂ) (i : ι) : ℂ :=
  exp (↑(-(d i*h):ℝ)) * (exp (-I*d i*z+I*ν i*τ z) * T d B z (X z) i)

def R₂ (d ν : ι → ℝ) (B C : Mat) := C + K d B * B - K d B - D ν * K d B
def rem (d ν : ι → ℝ) (B C : Mat) (z : ℂ) (v : Vec) : Vec :=
  (R₂ d ν B C) *ᵥ v + z⁻¹ • ((K d B * C) *ᵥ v)

def op (B : Mat) := B.mulVecLin.toContinuousLinearMap
def radius (d : ι → ℝ) (B : Mat) := 1 + 2*‖op (K d B)‖
def margin (d ν : ι → ℝ) (H : ℝ) := ‖d‖ * |H| + ‖ν‖ * (2*Real.pi)
def control (d ν : ι → ℝ) (B C : Mat) (H : ℝ) :=
  2 * Real.exp (margin d ν H)^2 * (‖op (R₂ d ν B C)‖ + ‖op (K d B * C)‖)

omit [DecidableEq ι] in
theorem radius_ge_one (d : ι → ℝ) (B : Mat) : 1 ≤ radius d B :=
  le_add_of_nonneg_right (by positivity)

theorem control_nonneg (d ν : ι → ℝ) (B C : Mat) (H : ℝ) : 0 ≤ control d ν B C H := by
  unfold control; positivity

variable {d ν : ι → ℝ} {B C : Matrix ι ι ℂ} {X : ℂ → ι → ℂ}

theorem commute (hb : block d ν B) : B + K d B * D d = D d * K d B + D ν := by
  ext i j
  rw [Matrix.add_apply,Matrix.add_apply, D, mul_diagonal,diagonal_mul]
  by_cases he : d i = d j
  · simp [K,he,hb i j he]
  have hn : I*d i - I*d j ≠ 0 := sub_ne_zero.mpr (fun h =>
    he (ofReal_injective (mul_left_cancel₀ I_ne_zero h)))
  simp only [K,Matrix.of_apply,ite_eq_right he, D, diagonal_apply_ne _ (ne_of_apply_ne d he),add_zero]
  rw [← eq_sub_iff_add_eq, mul_comm (I * ↑(d i)), ← mul_sub, div_mul_cancel₀ _ hn]

omit [DecidableEq ι] in
lemma op_apply (M : Mat) (v : Vec) : op M v = M *ᵥ v := rfl

theorem normal_form (hb : block d ν B) (hx : Sol d B C X) {z : ℂ} (hz : -I*z ∈ slitPlane) :
    HasDerivAt (fun t => T d B t (X t))
      (D d *ᵥ (T d B z (X z)) + z⁻¹ • (D ν *ᵥ (T d B z (X z))) +
       (z⁻¹)^2 • rem d ν B C z (X z)) z := by
  have h : z ≠ 0 := by rintro rfl; simp at hz
  have hK := (op (K d B)).hasFDerivAt.comp_hasDerivAt z (hx z hz)
  have he : K d B *ᵥ (D d *ᵥ X z) = D d *ᵥ (K d B *ᵥ X z) + D ν *ᵥ X z - B *ᵥ X z := by
    rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, ← commute hb,add_mulVec]
    abel
  apply ((hx z hz).add (((hasDerivAt_id' z).fun_inv h).smul hK)).congr_deriv
  simp only [T,rem,R₂,op_apply,Function.comp_apply,
    ← mulVec_mulVec,mulVec_add,mulVec_smul,add_mulVec,sub_mulVec,he]
  rw [show -1/z^2 = -(z⁻¹)^2 by ring]
  module

def weight (d ν : ι → ℝ) (h : ℝ) (z : ℂ) (i : ι) : ℂ :=
  exp (↑(-(d i*h):ℝ)) * exp (-I*d i*z+I*ν i*τ z)

def dY (d ν : ι → ℝ) (B C : Mat) (h : ℝ) (X : ℂ → Vec) (z : ℂ) (i : ι) : ℂ :=
  weight d ν h z i * (z⁻¹)^2 * rem d ν B C z (X z) i

theorem Y_deriv (hb : block d ν B) (hx : Sol d B C X) (h : ℝ) {z : ℂ} (hz : -I*z ∈ slitPlane) :
    HasDerivAt (Y d ν B h X) (dY d ν B C h X z) z := by
  rw [hasDerivAt_pi]
  intro i
  have hφ := (((hasDerivAt_id' z).const_mul (-I*d i)).add ((τder hz).const_mul (I*ν i))).cexp
  apply ((hφ.mul (hasDerivAt_pi.mp (normal_form hb hx hz) i)).const_mul _).congr_deriv
  simp only [dY,weight,Pi.add_apply,Pi.smul_apply,D,mulVec_diagonal,smul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem weight_abs (d ν : ι → ℝ) (h : ℝ) (z : ℂ) (i : ι) :
    ‖weight d ν h z i‖ = Real.exp (d i*(z.im-h) - ν i*(τ z).im) := by
  rw [weight, ← exp_add,norm_exp]
  congr 1
  simp; ring

omit [DecidableEq ι] in
theorem weight_phase (d ν : ι → ℝ) (h : ℝ) (z : ℂ) {H : ℝ} (he : |z.im-h| ≤ H) (i : ι) :
    |d i*(z.im-h) - ν i*(τ z).im| ≤ margin d ν H := by
  have ht : |(τ z).im| ≤ 2*Real.pi := by
    simp [τ,log_im]
    have u := abs_arg_le_pi (-(I*z))
    rw [abs_le] at u ⊢
    constructor <;> linarith [Real.pi_pos]
  have hd : |d i| ≤ ‖d‖ := by simpa using norm_le_pi_norm d i
  have hn : |ν i| ≤ ‖ν‖ := by simpa using norm_le_pi_norm ν i
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,margin]
  exact add_le_add (mul_le_mul hd (he.trans (le_abs_self _)) (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul hn ht (abs_nonneg _) (norm_nonneg _))

omit [DecidableEq ι] in
theorem inverse_bound (d : ι → ℝ) (B : Mat) {z : ℂ} (hr : radius d B ≤ ‖z‖) (v : Vec) :
    ‖v‖ ≤ 2 * ‖T d B z v‖ := by
  have hp : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one ((radius_ge_one d B).trans hr)
  have hk : ‖z‖⁻¹ * ‖op (K d B)‖ ≤ 1/2 := by
    rw [inv_mul_le_iff₀ hp]
    unfold radius at hr
    linarith
  have hu : ‖T d B z v - v‖ ≤ 1/2 * ‖v‖ := by
    rw [T, add_sub_cancel_left,norm_smul,norm_inv]
    exact (mul_le_mul_of_nonneg_left ((op (K d B)).le_opNorm v)
      (by positivity : 0 ≤ ‖z‖⁻¹)).trans (by rw [← mul_assoc]; gcongr)
  linarith [norm_le_norm_add_norm_sub (T d B z v) v]

omit [DecidableEq ι] in
theorem recover (d ν : ι → ℝ) (B : Mat) (h : ℝ) (X : ℂ → Vec) {z : ℂ}
    (hr : radius d B ≤ ‖z‖) {H : ℝ} (he : |z.im-h| ≤ H) :
    ‖X z‖ ≤ 2 * Real.exp (margin d ν H) * ‖Y d ν B h X z‖ := by
  refine (inverse_bound d B hr _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hy : Y d ν B h X z i = weight d ν h z i * T d B z (X z) i := by
    rw [Y,weight,← mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (Real.exp_pos _).le)
  rw [hy,norm_mul,weight_abs, ← mul_assoc, ← Real.exp_add]
  apply le_mul_of_one_le_left (norm_nonneg _)
  exact Real.one_le_exp_iff.mpr (by linarith [(abs_le.mp (weight_phase d ν h z he i)).1])

omit [DecidableEq ι] in
lemma op_le (M : Mat) (v : Vec) : ‖M *ᵥ v‖ ≤ ‖op M‖ * ‖v‖ := (op M).le_opNorm v

theorem rem_bound (d ν : ι → ℝ) (B C : Mat) {z : ℂ} (hr : radius d B ≤ ‖z‖) (v : Vec) :
    ‖rem d ν B C z v‖ ≤ (‖op (R₂ d ν B C)‖ + ‖op (K d B * C)‖) * ‖v‖ := by
  have hn : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ((radius_ge_one d B).trans hr)
  unfold rem
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_inv, add_mul]
  exact add_le_add (op_le _ _)
    ((mul_le_of_le_one_left (norm_nonneg _) hn).trans (op_le _ _))

theorem estimate (hb : block d ν B) (hx : Sol d B C X) (h : ℝ) {z : ℂ} (hz : -I*z ∈ slitPlane)
    (hr : radius d B ≤ ‖z‖) {H : ℝ} (he : |z.im-h| ≤ H) :
    ∃ v, HasDerivAt (Y d ν B h X) v z ∧ ‖v‖ ≤ control d ν B C H / ‖z‖^2 * ‖Y d ν B h X z‖ := by
  refine ⟨_,Y_deriv hb hx h hz,?_⟩
  have hc := control_nonneg d ν B C H
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [dY,norm_mul,norm_mul,norm_pow,norm_inv,weight_abs]
  have hw := Real.exp_le_exp.mpr (abs_le.mp (weight_phase d ν h z he i)).2
  have hu := ((norm_le_pi_norm _ i).trans (rem_bound d ν B C hr (X z))).trans
    (mul_le_mul_of_nonneg_left (recover d ν B h X hr he) (by positivity))
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hw (sq_nonneg _)) hu
    (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold control
  simp only [div_eq_mul_inv,inv_pow]
  ring

end Nilpotent.Normal
