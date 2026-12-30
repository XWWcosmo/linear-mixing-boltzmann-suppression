import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Nilpotent.Clock

/-! # Entire continuation in logarithmic time for the closed pair, H = k = 1

The series and its derivative are controlled on every complex disc by
the absolutely convergent sums on a suitably earlier real time slice.
The half-turn here acts on the late basis only. Identification of incoming
boundary data at the two ends of the turn requires a separate argument.
-/
noncomputable section
namespace Nilpotent.Frobenius
open Nilpotent.Dynamics Complex Filter Topology

def cterm (r : ℂ) (v : ℕ → V) (n : ℕ) (τ : ℂ) := exp (freq 1 r n * τ) • v n
def cseries (r : ℂ) (v : ℕ → V) (τ : ℂ) := ∑' n, cterm r v n τ
def cdiff (r : ℂ) (v : ℕ → V) (n : ℕ) (τ : ℂ) :=
  exp (freq 1 r n * τ) • (freq 1 r n • v n)

variable {m ρ : ℝ} {r : ℂ} {A B : Op} {v : ℕ → V}

private theorem exp_bound (r τ z : ℂ) (n : ℕ) (hz : z ∈ Metric.ball τ 1) :
    ‖exp (freq 1 r n * z)‖ ≤
      Real.exp (‖r‖ * (‖τ‖ + 1) - r.re * (τ.re-1)) *
        ‖exp (freq 1 r n * (↑(τ.re - 1) : ℂ))‖ := by
  rw [norm_exp, norm_exp, ← Real.exp_add, Real.exp_le_exp]
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1 : (τ - z).re ≤ 1 := (re_le_norm _).trans (by rw [norm_sub_rev]; exact hz.le)
  rw [sub_re] at h1
  have h2 : ‖z‖ ≤ ‖τ‖ + 1 := by linarith [norm_sub_norm_le z τ]
  have h3 : (r*z).re ≤ ‖r‖ * (‖τ‖ + 1) := by
    apply (re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg r)
  rw [freq, sub_mul, sub_re]
  simp only [sub_re, mul_re, mul_im, ofReal_re, ofReal_im, natCast_re, natCast_im,
    re_ofNat, im_ofNat, zero_mul, mul_zero, add_zero, sub_zero]
  rw [mul_re] at h3
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) n)]

theorem cterm_summable (hv : Rec 1 r A B v) (τ : ℂ) :
    Summable (fun n => cterm r v n τ) := by
  apply Summable.of_norm_bounded ((term_summable one_pos hv r (τ.re-1)).norm.mul_left
    (Real.exp (‖r‖ * (‖τ‖ + 1) - r.re * (τ.re-1))))
  intro n
  simp only [cterm, term, norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_bound r τ τ n (Metric.mem_ball_self one_pos))
    (norm_nonneg _)

theorem cdiff_rec (hv : Rec 1 r A B v) (n : ℕ) (τ : ℂ) :
    cdiff r v (n+1) τ = A (cterm r v (n+1) τ) + exp (-2*τ) • B (cterm r v n τ) := by
  simp only [cdiff, cterm, hv.2, smul_add, map_smul]
  rw [show freq 1 r (n+1) * τ = -2*τ + freq 1 r n * τ by
    unfold freq; push_cast; ring, exp_add, mul_smul, mul_smul]

theorem cdiff_summable (hv : Rec 1 r A B v) (τ : ℂ) :
    Summable (fun n => cdiff r v n τ) := by
  have hs := cterm_summable hv τ
  rw [← summable_nat_add_iff 1]
  simp_rw [cdiff_rec hv]
  exact ((summable_nat_add_iff 1).mpr (hs.mapL A)).add ((hs.mapL B).const_smul _)

theorem cseries_deriv (hv : Rec 1 r A B v) (τ : ℂ) :
    HasDerivAt (cseries r v) (A (cseries r v τ) + exp (-2*τ) • B (cseries r v τ)) τ := by
  let C := Real.exp (‖r‖ * (‖τ‖ + 1) - r.re * (τ.re-1))
  have hs := cterm_summable hv τ
  have ht := Metric.mem_ball_self (x := τ) (one_pos : (0 : ℝ) < 1)
  have dd (n : ℕ) (z : ℂ) (_ : z ∈ Metric.ball τ 1) :
      HasDerivAt (cterm r v n) (cdiff r v n z) z := by
    apply ((((hasDerivAt_id' z).const_mul (freq 1 r n)).cexp).smul_const (v n)).congr_deriv
    rw [mul_one, mul_smul]; rfl
  have hle (n : ℕ) (z : ℂ) (hz : z ∈ Metric.ball τ 1) :
      ‖cdiff r v n z‖ ≤ C * ‖diffTerm 1 r v n (τ.re-1)‖ := by
    simp only [cdiff, diffTerm, norm_smul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_bound r τ z n hz)
      (norm_nonneg _)) (norm_nonneg _)
  apply (hasDerivAt_tsum_of_isPreconnected
    ((diff_summable one_pos hv (τ.re-1)).norm.mul_left C)
    Metric.isOpen_ball (convex_ball τ 1).isPreconnected dd hle ht hs ht).congr_deriv
  unfold cseries
  rw [(cdiff_summable hv τ).tsum_eq_zero_add, hs.tsum_eq_zero_add, map_add, map_add]
  simp_rw [cdiff_rec hv]
  have sa := (summable_nat_add_iff 1).mpr (hs.mapL A)
  have sb := hs.mapL B
  rw [sa.tsum_add (sb.const_smul (exp (-2*τ))), sb.tsum_const_smul, ← B.map_tsum hs,
    ← A.map_tsum ((summable_nat_add_iff 1).mpr hs), hs.tsum_eq_zero_add, map_add]
  simp only [cdiff, cterm, show freq 1 r 0 = r by simp [freq], hv.1, map_smul, add_assoc]

theorem cseries_real (r : ℂ) (v : ℕ → V) (t : ℝ) : cseries r v t = series 1 r v t := rfl

theorem cseries_shift (hv : Rec 1 r A B v) (τ : ℂ) :
    cseries r v (τ - I * Real.pi) = exp (r * (-I * Real.pi)) • cseries r v τ := by
  unfold cseries
  rw [← (cterm_summable hv τ).tsum_const_smul]
  apply tsum_congr
  intro n
  unfold cterm
  rw [show freq 1 r n * (τ - I * Real.pi) =
    r * (-I * Real.pi) + freq 1 r n * τ + n * (2 * Real.pi * I) by
      unfold freq; push_cast; ring, exp_add, exp_nat_mul_two_pi_mul_I, mul_one, exp_add, mul_smul]

namespace Modes
variable (M : Modes 1 m ρ 1)

def full (τ : ℂ) (c : V) : V :=
  c 0 • cseries 0 M.frozen τ + c 1 • cseries (-3*1) M.partner τ +
  c 2 • cseries (rate 1 (mu 1 m ρ)) M.heavy τ +
  c 3 • cseries (rate 1 (-mu 1 m ρ)) (star M.heavy) τ

def twist (μ : ℝ) (c : V) : V :=
  ![c 0, -c 1, exp (rate 1 μ * (-I * Real.pi)) * c 2,
    exp (rate 1 (-μ) * (-I * Real.pi)) * c 3]

theorem full_deriv (τ : ℂ) (c : V) :
    HasDerivAt (fun z => M.full z c)
      (dynamics 1 m ρ (M.full τ c) + exp (-2*τ) • gradient 1 (M.full τ c)) τ := by
  have hp := M.p.2
  rw [ofReal_one] at hp
  apply (((((cseries_deriv M.f.2 τ).const_smul (c 0)).add
    ((cseries_deriv hp τ).const_smul (c 1))).add
    ((cseries_deriv M.h.2 τ).const_smul (c 2))).add
    ((cseries_deriv M.d.2 τ).const_smul (c 3))).congr_deriv
  simp only [full, map_add, map_smul, smul_add]
  module

theorem full_real (t : ℝ) (c : V) : M.full t c = M.combo t c := by
  simp only [full, cseries_real, combo, F, P, U, D, LinearMap.coe_mk,
    AddHom.coe_mk, ofReal_one]

theorem full_shift (τ : ℂ) (c : V) :
    M.full (τ - I * Real.pi) c = M.full τ (twist (mu 1 m ρ) c) := by
  have hp := M.p.2
  rw [ofReal_one] at hp
  have he : exp ((-3*1 : ℂ) * (-I * Real.pi)) = -1 := by
    rw [show (-3*1 : ℂ) * (-I * Real.pi) = 2 * Real.pi * I + Real.pi * I by ring,
      exp_add, exp_two_pi_mul_I, exp_pi_mul_I, one_mul]
  unfold full
  rw [cseries_shift M.f.2, cseries_shift hp, cseries_shift M.h.2, cseries_shift M.d.2, he]
  simp [twist, smul_smul, mul_comm]

end Modes
end Nilpotent.Frobenius
