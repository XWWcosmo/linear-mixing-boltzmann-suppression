import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Appendix A.2, the two-channel identity

A consequence of the two fractions, selection and signed norm identities.
Neither weight is required to be strictly positive. No division by a channel
amplitude or by the difference of the singular values is used.
-/
namespace Nilpotent.Overlap
open scoped ComplexConjugate
open Complex (I)

/-- The selection equation fixes the two weighted contributions relative to their sum. -/
private theorem split (h x y : ℝ) (n₁ n₂ a₁ a₂ : ℂ)
    (hs : (1 - I * (h : ℂ) * x) * (n₁ * conj a₁) +
      (1 - I * (h : ℂ) * y) * (n₂ * conj a₂) = 0) :
    h^2 * (x - y)^2 * ‖n₁‖^2 * ‖a₁‖^2 =
      (1 + h^2 * y^2) * ‖n₁ * conj a₁ + n₂ * conj a₂‖^2 := by
  have hc : I * (h : ℂ) * (↑x - ↑y) * (n₁ * conj a₁) =
      (1 - I * (h : ℂ) * y) * (n₁ * conj a₁ + n₂ * conj a₂) := by
    linear_combination -hs
  have hg : ‖1 - I * (h : ℂ) * y‖^2 = 1 + h^2 * y^2 := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hxy : ‖(x : ℂ) - ↑y‖^2 = (x - y)^2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hq := congrArg (fun z : ℂ => ‖z‖^2) hc
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hxy, hg,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_conj] at hq
  linear_combination hq

/-- The real elimination step stays valid for a coincident pair of singular values. -/
private theorem eliminate {h L p q A B z : ℝ}
    (hh : 0 < h) (hh1 : h < 1) (hL : 1 ≤ L)
    (hn : p + q = 1) (hm : L * p + (1 / L) * q = 1)
    (ha : (1 - h^2 * L) * A + (1 - h^2 * (1 / L)) * B = 1)
    (h₁ : h^2 * (L - 1 / L)^2 * p * A = (1 + h^2 * (1 / L)^2) * z)
    (h₂ : h^2 * (1 / L - L)^2 * q * B = (1 + h^2 * L^2) * z) :
    z = h^2 * (L - 1)^2 / (L * (1 - h^4)) := by
  have hLp : 0 < L := by linarith
  have h4 : 0 < 1 - h^4 := sub_pos.mpr (pow_lt_one₀ hh.le hh1 (by decide))
  have hm' : L^2 * p + q = L := by
    field_simp at hm
    linear_combination hm
  have hp : (L^2 - 1) * p = L - 1 := by linear_combination hm' - hn
  have hq : (L^2 - 1) * q = L * (L - 1) := by linear_combination L^2 * hn - hm'
  have he₁ : h^2 * (L - 1)^2 * (L + 1) * A = (L^2 + h^2) * z := by
    field_simp at h₁
    linear_combination h₁ - h^2 * (L^2 - 1) * A * hp
  have he₂ : h^2 * (L - 1)^2 * (L + 1) * B = L * (1 + h^2 * L^2) * z := by
    field_simp at h₂
    apply mul_left_cancel₀ hLp.ne'
    linear_combination h₂ - h^2 * (L^2 - 1) * B * hq
  apply (eq_div_iff (mul_pos hLp h4).ne').mpr
  apply mul_left_cancel₀ (show L * (L + 1) ≠ 0 by positivity)
  field_simp at ha
  linear_combination h^2 * (L - 1)^2 * (L + 1) * ha -
    L * (1 - h^2 * L) * he₁ - (L - h^2) * he₂

/-- Saturation in the two-channel algebra at every `0 < h < 1`, `1 ≤ L`.
This does not establish the physical origin of the four identities. -/
theorem pair {h L : ℝ} (n₁ n₂ a₁ a₂ : ℂ) (hh : 0 < h) (hh1 : h < 1) (hL : 1 ≤ L)
    (hn : ‖n₁‖^2 + ‖n₂‖^2 = 1) (hm : L * ‖n₁‖^2 + (1 / L) * ‖n₂‖^2 = 1)
    (ha : (1 - h^2 * L) * ‖a₁‖^2 + (1 - h^2 * (1 / L)) * ‖a₂‖^2 = 1)
    (hs : (1 - I * (h : ℂ) * L) * (n₁ * conj a₁) +
      (1 - I * (h : ℂ) * ↑(1 / L : ℝ)) * (n₂ * conj a₂) = 0) :
    ‖n₁ * conj a₁ + n₂ * conj a₂‖^2 = h^2 * (L - 1)^2 / (L * (1 - h^4)) := by
  apply eliminate hh hh1 hL hn hm ha (split h L (1 / L) n₁ n₂ a₁ a₂ hs)
  rw [add_comm (n₁ * conj a₁)]
  exact split h (1 / L) L n₂ n₁ a₂ a₁ ((add_comm _ _).trans hs)

end Nilpotent.Overlap
