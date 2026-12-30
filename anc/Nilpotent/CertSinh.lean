import Nilpotent.Window
import Mathlib.Analysis.Real.Pi.Bounds

/-! Outward rational bounds for (5.8) squared at the two masses bracketing the
    critical frequency. Use ten Taylor terms for exp(x/16), then take the
    sixteenth power. All error bounds and comparisons are checked in Lean. -/
noncomputable section
namespace Nilpotent.Signals
open Real

private theorem sinh_cert {x L U : ℝ} (l r a b : ℝ)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ha : 0 < a)
    (hx : l ≤ x / 16 ∧ x / 16 ≤ r)
    (hleft : a ≤ ∑ m ∈ Finset.range 10, l ^ m / m.factorial)
    (hright : (∑ m ∈ Finset.range 10, r ^ m / m.factorial) +
      r ^ 10 * (10 + 1) / ((Nat.factorial 10 : ℝ) * 10) ≤ b)
    (hL : L ≤ (a^16 - (a^16)⁻¹)/2) (hU : (b^16 - (b^16)⁻¹)/2 ≤ U) :
    L ≤ sinh x ∧ sinh x ≤ U := by
  have hr' := (hl.trans hx.1).trans hx.2
  have he : a ≤ exp (x / 16) :=
    (hleft.trans (Real.sum_le_exp_of_nonneg hl 10)).trans (exp_le_exp.mpr hx.1)
  have hf : exp (x / 16) ≤ b :=
    (exp_le_exp.mpr hx.2).trans ((Real.exp_bound' hr' hr (n := 10) (by decide)).trans hright)
  have heq : exp x = exp (x/16) ^ 16 := by
    rw [← Real.exp_nat_mul]; norm_num; ring
  have hlo : a^16 ≤ exp x := heq ▸ pow_le_pow_left₀ ha.le he 16
  have hup : exp x ≤ b^16 := heq ▸ pow_le_pow_left₀ (exp_pos _).le hf 16
  rw [sinh_eq, exp_neg]
  constructor
  · exact hL.trans (div_le_div_of_nonneg_right (sub_le_sub hlo
      ((inv_le_inv₀ (exp_pos _) (pow_pos ha 16)).mpr hlo)) (by norm_num))
  exact le_trans (div_le_div_of_nonneg_right (sub_le_sub hup
    ((inv_le_inv₀ (lt_of_lt_of_le (exp_pos _) hup) (exp_pos _)).mpr hup)) (by norm_num)) hU

private theorem first_a : 6.104962307 ≤ sinh (π * free 0.548705 / 2) ∧
    sinh (π * free 0.548705 / 2) ≤ 6.10496231 := by
  apply sinh_cert 0.1568056449461 0.1568056449464 1.169768241435 1.169768241438
  · norm_num
  · norm_num
  · norm_num
  · have h₁ : 1.5972091838656 ≤ free 0.548705 := by
      rw [free, edge, le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h₂ : free 0.548705 ≤ 1.5972091838658 := by
      rw [free, edge, sqrt_le_iff]; norm_num
    constructor
    · have h := mul_le_mul pi_gt_d20.le h₁ (by norm_num) pi_pos.le
      linarith
    · have h := mul_le_mul pi_lt_d20.le h₂ (free_pos _).le (by norm_num)
      linarith
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem second_a : 6.104995691 ≤ sinh (π * free 0.548715 / 2) ∧
    sinh (π * free 0.548715 / 2) ≤ 6.104995694 := by
  apply sinh_cert 0.1568059822182 0.1568059822185 1.169768635965 1.169768635968
  · norm_num
  · norm_num
  · norm_num
  · have h₁ : 1.5972126192917 ≤ free 0.548715 := by
      rw [free, edge, le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h₂ : free 0.548715 ≤ 1.5972126192919 := by
      rw [free, edge, sqrt_le_iff]; norm_num
    constructor
    · have h := mul_le_mul pi_gt_d20.le h₁ (by norm_num) pi_pos.le
      linarith
    · have h := mul_le_mul pi_lt_d20.le h₂ (free_pos _).le (by norm_num)
      linarith
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem first_b : 15.696769026 ≤ sinh (2*π*0.548705) ∧
    sinh (2*π*0.548705) ≤ 15.696769029 := by
  apply sinh_cert 0.2154759496233 0.2154759496236 1.240452149222 1.240452149225
  · norm_num
  · norm_num
  · norm_num
  · constructor <;> linarith [pi_lt_d20, pi_gt_d20]
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem second_b : 15.697757313 ≤ sinh (2*π*0.548715) ∧
    sinh (2*π*0.548715) ≤ 15.697757316 := by
  apply sinh_cert 0.2154798766142 0.2154798766145 1.240457020475 1.240457020478
  · norm_num
  · norm_num
  · norm_num
  · constructor <;> linarith [pi_lt_d20, pi_gt_d20]
  all_goals norm_num [Finset.sum_range_succ, Nat.factorial]

theorem C_lower_sample :
    8.65459568 ≤ C 0.548705 (free 0.548705) ∧ C 0.548705 (free 0.548705) ≤ 8.65459570 := by
  have ha := pow_le_pow_left₀ (by norm_num) first_a.1 2
  have hb := pow_le_pow_left₀ (by linarith [first_a.1]) first_a.2 2
  have hp : 0 < 0.548705 * sinh (2*π*0.548705) := by linarith [first_b.1]
  rw [C, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith [first_b.1, first_b.2]

theorem C_upper_sample :
    8.65398774 ≤ C 0.548715 (free 0.548715) ∧ C 0.548715 (free 0.548715) ≤ 8.65398776 := by
  have ha := pow_le_pow_left₀ (by norm_num) second_a.1 2
  have hb := pow_le_pow_left₀ (by linarith [second_a.1]) second_a.2 2
  have hp : 0 < 0.548715 * sinh (2*π*0.548715) := by linarith [second_b.1]
  rw [C, le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith [second_b.1, second_b.2]

end Nilpotent.Signals
