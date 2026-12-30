import Nilpotent.Tail
import Nilpotent.CertProd
import Nilpotent.CertSinh

namespace Nilpotent.Cert
open Signals Real

lemma exp_L : 0.98032 < exp (-(5.104/257)) := by
  have h := Real.add_one_le_exp (-(5.104/257)/32)
  have u := pow_le_pow_left₀ (by norm_num) h 32
  rw [← exp_nat_mul,show ↑(32:ℕ)*(-(5.104/257)/32 : ℝ) = -(5.104/257) by norm_num] at u
  exact lt_of_lt_of_le (by norm_num) u

lemma exp_R : exp (-(5.098/257)) < 0.98037 := by
  rw [exp_neg,← one_div,div_lt_iff₀ (exp_pos _)]
  linarith [quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5.098/257)]

set_option maxRecDepth 5000 in
theorem bracket :
    0.548705 < critical ∧ critical < 0.548715 := by
  have pl : 0.117865546218 < blockP 0.548705 64 ∧
      blockP 0.548705 64 < 0.117865546219 := prod_left
  have pr : 0.117865747356 < blockP 0.548715 64 ∧
      blockP 0.548715 64 < 0.117865747357 := prod_right
  have l := (tail (x:=0.548705) (Or.inl rfl) (lt_trans (by norm_num : (0:ℝ) < 0.117865546218) pl.1)).1
  have r := (tail (x:=0.548715) (Or.inr rfl) (lt_trans (by norm_num : (0:ℝ) < 0.117865747356) pr.1)).2
  have lo : 1 < Q 0.548705 (free 0.548705) := by
    rw [Q,div_eq_mul_one_div]
    have a := (mul_le_mul pl.1.le exp_L.le (by norm_num) (le_trans (by norm_num : (0:ℝ) ≤ 0.117865546218) pl.1.le)).trans l
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul C_lower_sample.1 a
      (by norm_num) (by linarith [C_lower_sample.1]))
  have hi : Q 0.548715 (free 0.548715) < 1 := by
    rw [Q,div_eq_mul_one_div]
    have a := le_trans r (mul_le_mul pr.2.le exp_R.le (exp_pos _).le (by norm_num))
    exact lt_of_le_of_lt (mul_le_mul C_upper_sample.2 a (one_div_pos.mpr (Rpos _ _)).le
      (by norm_num)) (by norm_num)
  have k := at_mass (c:=9/4) le_rfl
  have al : (0.548705:ℝ) ∈ Set.Ioi 0 := by norm_num
  have ar : (0.548715:ℝ) ∈ Set.Ioi 0 := by norm_num
  exact ⟨(k.lt_iff_gt critical_spec.1 al).mp (critical_spec.2.trans_lt lo),
    (k.lt_iff_gt ar critical_spec.1).mp (hi.trans_eq critical_spec.2.symm)⟩

end Nilpotent.Cert
