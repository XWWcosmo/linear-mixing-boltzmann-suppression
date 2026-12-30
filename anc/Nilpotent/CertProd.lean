import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace Nilpotent.Cert
def prod (x : ℝ) (n : ℕ) :=
  ∏ j ∈ Finset.range n, (((2*(j:ℝ)+3/2)^2 + x^2)^2 /
    (((2*(j:ℝ)+3/2)^2+2*x^2+9/4)^2 - 4*x^2*(x^2+9/4)))

set_option maxHeartbeats 1000000 in
theorem prod_left : 0.117865546218 < prod 0.548705 64 ∧
    prod 0.548705 64 < 0.117865546219 := by
  norm_num [prod, Finset.prod_range_succ]

set_option maxHeartbeats 1000000 in
theorem prod_right : 0.117865747356 < prod 0.548715 64 ∧
    prod 0.548715 64 < 0.117865747357 := by
  norm_num [prod, Finset.prod_range_succ]

end Nilpotent.Cert
