import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace Nilpotent.Legendre

def u (t : ℝ) := Real.tanh t
def d (t : ℝ) := 1 - u t^2

structure Sol (q ρ : ℝ) where
  w : ℝ → ℝ
  v : ℝ → ℝ
  w0 : w 0 = 0
  v0 : v 0 = 1
  dw : ∀ t : ℝ, HasDerivAt w (v t) t
  dv : ∀ t : ℝ, HasDerivAt v ((q*d t-ρ^2)*w t) t

def Sol.out {q ρ : ℝ} (f : Sol q ρ) (t : ℝ) : ℂ :=
  (↑(f.v t) + Complex.I*ρ*f.w t)*Complex.exp (-Complex.I*ρ*t)

theorem du (t : ℝ) : HasDerivAt u (d t) t := by
  unfold d u
  simp only [Real.tanh_eq_sinh_div_cosh]
  apply ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne').congr_deriv
  field_simp

theorem d_pos (t : ℝ) : 0 < d t := by
  unfold d u
  nlinarith [Real.tanh_lt_one t, Real.neg_one_lt_tanh t]

end Nilpotent.Legendre
