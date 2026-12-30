import Nilpotent.MomentProduct
import Nilpotent.Growth
import Nilpotent.Vacuum
import Nilpotent.Laplace

noncomputable section
namespace Nilpotent.Legendre
open Frobenius Frobenius.Modes Dynamics Reflection Incoming Complex Filter
open scoped Topology ComplexConjugate

def D (ρ : ℝ) : ℂ :=
  Complex.exp ((ρ:ℂ)*Real.pi/4 + Complex.I*ρ*(↑(Real.log 2))/2)
def coeff (ρ : ℝ) : ℂ := Complex.I * (2 * (Real.sqrt 2:ℂ) * D ρ) / 4


theorem coeff_norm (ρ : ℝ) : ‖coeff ρ‖^2 = Real.exp (Real.pi*(ρ/2)) / 2 := by
  have hD : ‖D ρ‖^2 = Real.exp (Real.pi*(ρ/2)) := by
    rw [D, norm_exp, sq, ← Real.exp_add]
    congr 1
    generalize Real.log 2 = a
    simp
    ring_nf
  rw [coeff, norm_div, norm_mul, norm_I, one_mul, norm_mul, norm_mul, div_pow,
    mul_pow, hD, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  norm_num
  ring_nf

theorem goal_norm (ρ : ℝ) (l : ℂ) :
    ‖goal ρ l‖^2 = ‖l‖^2 * ‖Complex.Gamma (1+Complex.I*(ρ/2:ℝ))‖^2 := by
  rw [goal, show 1-Complex.I*(ρ/2:ℝ) = conj (1+Complex.I*(ρ/2:ℝ)) by
      simp [sub_eq_add_neg,map_ofNat], Gamma_conj, norm_mul, norm_conj, mul_pow]

variable {m ρ : ℝ}

private theorem clock_mass (M : Modes 1 m ρ 1) (c : J → V)
    (hm : 9*(1:ℝ)^2/4 < m+ρ^2) (hi : ∀ i, Asym M (c i) (bd i)) :
    mass (row c 0) =
      (Real.exp (-(Real.pi*ρ/2))^2 + 1) * ‖c 1 0‖^2 := by
  have h := (twist_eq (reflected M hm hi 0)).1
  rw [show -Real.pi*ν ρ 0 = -(Real.pi*ρ/2) by simp [ν,s]; ring_nf,
    show (1-0:J) = 1 by decide] at h
  rw [mass, Fin.sum_univ_two, row, row, h, norm_mul, norm_neg, norm_real,
    Real.norm_eq_abs, norm_conj, mul_pow, sq_abs]
  ring_nf

private theorem scalar (ρ : ℝ) :
    (Real.exp (-(Real.pi*ρ/2))^2 + 1) * (Real.exp (Real.pi*(ρ/2)) / 2) =
      Real.cosh (Real.pi*(ρ/2)) := by
  rw [Real.cosh_eq, ← mul_div_assoc, add_mul, sq, mul_assoc, ← Real.exp_add,
    show -(Real.pi*ρ/2) + Real.pi*(ρ/2) = 0 by ring_nf, Real.exp_zero]
  ring_nf

private theorem L_moment {q : ℝ} (f : Sol q ρ) : (f.moment : ℂ) = L f.w 1 := by
  rw [Sol.moment, L, ← integral_complex_ofReal]
  simp only [Complex.ofReal_mul,Complex.cpow_one]

theorem power_of_pair (M : Modes 1 m ρ 1) (c : J → V)
    (hm : 9*(1:ℝ)^2/4 < m+ρ^2) (hρ : 0 < ρ) (hi : ∀ i, Asym M (c i) (bd i))
    (f : Sol (m+ρ^2-2) ρ) {l : ℂ} (hl : Tendsto f.out atTop (𝓝 l))
    (hp : (f.Ap 0 : ℂ)*c 1 0 = coeff ρ * goal ρ l / ρ) :
    mass (row c 0) = Signals.R (mu 1 m ρ) ρ := by
  have hμ := heavy_mu one_pos hm
  have hq : m + ρ^2 - 2 = mu 1 m ρ ^ 2 + 1/4 := by rw [hμ.2.1]; ring_nf
  revert f
  rw [hq]
  intro f hl hp
  have hpos : 0 < mu 1 m ρ ^ 2 + 1/4 := by positivity
  have hz := f.Lne (f.bounded hpos hρ) hpos
  have hp' : (↑(mu 1 m ρ ^ 2 + 1/4 + 2 : ℝ) : ℂ) * L f.w 1 * c 1 0 = coeff ρ * goal ρ l := by
    rw [f.Ap_zero hpos hρ, ofReal_mul, ofReal_div, L_moment] at hp
    have hn := ofReal_ne_zero.mpr hρ.ne'
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at hp
    exact (div_left_inj₀ hn).mp hp
  have he := congrArg (fun z : ℂ => ‖z‖^2) hp'
  rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, norm_real,
      Real.norm_eq_abs, sq_abs, coeff_norm, goal_norm] at he
  rw [clock_mass M c hm hi, ← f.gamma hμ.1 hρ hl]
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_assoc, mul_comm (‖c 1 0‖^2), he, ← mul_assoc, scalar]
  ring_nf

end Nilpotent.Legendre
