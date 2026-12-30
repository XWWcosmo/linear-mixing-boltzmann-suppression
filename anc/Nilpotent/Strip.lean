import Nilpotent.Incoming
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Complex time on the upper half plane. The rescaling is constant along
a horizontal segment. Vertical segments use zero rescaling. -/
noncomputable section
namespace Nilpotent.Incoming
open Frobenius Complex
open Real (pi)
open scoped Topology
def τ (z : ℂ) := -log (-I*z) - Real.pi/2*I
def point (x y : ℝ) : ℂ := x + y * I

lemma slit {x y : ℝ} (h : 0 < y ∨ x ≠ 0) : -I*point x y ∈ slitPlane := by
  simpa [point,mem_slitPlane_iff] using h
lemma Zτ {z : ℂ} (h : z ≠ 0) : Z (τ z) = z := by
  unfold Z τ
  rw [neg_sub,sub_neg_eq_add,exp_add,exp_pi_div_two_mul_I,exp_log (by simpa using h)]
  linear_combination -z*I_sq

lemma τpos {x : ℝ} (hx : 0 < x) : τ x = ↑(-Real.log x) := by
  have u : -I*(x:ℂ) = exp (↑(Real.log x) - Real.pi/2*I) := by
    rw [sub_eq_add_neg, exp_add, ← ofReal_exp, Real.exp_log hx, ← neg_mul,
      ← neg_div,exp_neg_pi_div_two_mul_I, mul_comm]
  have := Real.pi_pos
  rw [τ,u,log_exp (by simp; linarith) (by simp; linarith),ofReal_neg]; ring
lemma τneg {x : ℝ} (hx : 0 < x) : τ (-x) = ↑(-Real.log x) - I*Real.pi := by
  have u : -I*(-(x:ℂ)) = exp (↑(Real.log x) + Real.pi/2*I) := by
    rw [exp_add, ← ofReal_exp, Real.exp_log hx, exp_pi_div_two_mul_I]; ring
  have := Real.pi_pos
  rw [τ,u,log_exp (by simp; linarith) (by simp; linarith),ofReal_neg]; ring

lemma τder {z : ℂ} (h : -I*z ∈ slitPlane) : HasDerivAt τ (-z⁻¹) z := by
  apply ((((hasDerivAt_log h).comp z ((hasDerivAt_id' z).const_mul (-I))).neg).sub_const
    (Real.pi/2*I)).congr_deriv
  have hn : z ≠ 0 := by rintro rfl; simp at h
  field_simp

def rescale (h : ℝ) (X : Data) : Data := fun j i => exp (↑(-(s j*h) : ℝ)) * X j i
def Ψ (ρ h : ℝ) (t : ℂ) (j i : J) := (↑(-(s j*h)) : ℂ) + phase ρ t j i

def K (m ρ : ℝ) (X : V) (i : J) :=
  (-3*ρ + b i*m)*X 1 + (2+a ρ i)*(1+a ρ i)*w i X

def Sol (m ρ : ℝ) (X : ℂ → V) := ∀ t, HasDerivAt X
    (dynamics 1 m ρ (X t) + exp (-2*t) • gradient 1 (X t)) t

def G (ρ h : ℝ) (X : ℂ → V) (z : ℂ) :=
  rescale h (F ρ (τ z) (X (τ z)))
def Gd (m ρ h : ℝ) (X : ℂ → V) (z : ℂ) : Data := fun j i =>
  exp (Ψ ρ h (τ z) j i) * b j * K m ρ (X (τ z)) i * (-z⁻¹)

variable {X : ℂ → V} {m ρ : ℝ}
lemma dv (hx : Sol m ρ X) (t : ℂ) (i : J) :
    HasDerivAt (fun t => v i (X t))
      ((-3-2*a ρ i)*v i (X t) - Z t^2*w i (X t) + (-3*ρ+b i*m)*X t 1) t := by
  have d := hasDerivAt_pi.mp (hx t)
  apply ((d 2).sub ((d 3).const_mul (b i))).congr_deriv
  rw [show Z t^2 = exp (-2*t) by rw [Z,sq,← exp_add];congr 1;ring]
  simp [dynamics,gradient,v,w,a]
  linear_combination (-ρ * X t 3) * bs i

lemma dF (hx : Sol m ρ X) (t : ℂ) (j i : J) :
    HasDerivAt (fun t => F ρ t (X t) j i)
      (exp (phase ρ t j i)*b j*K m ρ (X t) i) t := by
  have d := hasDerivAt_pi.mp (hx t)
  have dw : HasDerivAt (fun t => w i (X t)) (v i (X t)) t := by
    apply ((d 0).sub ((d 1).const_mul (b i))).congr_deriv
    simp [dynamics,gradient,v]
  have dz : HasDerivAt Z (-Z t) t := by
    unfold Z; simpa! [Z] using ((hasDerivAt_id' t).neg.cexp)
  have db := (dz.mul dw).add (((dv hx t i).add (dw.const_mul (1+a ρ i))).const_mul (b j))
  have dp : HasDerivAt (fun t => phase ρ t j i) (b j * Z t + a ρ i + 2) t := by
    apply (((dz.const_mul (-b j)).add ((hasDerivAt_id' t).const_mul (a ρ i))).add
      ((hasDerivAt_id' t).const_mul 2)).congr_deriv
    ring
  apply (dp.cexp.mul db).congr_deriv
  simp only [Pi.add_apply,Pi.mul_apply,K]
  linear_combination exp (phase ρ t j i) * Z t * (v i (X t)+(1+a ρ i)*w i (X t)) * bs j

lemma dG (hx : Sol m ρ X) (h : ℝ) {z : ℂ} (hz : -I*z ∈ slitPlane) :
    HasDerivAt (G ρ h X) (Gd m ρ h X z) z := by
  rw [hasDerivAt_pi]
  intro j; rw [hasDerivAt_pi]; intro i
  apply (((dF hx _ j i).comp z (τder hz)).const_mul
    (exp (↑(-(s j*h) : ℝ)))).congr_deriv
  rw [Gd,Ψ,exp_add]; ring
