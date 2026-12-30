import Nilpotent.Laplace
import Nilpotent.Strip
import Nilpotent.Continuation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Nilpotent.Legendre
open Complex Frobenius Dynamics Filter Topology Set
open Incoming (τ Z Zτ τder)
open scoped Real

variable {m ρ y : ℝ}
def axis (M : Modes 1 m ρ 1) (c : V) (y : ℝ) := M.full (τ (y*I)) c
variable (M : Modes 1 m ρ 1) (c : V)

theorem X_eq (ρ y : ℝ) (a : V) : X ρ y a = (a 2 + ρ*a 1)/(y:ℂ)^2 := by
  rw [X,mul_pow,I_sq]; ring

theorem Y_eq (y : ℝ) (a : V) : Y y a = -I*a 1 / y := by
  rw [Y,div_mul_eq_div_div,div_I]; ring

theorem axis_jet (hy : 0 < y) (i : Fin 4) :
    HasDerivAt (fun s => axis M c s i)
      ((dynamics 1 m ρ (axis M c y) - (y:ℂ)^2 • gradient 1 (axis M c y)) i *
      (-(y:ℂ)⁻¹)) y := by
  have hn := ofReal_ne_zero.mpr hy.ne'
  have hs : -I * (y*I) ∈ slitPlane := by simp [mem_slitPlane_iff,hy]
  have h := ((hasDerivAt_pi.mp (M.full_deriv (τ (y*I)) c) i).comp
    (h:=τ) (y*I) (τder hs)).comp (h:=fun s : ℝ => (s:ℂ)*I) y
      ((hasDerivAt_id' y).ofReal_comp.mul_const I)
  apply h.congr_deriv
  have hz : exp (-2 * τ (y*I)) = -(y:ℂ)^2 := by
    rw [show -2*τ (y*I) = -τ (y*I) + -τ (y*I) by ring,exp_add,← sq,
      ← Z,Zτ (mul_ne_zero hn I_ne_zero),mul_pow,I_sq];ring
  simp only [hz, ofReal_one,axis,neg_smul,sub_eq_add_neg]
  field_simp

theorem dX (hy : 0 < y) :
    HasDerivAt (fun s => X ρ s (axis M c s)) (Xp ρ y (axis M c y)) y := by
  have hn := ofReal_ne_zero.mpr hy.ne'
  simp_rw [X_eq]
  have h := axis_jet M c hy
  apply (((h 2).add ((h 1).const_mul (ρ:ℂ))).div ((hasDerivAt_id' y).ofReal_comp.pow 2)
    (pow_ne_zero 2 hn)).congr_deriv
  simp [Xp,X_eq,dynamics,gradient]
  field_simp
  ring

theorem dY (hy : 0 < y) :
    HasDerivAt (fun s => Y s (axis M c s)) (Yp y (axis M c y)) y := by
  have hn := ofReal_ne_zero.mpr hy.ne'
  simp_rw [Y_eq]
  apply (((axis_jet M c hy 1).const_mul (-I)).div (hasDerivAt_id' y).ofReal_comp hn).congr_deriv
  simp [Yp,Y_eq,dynamics,gradient,div_mul_eq_div_div,div_I]
  field_simp
  ring

theorem dXp (hy : 0 < y) :
    HasDerivAt (fun s => Xp ρ s (axis M c s))
      (X ρ y (axis M c y) - I*ρ*Y y (axis M c y)/y) y := by
  have hn := ofReal_ne_zero.mpr hy.ne'
  apply (((dX M c hy).sub (axis_jet M c hy 0)).div (hasDerivAt_id' y).ofReal_comp hn).congr_deriv
  simp [Xp,X_eq,Y_eq,dynamics,gradient]
  field_simp
  ring_nf
  simp [I_sq]

theorem dYp (hy : 0 < y) :
    HasDerivAt (fun s => Yp s (axis M c s))
      (Y y (axis M c y) - ↑(m+ρ^2-2:ℝ)*Y y (axis M c y)/(y:ℂ)^2 -
      I*ρ*X ρ y (axis M c y)/y) y := by
  have hn := ofReal_ne_zero.mpr hy.ne'
  have h := ((axis_jet M c hy 3).neg.div ((hasDerivAt_id' y).ofReal_comp.mul_const I)
    (mul_ne_zero hn I_ne_zero)).sub (dY M c hy)
  apply (h.div (hasDerivAt_id' y).ofReal_comp hn).congr_deriv
  simp [Yp,X_eq,Y_eq,dynamics,gradient,div_mul_eq_div_div,div_I]
  field_simp
  ring_nf
  simp [I_sq]
  ring

variable {q : ℝ} (f : Sol (m+ρ^2-2) ρ)

theorem dpair (hq : 0 < m+ρ^2-2) (hρ : 0 < ρ) (hy : 0 < y) :
    HasDerivAt (fun s => pair f s (axis M c s)) 0 y := by
  obtain ⟨hw,hv⟩ := f.regular hq hρ
  have a := (f.dA hw hv y).ofReal_comp
  have b := (f.dB hw y).ofReal_comp
  have u := (f.dAp hw hv hρ hy).ofReal_comp
  have v := (f.dBp hw hv hρ hy).ofReal_comp
  apply (((u.mul (dX M c hy)).sub (a.mul (dXp M c hy))).sub
    (((v.mul (dY M c hy)).sub (b.mul (dYp M c hy))).const_mul I)).congr_deriv
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem pair_const (hq : 0 < m+ρ^2-2) (hρ : 0 < ρ) (hy : 0 < y) {x : ℝ} (hx : 0 < x) :
    pair f y (axis M c y) = pair f x (axis M c x) := by
  have dh := fun s (hs : s ∈ Ioi (0:ℝ)) => dpair M c f hq hρ (show 0<s from hs)
  apply (convex_Ioi (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜:=ℝ)
    (f:=fun s => pair f s (axis M c s)) _ _ hy hx
  · exact fun s hs => (dh s hs).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [fderivWithin_of_isOpen isOpen_Ioi hs, (dh s hs).hasFDerivAt.fderiv]
    simp
