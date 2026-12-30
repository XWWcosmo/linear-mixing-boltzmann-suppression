import Nilpotent.Legendre
import Nilpotent.Frobenius
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace Nilpotent.Legendre
open Frobenius MeasureTheory Set Real
open Complex (I)

def kernel (g w : ℝ → ℝ) (n : ℕ) (y t : ℝ) := d t * (u t ^ n * g (y*u t) * w t)
def K (g w : ℝ → ℝ) (n : ℕ) (y : ℝ) := ∫ t in Ioi (0:ℝ), kernel g w n y t

variable {q ρ : ℝ}
namespace Sol
variable (f : Sol q ρ)
def A (y : ℝ) := (q * K sinh f.w 0 y + y * K cosh f.v 0 y)/ρ
def Ap (y : ℝ) := (q * K cosh f.w 1 y + K cosh f.v 0 y + y * K sinh f.v 1 y)/ρ
def B (y : ℝ) := y * K sinh f.w 0 y
def Bp (y : ℝ) := K sinh f.w 0 y + y * K cosh f.w 1 y
def moment := ∫ t in Ioi (0:ℝ), u t * d t * f.w t
end Sol

def X (ρ y : ℝ) (a : V) := (-a 2 - ρ*a 1)/(y*I)^2
def Y (y : ℝ) (a : V) := a 1/(y*I)
def Xp (ρ y : ℝ) (a : V) := (X ρ y a - a 0)/y
def Yp (y : ℝ) (a : V) := (-a 3/(y*I)-Y y a)/y
def pair (f : Sol q ρ) (y : ℝ) (a : V) :=
  f.Ap y*X ρ y a - f.A y*Xp ρ y a - I*(f.Bp y*Y y a - f.B y*Yp y a)
