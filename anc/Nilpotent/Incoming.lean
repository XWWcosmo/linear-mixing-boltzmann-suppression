import Nilpotent.Clock

/-! Interaction-picture coordinates on the logarithmic time plane.
H=k=1, z=exp(-τ). First index is the sign of the incoming frequency;
second index is the circular polarisation, ordered by descending ν. -/
noncomputable section
namespace Nilpotent.Incoming
open Complex Frobenius Dynamics
open scoped ComplexConjugate
abbrev J := Fin 2
abbrev Data := J → J → ℂ
def s (i : J) : ℝ := if i = 0 then 1 else -1
def b (i : J) : ℂ := I * s i
def ν (ρ : ℝ) (i : J) := s i * ρ / 2
def a (ρ : ℝ) (i : J) : ℂ := b i * ρ / 2
def Z (t : ℂ) := exp (-t)
def w (i : J) (X : V) := X 0 - b i * X 1
def v (i : J) (X : V) := X 2 - b i * X 3
def B (ρ : ℝ) (t : ℂ) (X : V) (j i : J) :=
  Z t * w i X + b j * (v i X + (1 + a ρ i) * w i X)
def phase (ρ : ℝ) (t : ℂ) (j i : J) :=
  -b j * Z t + a ρ i * t + 2*t
def F (ρ : ℝ) (t : ℂ) (X : V) : Data :=
  fun j i => exp (phase ρ t j i) * B ρ t X j i
def bd (p : J) : Data := fun j i => if j = 0 ∧ i = p then ↑(2*Real.sqrt 2) else 0
lemma bs (j : J) : b j ^2 = -1 := by
  fin_cases j <;> norm_num [b,s,I_sq]
lemma bn (j : J) : ‖b j‖ = 1 := by fin_cases j <;> norm_num [b,s]
lemma flip (i : J) : b (1-i) = -b i := by fin_cases i <;> norm_num [b,s]
lemma b_conj (i : J) : conj (b i) = -b i := by simp [b]
end Nilpotent.Incoming
