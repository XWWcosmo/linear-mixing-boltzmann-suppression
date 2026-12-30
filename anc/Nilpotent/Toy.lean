import Nilpotent.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Section 3.2. The two unequal-speed channels, ordered slow then fast. -/
noncomputable section
namespace Nilpotent.Toy
open Matrix Complex Reflection
open scoped Matrix ComplexConjugate

def lower (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; z, 1]

theorem imaginary (z : ℂ) :
    (lower z).map star * lower z = 1 ↔ ∃ κ : ℝ, z = I * κ := by
  constructor
  · intro h
    have he := congrArg Complex.re (congrFun (congrFun h 1) 0)
    simp [lower, Matrix.mul_apply, Fin.sum_univ_two] at he
    exact ⟨z.im, Complex.ext (by simp; linarith) (by simp)⟩
  · rintro ⟨κ, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lower, Matrix.mul_apply, Fin.sum_univ_two]

def S (κ : ℝ) := lower (I * κ)
def hi (κ : ℝ) := Real.sqrt (1+κ^2/4) + |κ|/2
def lo (κ : ℝ) := Real.sqrt (1+κ^2/4) - |κ|/2

theorem hi_pos (κ : ℝ) : 0 < hi κ := by unfold hi; positivity

theorem hi_lo (κ : ℝ) : hi κ * lo κ = 1 := by
  rw [hi, lo, ← sq_sub_sq, Real.sq_sqrt (by positivity), div_pow, sq_abs]
  ring

theorem lo_inv (κ : ℝ) : lo κ = (hi κ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (hi_lo κ)

theorem diff (κ : ℝ) : hi κ - (hi κ)⁻¹ = |κ| := by rw [← lo_inv, hi, lo]; ring

theorem hi_one (κ : ℝ) : 1 ≤ hi κ := by
  unfold hi
  exact le_add_of_le_of_nonneg (Real.le_sqrt_of_sq_le (by nlinarith)) (by positivity)

theorem det (κ t : ℝ) :
    (t • (1 : Matrix (Fin 2) (Fin 2) ℂ) - S κ * (S κ)ᴴ).det =
      ((t^2 - (2 + κ^2)*t + 1 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp [S, lower, vecMul, dotProduct, Fin.sum_univ_two, Complex.real_smul]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem poly (κ t : ℝ) :
    t^2 - (2+κ^2)*t + 1 = (t - hi κ ^ 2) * (t - lo κ ^ 2) := by
  have hsum : hi κ ^ 2 + lo κ ^ 2 = 2 + κ^2 := by
    have h : (hi κ - lo κ)^2 = κ^2 := by rw [lo_inv, diff, sq_abs]
    nlinarith [hi_lo κ]
  have hprod : hi κ^2 * lo κ^2 = 1 := by rw [← mul_pow, hi_lo, one_pow]
  linear_combination t * hsum - hprod

/-- The range here is the squared singular spectrum, including κ=0. -/
theorem values (κ : ℝ) (t : ℝ) :
    t ∈ Set.range (x (S κ)) ↔ t = hi κ ^ 2 ∨ t = lo κ ^ 2 := by
  change t ∈ Set.range (gram (S κ)).eigenvalues ↔ _
  rw [← (gram (S κ)).spectrum_real_eq_range_eigenvalues, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, det,
    Complex.ofReal_eq_zero, poly, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem max_sq (κ : ℝ) : IsGreatest (Set.range (x (S κ))) (hi κ ^ 2) := by
  refine ⟨(values κ _).mpr (Or.inl rfl), ?_⟩
  intro t ht
  rcases (values κ t).mp ht with rfl | rfl
  · exact le_rfl
  rw [lo_inv]
  exact pow_le_pow_left₀ (by have := hi_pos κ; positivity)
    ((inv_le_one_of_one_le₀ (hi_one κ)).trans (hi_one κ)) 2

end Nilpotent.Toy
