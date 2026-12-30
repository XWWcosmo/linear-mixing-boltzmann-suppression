import Mathlib.Algebra.Order.Star.Real
import Nilpotent.TopMode
import Mathlib.Tactic.FinCases

/-! The example at the beginning of Section 5.4. The frequency bounds
are rational certificates. They do not certify the numerically matched amplitudes. -/
noncomputable section
namespace Nilpotent.Three
open Matrix Complex Highest TopMode
local notation "J" => Fin 2
def ρ : J → ℝ := ![0.03,0]
def C : Matrix J J ℝ := !![0,3;-3,0]
def m : Matrix J J ℝ := (4:ℝ) • 1
def P (u : ℝ) := (u^2-1.75-0.03^2)*(u^2-1.75) - 36*u^2

theorem polynomial (u : ℝ) : u ∈ modes ρ C m ↔ 0 < u ∧ P u = 0 := by
  have hc : Cᵀ = -C := by ext i j;fin_cases i <;> fin_cases j <;> norm_num [C]
  have hm : m.PosSemidef := PosDef.one.posSemidef.smul (by norm_num : (0:ℝ) ≤ 4)
  have he : (indicial ρ C m (3/2-I*u)).det = (P u:ℂ) := by
    rw [Matrix.det_fin_two]
    norm_num [indicial,C,ρ,m,P]
    ring_nf
    norm_num [I_sq]
  rw [mode_set ρ C m hc hm]
  simp only [roots,Set.mem_ofPred_eq,he,ofReal_eq_zero]

def diff := Real.sqrt (39.5009^2-4*1.7509*1.75)
def low := Real.sqrt ((39.5009-diff)/2)
def high := Real.sqrt ((39.5009+diff)/2)

theorem intervals :
    0.27878787 < low ∧ low < 0.27878788 ∧ 6.27878788 < high ∧ high < 6.27878789 := by
  have h : 0 ≤ (39.5009:ℝ)^2-4*1.7509*1.75 := by norm_num
  have hd := Real.sq_sqrt h
  change diff ^ 2 = _ at hd
  have hp : 0 ≤ diff := Real.sqrt_nonneg _
  have h₁ : diff < 39.5009 := by nlinarith
  unfold low high
  rw [Real.lt_sqrt (by norm_num),Real.sqrt_lt (by linarith) (by norm_num),
    Real.lt_sqrt (by norm_num),Real.sqrt_lt (by linarith) (by norm_num)]
  constructor
  · by_contra! hl; nlinarith
  refine ⟨?_,?_,?_⟩ <;> by_contra! hl <;> nlinarith

theorem frequencies : modes ρ C m = {low,high} ∧ IsGreatest (modes ρ C m) high := by
  obtain ⟨a,b,c,d⟩ := intervals
  have hp : 0 ≤ diff := Real.sqrt_nonneg _
  have hd : diff ^ 2 = 39.5009^2-4*1.7509*1.75 := Real.sq_sqrt (by norm_num)
  have h₁ : diff < 39.5009 := by nlinarith
  have hl : low^2 = (39.5009-diff)/2 := Real.sq_sqrt (by linarith)
  have hh : high^2 = (39.5009+diff)/2 := Real.sq_sqrt (by linarith)
  have e : modes ρ C m = {low,high} := by
    ext u
    have hf : P u = (u^2-low^2)*(u^2-high^2) := by
      rw [hl,hh,P]
      linear_combination hd / 4
    rw [polynomial,hf,mul_eq_zero,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu,h|h⟩
      · left;nlinarith
      right;nlinarith
    rintro (rfl|rfl) <;> simp <;> linarith
  rw [e]
  exact ⟨rfl,by simp [IsGreatest,upperBounds];linarith⟩

end Nilpotent.Three
