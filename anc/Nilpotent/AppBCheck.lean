import Nilpotent.Saturation

/-! Appendix B.1. The finite parameter experiment, with exact inputs.
No numerical approximation to the nonzero entry is used as a premise. -/
noncomputable section
namespace Nilpotent.AppB
open Complex Matrix General Channels Reflection PairFamily General.Even
open scoped Real

def speeds : Fin 2 → ℝ := ![7/10,11/10]

theorem finite_inputs :
    Action.A (coupling 1) = Toy.connection 1 ∧
    massShift (coupling 1) (bare (21/4)) = M 1 2 ∧
    grad (7/10) (11/10) = Toy.gradient speeds ∧
    Real.sqrt (21/4 + 1^2 - 9/4) = 2 := by
  refine ⟨skew 1,?_,?_,?_⟩
  · simpa only [show (2:ℝ)^2+9/4-1^2 = 21/4 by norm_num] using PairFamily.mass 1 2
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · rw [show (21/4 + 1^2 - 9/4:ℝ) = 2^2 by norm_num]
    exact Real.sqrt_sq (by norm_num)

theorem finite_matching :
    ∃ (v : Vacuum (Toy.connection 1) (M 1 2) (Toy.gradient speeds))
      (r : Result v 2 (mode 1 2 0) (mode 1 2 2)) (κ : ℝ),
      v.d = speeds ∧ v.ν = 0 ∧ v.L = 1 ∧ r.S 1 0 = I*κ ∧
      r.S 0 1 = 0 ∧ ‖r.S 0 1‖ < (10:ℝ)⁻¹ ^ 10 ∧
      let n := readout (cseries (-3/2) r.p 0) v.u
      let a := proj (cseries (I*↑(2:ℝ)) r.w 0) v.u r.ε
      2 * ‖(r.w 0).1 1 * innerRow n a‖^2 =
        ‖r.S 1 0‖^2 / (4*Real.sinh (4*π)) := by
  obtain ⟨v,r,κ,hv,hn,hl,hs,h⟩ := Toy.unequal 1 (μ:=2) (by norm_num) speeds
    (by intro i; fin_cases i <;> norm_num [speeds]) (by norm_num [speeds])
  have h21 : r.S 1 0 = I*κ := by rw [hs]; rfl
  have h12 : r.S 0 1 = 0 := by rw [hs]; rfl
  refine ⟨v,r,κ,hv,hn,hl,h21,h12,by rw [h12,norm_zero]; positivity,?_⟩
  dsimp only at h ⊢
  rw [h,h21,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,sq_abs,
    show 2*π*2=4*π by ring,show (2:ℝ)*2 = 4 by norm_num]

end Nilpotent.AppB
