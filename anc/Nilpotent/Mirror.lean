import Nilpotent.Continuation
import Nilpotent.Incoming

/-! # Half-turn and real structure in the incoming and outgoing coordinates -/
noncomputable section
namespace Nilpotent.Incoming
open Complex Frobenius Dynamics
open scoped ComplexConjugate

theorem F_shift (ρ : ℝ) (t : ℂ) (X : V) (j i : J) :
    F ρ (t - I * Real.pi) X j i =
      -↑(Real.exp (ν ρ i * Real.pi)) * F ρ t X (1-j) i := by
  have hz : Z (t - I * Real.pi) = -Z t := by
    unfold Z
    rw [show -(t - I * Real.pi) = -t + Real.pi * I by ring, exp_add_pi_mul_I]
  have ha : a ρ i = I * ↑(ν ρ i) := by unfold a ν b; push_cast; ring
  have hp : phase ρ (t - I * Real.pi) j i =
      (↑(ν ρ i * Real.pi) : ℂ) + phase ρ t (1-j) i - 2 * Real.pi * I := by
    unfold phase
    rw [hz, flip, ha, ofReal_mul]
    linear_combination -((ν ρ i : ℂ) * Real.pi) * I_sq
  have hb : B ρ (t - I * Real.pi) X j i = -B ρ t X (1-j) i := by
    unfold B
    rw [hz, flip]
    ring
  unfold F
  rw [hb, hp, exp_sub, exp_add, exp_two_pi_mul_I, ofReal_exp]
  ring

theorem F_star (ρ t : ℝ) (X : V) (j i : J) :
    F ρ t (star X) j i = conj (F ρ t X (1-j) (1-i)) := by
  have hz : conj (Z t) = Z t := by simp [Z, ← exp_conj]
  simp [F, phase, B, w, v, a, flip, ← exp_conj, hz, b_conj, map_ofNat]
  ring

def mirrored (c : V) : V := ![conj (c 0), conj (c 1), conj (c 3), conj (c 2)]

theorem combo_star {m ρ : ℝ} (M : Modes 1 m ρ 1) (hm : 9*(1:ℝ)^2/4 < m+ρ^2)
    (t : ℝ) (c : V) : star (M.combo t c) = M.combo t (mirrored c) := by
  have hd : star (M.D t) = M.U t := by rw [← M.starU, star_star]
  simp [Modes.combo, mirrored, star_smul, M.realF one_pos hm, M.realP one_pos hm, M.starU, hd]
  abel

theorem twist_eq {μ ν : ℝ} {c c' : V}
    (h : Modes.twist μ c = (-↑(Real.exp (-Real.pi*ν)) : ℂ) • mirrored c') :
    c 0 = -↑(Real.exp (-Real.pi*ν)) * conj (c' 0) ∧
    c 3 = -I * ↑(Real.exp (-Real.pi*μ)) * ↑(Real.exp (-Real.pi*ν)) * conj (c' 2) := by
  refine ⟨by simpa [Modes.twist, mirrored] using congrFun h 0, ?_⟩
  have h3 : exp (rate 1 (-μ) * (-I * Real.pi)) * c 3 =
      -↑(Real.exp (-Real.pi*ν)) * conj (c' 2) := by
    simpa [Modes.twist, mirrored] using congrFun h 3
  have he : exp (-(rate 1 (-μ) * (-I * Real.pi))) =
      I * ↑(Real.exp (-Real.pi*μ)) := by
    rw [show -(rate 1 (-μ) * (-I * Real.pi)) =
      ↑(-Real.pi*μ : ℝ) + Real.pi / 2 * I - 2 * Real.pi * I by
        unfold rate
        push_cast
        linear_combination (μ : ℂ) * Real.pi * I_sq,
      exp_sub, exp_two_pi_mul_I, div_one, exp_add, exp_pi_div_two_mul_I, ofReal_exp, mul_comm]
  calc
    _ = exp (-(rate 1 (-μ) * (-I * Real.pi))) *
        (exp (rate 1 (-μ) * (-I * Real.pi)) * c 3) := by
          rw [← mul_assoc, ← exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    _ = _ := by rw [he, h3]; ring

end Nilpotent.Incoming
