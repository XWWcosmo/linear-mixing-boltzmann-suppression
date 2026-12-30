import Nilpotent.Exclusion

/-! Appendix D. An unsquared form of the high-frequency bound and a certified
rounding interval for the solution of g exp(2πg) = 1. -/

noncomputable section
namespace Nilpotent.AppD
open Real Exclusion

def cost (μ : ℝ) : ℝ := gap μ * exp (2 * π * gap μ)

theorem cost_below : cost 1.75019 < 1 := by
  have ha : gap 1.75019 ≤ 0.232308 := by norm_num [gap]
  have hb : 2 * π * gap 1.75019 ≤ 2 * 0.72982 := by
    have h := mul_le_mul pi_lt_d6.le ha (gap_pos (by norm_num)).le (by norm_num)
    linarith
  have hc : exp 0.72982 ≤ 2.07471 := by
    apply (exp_bound' (by norm_num : (0:ℝ) ≤ 0.72982) (by norm_num)
      (n := 10) (by decide)).trans
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hd : exp (2 * π * gap 1.75019) ≤ 2.07471 ^ 2 := by
    apply (exp_le_exp.mpr hb).trans
    rw [show (2:ℝ) * 0.72982 = 0.72982 + 0.72982 by ring, exp_add, sq]
    exact mul_self_le_mul_self (exp_pos _).le hc
  exact lt_of_le_of_lt (mul_le_mul ha hd (exp_pos _).le (by norm_num)) (by norm_num)

theorem cost_strict : StrictMonoOn cost (Set.Ioi (3/2)) := by
  intro a ha b hb h
  have ha' : 3/2 < a := ha
  have hb' : 3/2 < b := hb
  have hn : 0 < a := by linarith
  have hg : gap a < gap b := by
    apply sub_lt_sub (by linarith : a/2 < b/2)
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
  exact mul_lt_mul_of_pos hg
    (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hg (by positivity))) (gap_pos ha') (exp_pos _)

/-- Rigorous form of the last sentence of Appendix D. -/
theorem cutoff :
    ∃ μ : ℝ, 1.75019 < μ ∧ μ < 1.7502 ∧ cost μ = 1 ∧
      ∀ x : ℝ, 3/2 < x → cost x = 1 → x = μ := by
  have hcont : ContinuousOn cost (Set.Icc 1.75019 1.7502) := by
    have hg : ContinuousOn gap (Set.Icc 1.75019 1.7502) :=
      (continuousOn_id.div_const _).sub
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          (fun x hx => by have := hx.1; change (8:ℝ)*x ≠ 0; linarith))
    exact hg.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hg))
  obtain ⟨μ, hμ, he⟩ := intermediate_value_Ioo (by norm_num) hcont
    (show (1:ℝ) ∈ Set.Ioo (cost 1.75019) (cost 1.7502) from
      ⟨cost_below, numeric_gap le_rfl⟩)
  refine ⟨μ, hμ.1, hμ.2, he, ?_⟩
  intro x hx h
  exact cost_strict.injOn hx (lt_trans (by norm_num : (3:ℝ)/2 < 1.75019) hμ.1) (h.trans he.symm)

/-- The bound on the modulus is the square root of the audited quadratic bound. -/
theorem top_overlap {μ ξ : ℝ} {Z : ℂ} (hμ : 3/2 < μ) (hx : 0 ≤ ξ)
    (hb : ξ ≤ μ/2 + 9/(8*μ))
    (hz : ‖Z‖^2 ≤ 2 * sinh (π*ξ)^2 / sinh (2*π*μ)) :
    ‖Z‖ ≤ exp (-(π * gap μ)) := by
  have hh := hz.trans (hyperbolic hμ hx hb)
  rw [show -(2*π*gap μ) = -(π*gap μ) + -(π*gap μ) by ring, exp_add, ← sq] at hh
  nlinarith [exp_pos (-(π * gap μ))]

/-- From the squared per-clock bound of (6.11), including its power normalisation. -/
theorem unit_necessary {μ R a : ℝ} (hμ : 3/2 < μ) (hR : 1 ≤ R) (ha : 1 ≤ a)
    (hb : a^2 ≤ exp (-(2*π*gap μ)) / (gap μ * R)) :
    cost μ ≤ 1 ∧ μ < 1.7502 := by
  have hg := gap_pos hμ
  have hr : 0 < R := by linarith
  have ht := (one_le_div (by positivity : 0 < gap μ * R)).mp
    ((show 1 ≤ a^2 by nlinarith).trans hb)
  have hl := (le_mul_of_one_le_right hg.le hR).trans ht
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at hl
  exact ⟨hl, lt_of_not_ge (fun h => (numeric_gap h).not_ge hl)⟩

/-- Carry the exact finite-frequency prefactor from (4.19) into the gap bound. -/
theorem finite_prefactor {μ ξ : ℝ} (hμ : 3/2 < μ) (hx : 0 ≤ ξ)
    (hb : ξ ≤ μ/2 + 9/(8*μ)) :
    √2 * sinh (π*ξ) / √(sinh (2*π*μ)) =
      exp (-(π*(μ-ξ))) * (1-exp (-(2*π*ξ))) / √(1-exp (-(4*π*μ))) ∧
    exp (-(π*(μ-ξ))) * (1-exp (-(2*π*ξ))) / √(1-exp (-(4*π*μ))) ≤
      exp (-(π*gap μ)) := by
  have hp : 0 < μ := by linarith
  have hs : 0 < sinh (2*π*μ) := sinh_pos_iff.mpr (by positivity)
  have ha : 0 ≤ sinh (π*ξ) := sinh_nonneg_iff.mpr (by positivity)
  have hd : 0 < 1-exp (-(4*π*μ)) := sub_pos.mpr (exp_lt_one_iff.mpr (by
    exact neg_neg_of_pos (by positivity)))
  have hx' : 0 ≤ 1-exp (-(2*π*ξ)) := sub_nonneg.mpr (exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))
  have he (a : ℝ) : sinh a = exp a * (1-exp (-(2*a))) / 2 := by
    rw [sinh_eq, mul_sub, mul_one, ← exp_add, show a + -(2*a) = -a by ring]
  have hl : (√2 * sinh (π*ξ) / √(sinh (2*π*μ)))^2 =
      2 * sinh (π*ξ)^2 / sinh (2*π*μ) := by
    rw [div_pow, mul_pow, sq_sqrt hs.le, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hr : (exp (-(π*(μ-ξ))) * (1-exp (-(2*π*ξ))) / √(1-exp (-(4*π*μ))))^2 =
      2 * sinh (π*ξ)^2 / sinh (2*π*μ) := by
    rw [div_pow, mul_pow, sq_sqrt hd.le, he, he,
      show -(π*(μ-ξ)) = π*ξ - π*μ by ring, exp_sub,
      show 2*(π*ξ) = 2*π*ξ by ring, show 2*(2*π*μ) = 4*π*μ by ring,
      show 2*π*μ = π*μ+π*μ by ring, exp_add]
    field_simp
  constructor
  · exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (hl.trans hr.symm)
  · have hu := hr.trans_le (hyperbolic hμ hx hb)
    rw [show -(2*π*gap μ) = -(π*gap μ) + -(π*gap μ) by ring, exp_add, ← sq] at hu
    exact le_of_sq_le_sq hu (exp_pos _).le

end Nilpotent.AppD
