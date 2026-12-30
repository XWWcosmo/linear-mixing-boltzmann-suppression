import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp

/-! The weighted remainder operator in the final paragraph of B.1.
The constant is independent of splittings among speeds of the same sign. -/
noncomputable section
namespace Nilpotent.AppB
open MeasureTheory Set Real Filter

def envelope (a y t : ℝ) := exp (-a * |y-t|)

theorem envelope_integral {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Integrable (envelope a y) ∧ (∫ t, envelope a y t) = 2/a := by
  let l := fun t : ℝ => exp (-a*y)*exp (a*t)
  let r := fun t : ℝ => exp (a*y)*exp (-a*t)
  have hn := neg_lt_zero.mpr ha
  have hl : IntegrableOn l (Iic y) :=
    Integrable.const_mul (integrableOn_exp_mul_Iic ha y) _
  have hr : IntegrableOn r (Ioi y) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi hn y) _
  have h : envelope a y = (Iic y).indicator l + (Ioi y).indicator r := by
    funext t
    by_cases ht : t ≤ y
    · simp [envelope,l,ht,not_lt.mpr ht,abs_of_nonneg (sub_nonneg.mpr ht),←exp_add]
      ring_nf
    · simp [envelope,r,ht,lt_of_not_ge ht,abs_of_neg (sub_neg.mpr (lt_of_not_ge ht)),←exp_add]
      ring_nf
  rw [h]
  have h₁ := hl.integrable_indicator measurableSet_Iic
  have h₂ := hr.integrable_indicator measurableSet_Ioi
  refine ⟨h₁.add h₂,?_⟩
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi]
  unfold l r
  rw [integral_const_mul,integral_const_mul,integral_exp_mul_Iic ha,integral_exp_mul_Ioi hn,
    neg_mul,exp_neg]
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weighted_estimate {c Y B C : ℝ} (hc : 0 < c) (hY : 0 < Y)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (y : ℝ) (g : ℝ → E)
    (hg : ∀ t ≥ Y, ‖g t‖ ≤ C/t * exp (-c*|y-t|) * (B * exp (-(c/2)*(t-Y)))) :
    exp (c/2*(y-Y)) * ‖∫ t in Ici Y, g t‖ ≤ (4*C/(c*Y))*B := by
  let b := exp (c/2*(y-Y))
  have hb : 0 < b := exp_pos _
  have ha : 0 < c/2 := by positivity
  obtain ⟨hi,he⟩ := envelope_integral ha y
  have hle (t) (ht : Y ≤ t) : ‖b • g t‖ ≤ (C/Y*B) * envelope (c/2) y t := by
    rw [norm_smul,Real.norm_of_nonneg hb.le]
    calc
      _ ≤ b * (C/t * exp (-c*|y-t|) * (B * exp (-(c/2)*(t-Y)))) :=
        mul_le_mul_of_nonneg_left (hg t ht) hb.le
      _ = C/t*B * exp (c/2*(y-Y) + (-c*|y-t|) + (-(c/2)*(t-Y))) := by
        simp only [b,exp_add]; ring
      _ ≤ _ := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hC hY ht) hB) _ (exp_pos _).le (by positivity)
        exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (y-t)) hc.le])
  have hi' := hi.const_mul (C/Y*B)
  calc
    _ = ‖∫ t in Ici Y, b • g t‖ := by rw [integral_smul,norm_smul,Real.norm_of_nonneg hb.le]
    _ ≤ ∫ t in Ici Y, (C/Y*B) * envelope (c/2) y t :=
      norm_integral_le_of_norm_le hi'.integrableOn
        ((ae_restrict_mem measurableSet_Ici).mono fun t ht => hle t ht)
    _ ≤ ∫ t, (C/Y*B) * envelope (c/2) y t :=
      integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun t => mul_nonneg (by positivity) (exp_pos _).le) hi'
    _ = _ := by rw [integral_const_mul,he]; field_simp; ring

theorem small_kernel {c C Y : ℝ} (hc : 0 < c) (hY : 0 < Y) (h : 4*C/c < Y) :
    4*C/(c*Y) < 1 := by
  rw [div_lt_iff₀ (by positivity),one_mul,mul_comm c]
  exact (div_lt_iff₀ hc).mp h

end Nilpotent.AppB
