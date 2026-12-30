import Nilpotent.Paper
import Nilpotent.AppE

/-! Semantic check for Appendix E. The growth factor cancels, but the
prefactor can vary when the bare mass is changed between models. -/
noncomputable section
namespace Nilpotent.Check
open Signals Filter Real Dynamics Frobenius Frobenius.Modes Incoming
open scoped Topology

/-- At fixed dimensionless bare mass squared, the double-large-gap
limit is impossible. The physical amplitude per displacement vanishes. -/
theorem fixed_bare (m : ℝ) :
    Tendsto (fun l => l - mu 1 m l) atTop (𝓝 0) ∧
    Tendsto (fun l => √(Q (mu 1 m l) l)) atTop (𝓝 0) := by
  have ht : Tendsto (fun l => mu 1 m l) atTop atTop := by
    simpa only [mu,one_pow,div_one,edge,show ∀ l : ℝ, m+l^2-9/4=l^2+(m-9/4) by
      intro l; ring] using! AppE.edge_top (m-9/4)
  constructor
  · simpa only [mu,one_pow,div_one,edge,neg_zero,neg_sub,show ∀ l : ℝ, m+l^2-9/4=l^2+(m-9/4) by
      intro l; ring] using (edge_shift (m-9/4)).neg
  have h := (AppE.strong_mixing m).2.2
  have g := tendsto_sqrt_atTop.comp ht
  have hpow := g.atTop_mul_atTop₀ (tendsto_sqrt_atTop.comp g)
  have hexp := tendsto_exp_atTop.comp ((ht.const_mul_atTop pi_pos).atTop_div_const (by norm_num : (0:ℝ)<2))
  have hh : Tendsto (fun l => √(Q (mu 1 m l) l) * (√(mu 1 m l) * √(√(mu 1 m l))) *
      exp (π*mu 1 m l/2)) atTop (𝓝 (Gamma (3/4)/√π)) := by
    simpa only [mu,one_pow,div_one] using h
  apply ((hh.div_atTop hexp).div_atTop hpow).congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with l hl
  simp only [Function.comp_apply]
  field_simp

def tuning (u : ℝ) := u^2 + 9/4 - (threshold 1 u)^2

/-- Diagnostic only. The following family changes the bare mass squared
with the frequency. Each model is on the exact unit-amplitude contour. -/
theorem changing_bare :
    Tendsto (fun u => threshold 1 u - u) atTop atTop ∧
    Tendsto (fun u => threshold 1 u / (u^2 * exp (π*u))) atTop (𝓝 1) ∧
    ∀ᶠ u in atTop, tuning u < 0 ∧ 0 < threshold 1 u ∧
      9/4 < tuning u + threshold 1 u ^ 2 ∧
      mu 1 (tuning u) (threshold 1 u) = u ∧
      √(Q u (threshold 1 u)) = 1 := by
  refine ⟨?_,?_,?_⟩
  · apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [over_line one_pos] with u h
    change u ≤ threshold 1 u - u
    linarith
  · simpa only [Signals.scale,one_pow] using threshold_limit (T:=1) one_pos
  filter_upwards [eventually_gt_atTop 1,over_line one_pos] with u hu ht
  have hu' : 0 < u := zero_lt_one.trans hu
  have hl : 0 < threshold 1 u := by linarith
  have hm : tuning u + threshold 1 u ^ 2 = u^2 + 9/4 := sub_add_cancel _ _
  refine ⟨?_,hl,by rw [hm];nlinarith,?_,?_⟩
  · have hb := mul_pos (sub_pos.mpr ht) (show 0 < threshold 1 u + 2*u by positivity)
    unfold tuning
    nlinarith
  · simp only [mu,one_pow,div_one,hm,add_sub_cancel_right,sqrt_sq hu'.le]
  · rw [(threshold_spec one_pos hu').2,one_pow,sqrt_one]

/-- Independently tie the unit-amplitude contour to the actual frozen-clock
Wightman function in H=k=1 units. Both heavy powers are present in g. -/
theorem measured_contour :
    ∀ᶠ u in atTop, let m := tuning u; let l := threshold 1 u
    ∃ (M : Modes 1 (m/1^2) (l/1) 1) (c : J → V) (g : ℝ → ℂ) (a : ℂ),
      (∀ i, Asym M (c i) (bd i)) ∧
      (∀ s, Tendsto (fun t => Units.measured M c 1 t (Units.back 1 1 s) 1 /
        Units.measured M c 1 t t 0) atTop (𝓝 (g s))) ∧
      Tendsto (sample u g) atTop (𝓝 a) ∧ ‖a‖ = 1 := by
  filter_upwards [changing_bare.2.2] with u hu
  obtain ⟨_,hl,hm,hμ,hQ⟩ := hu
  obtain ⟨M,c,g,a,hi,_,_,_,_,hW,ha,_,he,_⟩ :=
    Paper.predictions (H:=1) (k:=1) (ρ:=threshold 1 u) (m:=tuning u) one_pos one_pos
      (by simpa only [one_pow,mul_one] using hm) hl.le
  rw [hμ] at ha he
  rw [div_one] at he
  exact ⟨M,c,g,a,hi,hW,ha,by rw [←he,sqrt_sq (norm_nonneg _)] at hQ;exact hQ⟩

end Nilpotent.Check
