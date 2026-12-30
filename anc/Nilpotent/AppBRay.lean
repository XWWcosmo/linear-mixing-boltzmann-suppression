import Nilpotent.VolterraSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module

/-! Appendix B, first paragraph. Use the ray parameter t, so
ẇ = z q and q̇ = -2iz q - z V(tz) w. The homogeneous solution
cancels in the derivative of w + J((t-1)z)q. -/
noncomputable section
namespace Nilpotent.Volterra
open Complex MeasureTheory Filter Set
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {V : ℂ → E →L[ℂ] E} {C r : ℝ} {z : ℂ} {w : ℂ → E} {q : ℝ → E} {v : E}

theorem kernel_deriv (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => J (ray z s - z))
      (-z * exp (2*I*(ray z t - z))) t := by
  have h : HasDerivAt (ray z) z t := by
    simpa [ray] using! ((hasDerivAt_id' (t:ℂ)).mul_const z).comp_ofReal
  apply (((((h.sub_const z).const_mul (2*I)).cexp).const_sub 1).div_const (2*I)).congr_deriv
  field_simp

omit [CompleteSpace E] [NormedSpace ℂ E] in
lemma ray_bound {g : ℝ → E} (hg : ContinuousOn g (Ici 1))
    (ht : Tendsto g atTop (𝓝 v)) : ∃ B : ℝ, ∀ t ≥ 1, ‖g t‖ ≤ B := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (ht.norm.eventually
    (gt_mem_nhds (show ‖v‖ < ‖v‖ + 1 by linarith)))
  obtain ⟨b,hb⟩ := (isCompact_Icc (a:=1) (b:=a)).exists_bound_of_continuousOn
    (hg.mono Icc_subset_Ici_self)
  refine ⟨max b (‖v‖+1), fun t ht' => ?_⟩
  rcases le_total t a with h | h
  · exact le_max_of_le_left (hb _ ⟨ht',h⟩)
  exact le_max_of_le_right (le_of_lt (ha t h))

theorem from_ode (h : Potential V C r) (hz : z ∈ sector r)
    (hw : ∀ t ≥ 1, HasDerivAt (fun s => w (ray z s)) (z • q t) t)
    (hq : ∀ t ≥ 1, HasDerivAt q ((-2*I*z) • q t -
      z • V (ray z t) (w (ray z t))) t)
    (tw : Tendsto (fun s => w (ray z s)) atTop (𝓝 v))
    (tq : Tendsto q atTop (𝓝 0)) : w z = v + K V w z := by
  let g := fun t => w (ray z t) + J (ray z t - z) • q t
  have hg (t : ℝ) (ht : t ∈ Ici 1) : HasDerivAt g (-F V w z t) t := by
    apply ((hw t ht).add ((kernel_deriv z t).fun_smul (hq t ht))).congr_deriv
    unfold F
    have e : exp (2*I*(ray z t-z)) = 1 - 2*I*J (ray z t-z) := by
      rw [J,mul_div_cancel₀ _ (show 2*I ≠ 0 by simp)]
      ring
    rw [e]
    module
  have hl : Tendsto g atTop (𝓝 v) := by
    have hJ : Tendsto (fun t => J (ray z t-z) • q t) atTop (𝓝 0) := by
      have hn := tq.norm
      rw [norm_zero] at hn
      apply squeeze_zero_norm' _ hn
      filter_upwards [eventually_gt_atTop 1] with t ht
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ray_kernel hz ht)
    simpa only [add_zero] using tw.add hJ
  have hc : ContinuousOn (fun s => w (ray z s)) (Ici 1) :=
    fun t ht => (hw t ht).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := ray_bound hc tw
  have hmeas : ContinuousOn (F V w z) (Ioi 1) := by
    have hv : ContinuousOn (fun s => V (ray z s)) (Ioi 1) :=
      h.cont.comp (by unfold ray; fun_prop) (fun _ ht => ray_mem hz ht)
    have hJ : Continuous (fun s => J (ray z s - z)) :=
      continuous_iff_continuousAt.mpr (fun s => (kernel_deriv z s).continuousAt)
    exact (continuousOn_const.mul hJ.continuousOn).smul
      (hv.clm_apply (hc.mono Ioi_subset_Ici_self))
  have hi : IntegrableOn (F V w z) (Ioi 1) := by
    apply (weight_int (C / ‖z‖ * B)).mono' (hmeas.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(1:ℝ)))] with t ht
    have ht' : 1 < t := ht
    have h' := h.nonneg
    have h₁ := (norm_nonneg _).trans (hB t ht'.le)
    have h₂ := h'.trans_lt h.small |>.trans_le hz.1
    rw [F,norm_smul,norm_mul]
    calc
      _ ≤ ‖z‖ * 1 * (C / ‖ray z t‖ ^ 2 * B) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (ray_kernel hz ht') (norm_nonneg _))
          ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (h.bound _ (ray_mem hz ht'))
            (hB _ ht'.le) (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)
      _ = _ := by
        have ht0 := zero_lt_one.trans ht'
        rw [weight,ray_norm ht',Real.rpow_neg ht0.le,Real.rpow_two]
        field_simp
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' hg hi.neg hl
  have h1 : g 1 = w z := by simp [g,ray,J]
  change (∫ t in Ioi (1:ℝ), - F V w z t) = _ at hh
  rw [integral_neg,h1] at hh
  unfold K
  have he := congrArg Neg.neg hh
  rw [← sub_eq_iff_eq_add']
  simpa using he.symm

end Nilpotent.Volterra
