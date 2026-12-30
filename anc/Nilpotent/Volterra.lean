import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Appendix B. The outgoing scalar kernel, its reflection, and the ray estimates.
The integration parameter is τ ∈ (1,∞), so the factor z is the Jacobian. -/
noncomputable section
namespace Nilpotent.Volterra
open Complex MeasureTheory Filter Set Metric
open scoped Topology ComplexConjugate

def J (x : ℂ) := (1 - exp (2 * I * x)) / (2 * I)

theorem J_bound {x : ℂ} (hx : 0 ≤ x.im) : ‖J x‖ ≤ 1 := by
  have h : ‖exp (2 * I * x)‖ ≤ 1 := by
    rw [norm_exp, Real.exp_le_one_iff]
    simp
    linarith
  rw [J, norm_div, norm_mul, norm_I, mul_one, norm_ofNat]
  exact (div_le_one (by norm_num)).mpr ((norm_sub_le _ _).trans (by rw [norm_one]; linarith))

theorem flip (x : ℝ) : -J (-(x:ℂ)) = conj (J x) := by
  simp [J, ← Complex.exp_conj, map_ofNat, div_neg]

def ray (z : ℂ) (t : ℝ) := (t:ℂ)*z

def sector (r : ℝ) := {z : ℂ | r ≤ ‖z‖ ∧ 0 ≤ z.im}
def inside (r : ℝ) := {z : ℂ | r < ‖z‖ ∧ 0 < z.im}

theorem isOpen_inside (r : ℝ) : IsOpen (inside r) := by
  change IsOpen ({z : ℂ | r < ‖z‖} ∩ {z : ℂ | 0 < z.im})
  exact
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_const Complex.continuous_im)

variable {z : ℂ} {r t : ℝ}

theorem inside_sub (r : ℝ) : inside r ⊆ sector r := fun _ hz => ⟨hz.1.le, hz.2.le⟩

theorem ray_norm (ht : 1 < t) (z : ℂ) : ‖ray z t‖ = t*‖z‖ := by
  simp [ray, abs_of_pos (by linarith : 0 < t)]

theorem ray_mem (hz : z ∈ sector r) (ht : 1 < t) : ray z t ∈ sector r := by
  refine ⟨?_, ?_⟩
  · rw [ray_norm ht]
    exact hz.1.trans (le_mul_of_one_le_left (norm_nonneg _) ht.le)
  · have := hz.2
    simpa [ray] using mul_nonneg (le_trans zero_le_one ht.le) this

theorem ray_inside (hz : z ∈ inside r) (ht : 1 < t) : ray z t ∈ inside r := by
  refine ⟨?_, ?_⟩
  · rw [ray_norm ht]
    exact hz.1.trans_le (le_mul_of_one_le_left (norm_nonneg _) ht.le)
  · simpa [ray] using mul_pos (lt_trans zero_lt_one ht) hz.2

theorem ray_kernel (hz : z ∈ sector r) (ht : 1 < t) : ‖J (ray z t - z)‖ ≤ 1 := by
  apply J_bound
  simpa [ray, sub_nonneg] using le_mul_of_one_le_left hz.2 ht.le

def weight (B t : ℝ) := B * t ^ (-(2:ℝ))

local notation "ν" => volume.restrict (Ioi (1:ℝ))

theorem weight_int (B : ℝ) : Integrable (weight B) ν :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) zero_lt_one).const_mul B

theorem weight_mass (B : ℝ) : (∫ t, weight B t ∂ν) = B := by
  unfold weight
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(2:ℝ) < -1) zero_lt_one]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {V : ℂ → E →L[ℂ] E} {C B : ℝ} {f : ℂ → E}

structure Potential (V : ℂ → E →L[ℂ] E) (C r : ℝ) : Prop where
  nonneg : 0 ≤ C
  small : C < r
  cont : ContinuousOn V (sector r)
  diff : DifferentiableOn ℂ V (inside r)
  bound : ∀ z ∈ sector r, ‖V z‖ ≤ C / ‖z‖^2

def F (V : ℂ → E →L[ℂ] E) (f : ℂ → E) (z : ℂ) (t : ℝ) :=
  (z * J (ray z t - z)) • (V (ray z t)) (f (ray z t))

def K (V : ℂ → E →L[ℂ] E) (f : ℂ → E) (z : ℂ) := ∫ t, F V f z t ∂ν

theorem bound (h : Potential V C r) (hf : ∀ w ∈ sector r, ‖f w‖ ≤ B)
    (hz : z ∈ sector r) (ht : 1 < t) :
    ‖F V f z t‖ ≤ weight (C / ‖z‖ * B) t := by
  have hp := h.nonneg.trans_lt h.small
  have hw := hp.trans_le hz.1
  have hq := h.nonneg
  have hp' := zero_lt_one.trans ht
  have hb := (norm_nonneg _).trans (hf z hz)
  rw [F, norm_smul, norm_mul]
  calc
    _ ≤ ‖z‖ * 1 * (C / ‖ray z t‖ ^ 2 * B) := by
      gcongr
      · exact ray_kernel hz ht
      · exact ((V _).le_opNorm _).trans
          (mul_le_mul (h.bound _ (ray_mem hz ht)) (hf _ (ray_mem hz ht))
            (norm_nonneg _) (by positivity))
    _ = _ := by
      rw [ray_norm ht, weight, Real.rpow_neg hp'.le, Real.rpow_two]
      field_simp

theorem major (h : Potential V C r) (hf : ∀ w ∈ sector r, ‖f w‖ ≤ B)
    (hz : z ∈ sector r) (ht : 1 < t) :
    ‖F V f z t‖ ≤ weight (C / r * B) t := by
  have hp := h.nonneg.trans_lt h.small
  have hc := h.nonneg
  have hb := (norm_nonneg _).trans (hf z hz)
  refine (bound h hf hz ht).trans ?_
  unfold weight
  have ho := lt_trans zero_lt_one ht
  gcongr
  exact hz.1

theorem op_bound (h : Potential V C r) (hf : ∀ w ∈ sector r, ‖f w‖ ≤ B)
    (hz : z ∈ sector r) : ‖K V f z‖ ≤ C / ‖z‖ * B :=
  (norm_integral_le_of_norm_le (weight_int _)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun _ ht => bound h hf hz ht))).trans_eq
    (weight_mass _)

theorem contraction (h : Potential V C r) (hf : ∀ w ∈ sector r, ‖f w‖ ≤ B)
    (hz : z ∈ sector r) : ‖K V f z‖ ≤ C / r * B :=
  (norm_integral_le_of_norm_le (weight_int _)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun _ ht => major h hf hz ht))).trans_eq
    (weight_mass _)

theorem F_meas (h : Potential V C r) (hf : ContinuousOn f (sector r)) (hz : z ∈ sector r) :
    AEStronglyMeasurable (F V f z) ν := by
  have hr : ContinuousOn (ray z) (Ioi 1) := by unfold ray; fun_prop
  have hx := (h.cont.comp' hr (fun _ ht => ray_mem hz ht)).clm_apply
    (hf.comp' hr (fun _ ht => ray_mem hz ht))
  have hk : ContinuousOn (fun t => z * J (ray z t - z)) (Ioi 1) := by
    unfold J ray; fun_prop
  exact (hk.smul hx).aestronglyMeasurable measurableSet_Ioi

theorem K_cont (h : Potential V C r) (hc : ContinuousOn f (sector r))
    (hf : ∀ w ∈ sector r, ‖f w‖ ≤ B) : ContinuousOn (K V f) (sector r) := by
  refine continuousOn_of_dominated (F := F V f) (fun _ hz => F_meas h hc hz)
    (fun _ hz => (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => major h hf hz ht)
    (weight_int _) ?_
  apply (ae_restrict_mem measurableSet_Ioi).mono
  intro t ht
  have hr : ContinuousOn (fun z => ray z t) (sector r) := by unfold ray; fun_prop
  have hx := (h.cont.comp' hr (fun _ hz => ray_mem hz ht)).clm_apply
    (hc.comp' hr (fun _ hz => ray_mem hz ht))
  have hk : ContinuousOn (fun z => z * J (ray z t - z)) (sector r) := by
    unfold J ray; fun_prop
  exact hk.smul hx

theorem F_diff (h : Potential V C r) (hd : DifferentiableOn ℂ f (inside r)) (ht : 1 < t) :
    DifferentiableOn ℂ (fun z => F V f z t) (inside r) := by
  have hr : DifferentiableOn ℂ (fun z => ray z t) (inside r) := by unfold ray; fun_prop
  have hx := (h.diff.comp hr (fun _ hz => ray_inside hz ht)).clm_apply
    (hd.comp hr (fun _ hz => ray_inside hz ht))
  have hk : DifferentiableOn ℂ (fun z => z * J (ray z t - z)) (inside r) := by
    unfold J ray; fun_prop
  exact hk.smul hx

/-- An integrable majorant on a common open domain suffices, by Cauchy's
estimate on smaller discs. No uniform decay of the differentiated phase at
the real boundary is used. -/
theorem holomorphic_integral {S : Set ℂ} (ho : IsOpen S)
    (f : ℂ → ℝ → E) (meas : ∀ z ∈ S, AEStronglyMeasurable (f z) ν)
    (hd : ∀ t : ℝ, 1 < t → DifferentiableOn ℂ (fun z => f z t) S)
    {g : ℝ → ℝ} (hg : Integrable g ν)
    (hb : ∀ z ∈ S, ∀ t : ℝ, 1 < t → ‖f z t‖ ≤ g t) :
    DifferentiableOn ℂ (fun z => ∫ t, f z t ∂ν) S := by
  classical
  intro z hz
  obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  let D := fun x t => deriv (fun w => f w t) x
  have ha := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := 1))
  have hderiv (x : ℂ) (hx : x ∈ S) (t : ℝ) (ht : 1 < t) :
      HasDerivAt (fun w => f w t) (D x t) x :=
    ((hd t ht).differentiableAt (ho.mem_nhds hx)).hasDerivAt
  have hmeas : AEStronglyMeasurable (D z) ν := by
    let G (s : ℂ) (t : ℝ) := if z + s ∈ S then s⁻¹ • (f (z+s) t - f z t) else 0
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ)) (f := G)
    · intro s
      by_cases hs : z+s ∈ S
      · simp only [G, hs, ↓reduceIte]
        exact ((meas _ hs).sub (meas z hz)).const_smul _
      · simp only [G, hs, ↓reduceIte]
        exact aestronglyMeasurable_const
    apply ha.mono
    intro t ht
    apply (hderiv z hz t ht).tendsto_slope_zero.congr'
    have hm : ∀ᶠ s in 𝓝[≠] (0:ℂ), z+s ∈ S :=
      ((continuous_const.add continuous_id).continuousAt.continuousWithinAt).eventually
        (ho.eventually_mem (show z + (0:ℂ) ∈ S by simpa))
    filter_upwards [hm] with s hs
    simp only [G, hs, ↓reduceIte]
  have hin : Integrable (f z) ν :=
    hg.mono' (meas z hz) (ha.mono fun t ht => hb _ hz _ ht)
  have hε' := half_pos hε
  have hincl (w : ℂ) (hw : w ∈ ball z (ε/2)) : closedBall w (ε/2) ⊆ S :=
    (closedBall_subset_closedBall' (by rw [mem_ball] at hw; linarith)).trans hsub
  have hincl' (w : ℂ) (hw : w ∈ ball z (ε/2)) : w ∈ S :=
    hincl w hw (mem_closedBall_self hε'.le)
  have hbound : ∀ᵐ t ∂ν, ∀ w ∈ ball z (ε/2), ‖D w t‖ ≤ g t / (ε/2) := by
    refine ha.mono fun t ht w hw => ?_
    exact norm_deriv_le_of_forall_mem_sphere_norm_le hε'
      ((hd t ht).diffContOnCl_ball (hincl w hw))
      (fun y hy => hb _ (hincl w hw (sphere_subset_closedBall hy)) _ ht)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := D)
    (ball_mem_nhds z hε') ((ho.eventually_mem hz).mono meas) hin hmeas hbound
    (hg.div_const (ε/2)) (ha.mono fun t ht w hw => hderiv w (hincl' w hw) t ht)
      ).2.differentiableAt.differentiableWithinAt

theorem K_diff (h : Potential V C r) (hc : ContinuousOn f (sector r))
    (hd : DifferentiableOn ℂ f (inside r))
    (hf : ∀ w ∈ sector r, ‖f w‖ ≤ B) : DifferentiableOn ℂ (K V f) (inside r) :=
  holomorphic_integral (isOpen_inside _) (F V f)
    (fun _ hz => F_meas h hc (inside_sub _ hz)) (fun _ ht => F_diff h hd ht)
    (weight_int _) (fun _ hz _ ht => major h hf (inside_sub _ hz) ht)

end Nilpotent.Volterra
