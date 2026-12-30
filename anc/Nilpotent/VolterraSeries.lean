import Nilpotent.Volterra

/-! The actual Volterra series. Uniform convergence is on the closed exterior,
including both signs of the real axis. Analyticity is on its interior. -/

noncomputable section
namespace Nilpotent.Volterra
open Complex MeasureTheory Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {V : ℂ → E →L[ℂ] E} {C r : ℝ} (v : E)

def term (V : ℂ → E →L[ℂ] E) (v : E) : ℕ → ℂ → E
  | 0 => fun _ => v
  | n+1 => K V (term V v n)

def solution (V : ℂ → E →L[ℂ] E) (v : E) (z : ℂ) := ∑' n, term V v n z

variable (h : Potential V C r)
include h

theorem geometric : 0 ≤ C/r ∧ C/r < 1 :=
  have hr := h.nonneg.trans_lt h.small
  ⟨div_nonneg h.nonneg hr.le, (div_lt_one hr).mpr h.small⟩

theorem dominant : Summable (fun n : ℕ => (C/r)^n * ‖v‖) :=
  (summable_geometric_of_lt_one (geometric h).1 (geometric h).2).mul_right _

theorem term_bound (n : ℕ) : ∀ z ∈ sector r, ‖term V v n z‖ ≤ (C/r)^n * ‖v‖ := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    intro z hz
    rw [term, pow_succ', mul_assoc]
    exact contraction h ih hz

theorem term_cont (n : ℕ) : ContinuousOn (term V v n) (sector r) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih => exact K_cont h ih (term_bound v h n)

theorem term_diff (n : ℕ) : DifferentiableOn ℂ (term V v n) (inside r) := by
  induction n with
  | zero => exact differentiableOn_const v
  | succ n ih => exact K_diff h (term_cont v h n) ih (term_bound v h n)

variable [CompleteSpace E]

theorem sums {z : ℂ} (hz : z ∈ sector r) :
    HasSum (fun n => term V v n z) (solution V v z) :=
  (Summable.of_norm_bounded (dominant v h) (fun n => term_bound v h n z hz)).hasSum

theorem uniform :
    TendstoUniformlyOn (fun n z => ∑ k ∈ Finset.range n, term V v k z)
      (solution V v) atTop (sector r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  exact fun ε hε => tendsto_finset_range.eventually
    ((Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_tsum (dominant v h) (term_bound v h))) ε hε)

theorem continuous : ContinuousOn (solution V v) (sector r) :=
  continuousOn_tsum (term_cont v h) (dominant v h) (term_bound v h)

theorem analytic : AnalyticOnNhd ℂ (solution V v) (inside r) :=
  (differentiableOn_tsum_of_summable_norm (dominant v h) (term_diff v h) (isOpen_inside _)
    (fun n z hz => term_bound v h n z (inside_sub _ hz))).analyticOnNhd (isOpen_inside _)

omit [CompleteSpace E] in
theorem solution_bound : ∀ z ∈ sector r, ‖solution V v z‖ ≤ (1 - C/r)⁻¹ * ‖v‖ := by
  intro z hz
  apply tsum_of_norm_bounded _ (fun n => term_bound v h n z hz)
  exact (hasSum_geometric_of_lt_one (geometric h).1 (geometric h).2).mul_right _

local notation "ν" => volume.restrict (Ioi (1:ℝ))

theorem fixed_point {z : ℂ} (hz : z ∈ sector r) :
    solution V v z = v + K V (solution V v) z := by
  have ha := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a:=1))
  let u (n : ℕ) := C/r * ((C/r)^n * ‖v‖)
  have hs : Summable u := (dominant v h).mul_left _
  have hi : Integrable (fun t => ∑' n, weight (u n) t) ν := by
    simp only [weight, hs.tsum_mul_right]
    exact weight_int _
  have ht : HasSum (fun n => term V v (n+1) z) (K V (solution V v) z) := by
    refine hasSum_integral_of_dominated_convergence
      (F := fun n => F V (term V v n) z) (f := F V (solution V v) z)
      (fun n => weight (u n))
      (fun n => F_meas h (term_cont v h n) hz)
      (fun n => ha.mono fun _ ht => major h (term_bound v h n) hz ht)
      (ha.mono fun _ _ => hs.mul_right _) hi ?_
    exact ha.mono fun t ht =>
      ((sums v h (ray_mem hz ht)).mapL (V (ray z t))).const_smul _
  unfold solution at *
  rw [(sums v h hz).summable.tsum_eq_zero_add, ht.tsum_eq]
  rfl

theorem asymptotic {z : ℂ} (hz : z ∈ sector r) :
    ‖solution V v z - v‖ ≤ C / ‖z‖ * ((1 - C/r)⁻¹ * ‖v‖) := by
  rw [fixed_point v h hz, add_sub_cancel_left]
  exact op_bound h (solution_bound v h) hz

omit [CompleteSpace E] in
theorem unique {f g : ℂ → E} {B D : ℝ}
    (hf : ContinuousOn f (sector r)) (hg : ContinuousOn g (sector r))
    (bf : ∀ z ∈ sector r, ‖f z‖ ≤ B) (bg : ∀ z ∈ sector r, ‖g z‖ ≤ D)
    (pf : ∀ z ∈ sector r, f z = v + K V f z) (pg : ∀ z ∈ sector r, g z = v + K V g z) :
    EqOn f g (sector r) := by
  have he (z : ℂ) (hz : z ∈ sector r) : (f-g) z = K V (f-g) z := by
    have ha := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a:=1))
    have hi := (weight_int _).mono' (F_meas h hf hz)
      (ha.mono fun _ ht => major h bf hz ht)
    have hj := (weight_int _).mono' (F_meas h hg hz)
      (ha.mono fun _ ht => major h bg hz ht)
    rw [Pi.sub_apply, pf z hz, pg z hz, add_sub_add_left_eq_sub, K, K, K, ← integral_sub hi hj]
    simp [F, smul_sub]
  have hi (n : ℕ) : ∀ z ∈ sector r, ‖(f-g) z‖ ≤ (C/r)^n * (B+D) := by
    induction n with
    | zero =>
      intro z hz
      rw [pow_zero, one_mul, Pi.sub_apply]
      exact (norm_sub_le _ _).trans (add_le_add (bf z hz) (bg z hz))
    | succ n ih =>
      intro z hz
      rw [he z hz, pow_succ', mul_assoc]
      exact contraction h ih hz
  intro z hz
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (geometric h).1 (geometric h).2).mul_const (B+D)
  rw [zero_mul] at hl
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto hl (Eventually.of_forall (fun n => hi n z hz))))

end Nilpotent.Volterra
