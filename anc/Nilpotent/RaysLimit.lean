import Nilpotent.Window

/-! High-frequency residues and the clock-normalised amplitude, §5.3.
The positive square roots of C and Q are the amplitudes in (5.8) and (5.12). -/
noncomputable section
namespace Nilpotent.Signals
open Vertical Filter Real
open scoped Topology

lemma Cpos {μ l : ℝ} (h : 0 < μ) (hl : 0 < l) : 0 < C μ l := by
  unfold C
  have := sinh_pos_iff.mpr (show 0 < π*l/2 by positivity)
  have := sinh_pos_iff.mpr (show 0 < 2*π*μ by positivity)
  positivity

lemma Qpos {μ l : ℝ} (h : 0 < μ) (hl : 0 < l) : 0 < Q μ l :=
  div_pos (Cpos h hl) (Rpos _ _)

theorem twice_frequency {μ : ℝ} (h : 0 < μ) :
    C μ (2*μ) = tanh (π*μ) / μ := by
  rw [C, show π*(2*μ)/2 = π*μ by ring, mul_assoc 2 π μ, sinh_two_mul, tanh_eq_sinh_div_cosh]
  have := sinh_pos_iff.mpr (show 0 < π*μ by positivity)
  have := cosh_pos (π*μ)
  field_simp

theorem residue_high {l : ℝ → ℝ} (hl : Tendsto l atTop atTop) :
    Tendsto (fun μ => √(C μ (l μ)) * √μ * exp (π*(μ-l μ/2))) atTop (𝓝 1) := by
  have t : Tendsto (fun x : ℝ => 4*x) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have u := (((Dlim.comp hl).pow 2).div (Dlim.comp t) one_ne_zero).sqrt
  norm_num at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0, hl.eventually (eventually_gt_atTop 0)] with μ h k
  have := Cpos h k
  rw [← sqrt_sq (show 0 ≤ √(C μ (l μ)) * √μ * exp (π*(μ-l μ/2)) by positivity),
    mul_pow, mul_pow, sq_sqrt this.le, sq_sqrt h.le, Cexp, sq (exp _), ← exp_add,
    show π*(μ-l μ/2)+π*(μ-l μ/2) = -(π*l μ-2*π*μ) by ring,exp_neg]
  congr 1
  have := Dpos (show 0 < 4*μ by positivity)
  field_simp

theorem edge_shift (c : ℝ) :
    Tendsto (fun μ => edge c μ - μ) atTop (𝓝 0) := by
  have t : Tendsto (fun μ => edge c μ + μ) atTop atTop := by
    simpa only [id_eq, add_comm] using tendsto_id.atTop_add_nonneg
      (g := edge c) (fun μ => sqrt_nonneg _)
  apply ((tendsto_const_nhds (x:=c)).div_atTop t).congr'
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-c),
    eventually_gt_atTop 1] with x hx hc hx'
  have hu : 0 ≤ x^2+c := by nlinarith
  unfold edge
  rw [div_eq_iff (by positivity), mul_comm, ← sq_sub_sq, sq_sqrt hu]
  ring

/-- In units H=1, m denotes bare mass squared, with either sign. -/
theorem half_boltzmann (m : ℝ) :
    Tendsto (fun μ => √(C μ (edge (9/4-m) μ)) * √μ * exp (π*μ/2)) atTop (𝓝 1) := by
  have s := edge_shift (9/4-m)
  have h : Tendsto (edge (9/4-m)) atTop atTop := by
    simpa using tendsto_id.atTop_add s
  have u := (residue_high h).mul (Real.continuous_exp.continuousAt.tendsto.comp ((s.const_mul π).div_const 2))
  norm_num [Function.comp_def] at u
  apply u.congr
  intro μ
  rw [mul_assoc _ (exp _) _, ← exp_add]
  congr 2
  ring

private lemma fixed_denom (μ : ℝ) :
    μ*D (4*μ)*E μ^2 * exp (π*μ) = 2*(μ*sinh (2*π*μ)*weight μ^2) := by
  rw [E, mul_pow, sq (exp _), ← exp_add, show π*μ/2+π*μ/2 = π*μ by ring,
    show μ*D (4*μ)*(weight μ ^ 2 * exp (π*μ))*exp (π*μ) =
      μ*weight μ ^ 2 * (D (4*μ) * (exp (π*μ)*exp (π*μ))) by ring,
    ← exp_add, show π*μ+π*μ = 2*π*μ by ring, D, sub_mul, one_mul, ← exp_add,
    show -(π*(4*μ)) + 2*π*μ = -(2*π*μ) by ring, sinh_eq]
  ring

private lemma fixed_eq {μ l : ℝ} (h : 0 < μ) (k : μ < l) :
    Q μ l ^ 2 / (l^2-μ^2) =
      D l ^ 4 * err (l+μ) * err (l-μ) * (π^2 / (μ*sinh (2*π*μ)*weight μ^2))^2 := by
  have hl := sub_pos.mpr k
  have h1 := h.trans k
  have h2 : 0 < l^2-μ^2 := by nlinarith
  have := wpos μ
  have := sinh_pos_iff.mpr (show 0 < 2*π*μ by positivity)
  rw [Qexp, fixed_denom]
  unfold err
  field_simp
  ring

/-- First asymptotic of (5.12), with frequency held fixed. -/
theorem fixed_frequency {μ : ℝ} (h : 0 < μ) :
    Tendsto (fun l => √(Q μ l) / √(√(l^2-μ^2))) atTop
      (𝓝 (π / (√(μ*sinh (2*π*μ))*weight μ))) := by
  have a : Tendsto (fun x : ℝ => x + μ) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have b : Tendsto (fun x : ℝ => x - μ) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right (atTop : Filter ℝ) (-μ) tendsto_id
  have u := ((((Dlim.pow 4).mul (Elim.comp a)).mul (Elim.comp b)).mul_const
    ((π^2 / (μ*sinh (2*π*μ)*weight μ^2))^2)).sqrt.sqrt
  have hw := wpos μ
  have hs := sinh_pos_iff.mpr (show 0 < 2*π*μ by positivity)
  rw [one_pow, one_mul, one_mul, one_mul, sqrt_sq (by positivity), sqrt_div (by positivity),
    sqrt_sq pi_pos.le, sqrt_mul (by positivity), sqrt_sq hw.le] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop μ] with l hl
  have ht := Qpos h (h.trans hl)
  change √(√(D l ^ 4 * err (l+μ) * err (l-μ) * _)) = _
  rw [← fixed_eq h hl, sqrt_div (by positivity), sqrt_sq ht.le, sqrt_div ht.le]

/-- At fixed positive μ, the amplitude grows like √λ. -/
theorem fixed_growth {μ : ℝ} (h : 0 < μ) :
    Tendsto (fun l => √(Q μ l) / √l) atTop
      (𝓝 (π / (√(μ*sinh (2*π*μ))*weight μ))) := by
  have v := (((tendsto_const_nhds (x:=μ)).div_atTop tendsto_id).pow 2).const_sub 1
  have u := (fixed_frequency h).mul v.sqrt.sqrt
  norm_num at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop μ] with l hl
  have := h.trans hl
  have h2 : 0 < l^2-μ^2 := by nlinarith
  rw [div_pow, ← div_self (by positivity : l^2 ≠ 0), ← sub_div, sqrt_div h2.le,
    sqrt_sq this.le, sqrt_div (sqrt_nonneg _)]
  field_simp

/-- Second asymptotic of (5.12), allowing any mixing with λ−μ → ∞. -/
theorem high_frequency {l : ℝ → ℝ} (h : Tendsto (fun μ => l μ - μ) atTop atTop) :
    Tendsto (fun μ => √(Q μ (l μ)) * (μ*exp (π*μ/2)) / √(√((l μ)^2-μ^2)))
      atTop (𝓝 1) := by
  have u := (ratio_lim h).sqrt.sqrt
  rw [sqrt_one, sqrt_one] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0, h.eventually (eventually_gt_atTop 0)] with μ hx hl
  have k := sub_pos.mp hl
  have ht := Qpos hx (hx.trans k)
  have h2 : 0 < (l μ)^2-μ^2 := by nlinarith
  have hs : 0 < scale μ := by unfold scale; positivity
  have e : ratio μ (l μ) = Q μ (l μ)^2 * (scale μ)^2 / ((l μ)^2-μ^2) := by
    rw [asymptotic hx k]
    field_simp
  rw [e, sqrt_div (by positivity), ← mul_pow, sqrt_sq (by positivity),
    sqrt_div (by positivity), sqrt_mul ht.le, scale, sqrt_mul (by positivity), sqrt_sq hx.le]
  rw [show √(exp (π*μ)) = exp (π*μ/2) by
    rw [← sqrt_sq (exp_pos (π*μ/2)).le, sq (exp _), ← exp_add,add_halves]]

theorem ray {b : ℝ} (hb : 1 < b) :
    Tendsto (fun μ => √(Q μ (b*μ)) * √μ * exp (π*μ/2)) atTop (𝓝 (√(√(b^2-1)))) := by
  have h : Tendsto (fun μ => b*μ - μ) atTop atTop := by
    simpa only [sub_mul, one_mul, id_eq] using tendsto_id.const_mul_atTop (sub_pos.mpr hb)
  have u := (high_frequency (l:=fun μ => b*μ) h).mul_const (√(√(b^2-1)))
  rw [one_mul] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with μ hx
  have : 0 < b^2-1 := by nlinarith
  rw [show (b*μ)^2 - μ^2 = (b^2-1)*μ^2 by ring, sqrt_mul this.le, sqrt_sq hx.le,
      sqrt_mul (sqrt_nonneg _)]
  field_simp
  rw [sq_sqrt hx.le, mul_comm]

theorem twice_ray :
    Tendsto (fun μ => √(Q μ (2*μ)) * √μ * exp (π*μ/2)) atTop (𝓝 (√(√3))) := by
  simpa using (show (2:ℝ)^2 - 1 = 3 by norm_num) ▸ ray (by norm_num : (1:ℝ) < 2)

theorem ray_zero {b : ℝ} (hb : 1 < b) :
    Tendsto (fun μ => √(Q μ (b*μ))) atTop (𝓝 0) := by
  have t : Tendsto (fun x => exp (π*x/2)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop pi_pos).atTop_div_const (by norm_num))
  apply ((ray hb).div_atTop (tendsto_sqrt_atTop.atTop_mul_atTop₀ t)).congr'
  filter_upwards [eventually_gt_atTop 0] with μ hx
  field_simp

theorem threshold_superlinear {T : ℝ} (ht : 0 < T) :
    Tendsto (fun μ => threshold T μ / μ) atTop atTop := by
  have h : Tendsto (fun x => x/threshold T x) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨clock_small ht, ?_⟩
    filter_upwards [eventually_gt_atTop 0, over_line ht] with μ hx hk
    exact div_pos hx (show 0 < threshold T μ by linarith)
  simpa [Pi.inv_def] using h.inv_tendsto_nhdsGT_zero

/-- Power asymptotic underlying the second estimate of (5.13). -/
theorem high_power {l : ℝ → ℝ} (h : Tendsto (fun μ => l μ - μ) atTop atTop) :
    Tendsto (fun μ => R μ (l μ) * √((l μ)^2-μ^2) / (μ*exp (π*(l μ-μ))))
      atTop (𝓝 1) := by
  have k : Tendsto l atTop atTop := by
    simpa using h.atTop_add_atTop (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  have t : Tendsto (fun x : ℝ => 4*x) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have u := (((Dlim.comp k).pow 2).div (Dlim.comp t) one_ne_zero).div
    ((high_frequency h).pow 2) (by norm_num)
  norm_num at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0, h.eventually (eventually_gt_atTop 0)] with μ hx hl
  have hk := hx.trans (sub_pos.mp hl)
  have hq := Qpos hx hk
  have hr := Rpos μ (l μ)
  have hd := Dpos hk
  have hd' := Dpos (show 0 < 4*μ by positivity)
  have h2 : 0 < (l μ)^2-μ^2 := by nlinarith
  simp only [Pi.div_apply, Function.comp_apply]
  rw [div_pow, mul_pow, sq_sqrt hq.le, sq_sqrt (sqrt_nonneg _), mul_pow, sq (exp _),
    ← exp_add,add_halves, Q, Cexp,
    show π*(l μ-μ) = π*l μ-2*π*μ + π*μ by ring, exp_add]
  field_simp

/-- λ = μ + (9/4−m)/(2μ) + o(1/μ) at fixed bare mass squared. -/
theorem edge_shift_scaled (m : ℝ) :
    Tendsto (fun μ => μ * (edge (9/4-m) μ - μ)) atTop (𝓝 ((9/4-m)/2)) := by
  let c := 9/4-m
  have t := ((edge_shift c).div_atTop tendsto_id).add_const 2
  rw [zero_add] at t
  apply ((tendsto_const_nhds (x:=c)).div t (by norm_num)).congr'
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-c),
    eventually_gt_atTop 1] with x hx hc hx'
  have hu : 0 ≤ x^2+c := by nlinarith
  change c / ((edge c x - x) / x + 2) = x * (edge c x - x)
  have a : 0 < edge c x + x := add_pos_of_nonneg_of_pos (sqrt_nonneg _) hx
  rw [show (edge c x - x) / x + 2 = (edge c x + x) / x by field_simp; ring,
    div_eq_iff (by positivity), mul_assoc x, ← mul_div_assoc, mul_div_cancel₀ _ hx.ne',
    mul_comm, ← sq_sub_sq, edge, sq_sqrt hu]
  ring

/-- With m = μ²+9/4−λ², this is (m+λ²)/λ² on the threshold curve.
The scaling is T⁴ μ² exp(2πμ), so it quantifies the relative cancellation. -/
theorem threshold_cancellation {T : ℝ} (ht : 0 < T) :
    Tendsto (fun μ => ((μ^2+9/4)/(threshold T μ)^2) * (T^4 * μ^2 * exp (2*π*μ)))
      atTop (𝓝 1) := by
  have t := ((tendsto_const_nhds (x:=(9:ℝ)/4)).div_atTop
    (tendsto_id.atTop_mul_atTop₀ tendsto_id)).const_add 1
  have u := (t.mul_const (T^4)).div ((threshold_limit ht).pow 2) (by positivity)
  rw [add_zero, one_mul, ← pow_mul, show 2*2 = 4 by decide, div_self (by positivity)] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0,over_line ht] with μ hx he
  have : 0 < threshold T μ := by linarith
  simp only [Pi.div_apply, id_eq, scale]
  rw [show 2*π*μ = π*μ+π*μ by ring, exp_add]
  field_simp

end Nilpotent.Signals
