import Nilpotent.Signals

noncomputable section
namespace Nilpotent.Signals
open Vertical Filter Real
open scoped Topology

theorem Etop : Tendsto E atTop atTop := by
  have h := Elim.pos_mul_atTop (by norm_num)
    (tendsto_id.const_mul_atTop (show 0 < 2*π^2 by positivity))
  have s : Tendsto (fun t => E t^2) atTop atTop := by
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_mul_cancel₀ _ (by positivity)
  apply tendsto_atTop.2
  intro b
  filter_upwards [s.eventually (eventually_ge_atTop (b^2))] with t ht
  exact le_of_sq_le_sq ht (Epos t).le

theorem Qtop {μ : ℝ} (h : 0 < μ) : Tendsto (Q μ) atTop atTop := by
  have a : Tendsto (fun x : ℝ => x + μ) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have b : Tendsto (fun x : ℝ => x - μ) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right (atTop : Filter ℝ) (-μ) tendsto_id
  have u := ((Dlim.pow 2).pos_mul_atTop (by norm_num) (Etop.comp a)).atTop_mul_atTop₀ (Etop.comp b)
  have := Epos μ
  have := Dpos (show 0 < 4*μ by positivity)
  simpa only [funext (Qexp μ),Function.comp_def] using
    u.atTop_div_const (show 0 < μ*D (4*μ)*E μ^2 * exp (π*μ) by positivity)

lemma Cmono {μ : ℝ} (h : 0 < μ) : StrictMonoOn (C μ) (Set.Ici 0) := by
  intro x hx y _ he
  have hp := sinh_pos_iff.mpr (show 0 < 2*π*μ by positivity)
  have hx' : 0 ≤ x := hx
  unfold C
  apply div_lt_div_of_pos_right _ (by positivity)
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  exact pow_lt_pow_left₀ (sinh_lt_sinh.mpr (by gcongr)) (sinh_nonneg_iff.mpr (by positivity)) (by decide)

lemma Ctop {μ : ℝ} (h : 0 < μ) : Tendsto (C μ) atTop atTop := by
  have ht := tendsto_exp_atTop.comp
    (tendsto_atTop_add_const_right _ (-(2*π*μ)) (tendsto_id.const_mul_atTop pi_pos))
  have a := ht.atTop_mul_pos (by norm_num : (0:ℝ) < 1^2) (Dlim.pow 2)
  have b := Dpos (show 0 < 4*μ by positivity)
  simpa only [funext (Cexp μ),Function.comp_def,id_eq,sub_eq_add_neg] using
    a.atTop_div_const (mul_pos h b)

lemma cross {f : ℝ → ℝ} (hc : Continuous f) (hf : StrictMonoOn f (Set.Ici 0))
    (hz : f 0 = 0) (ht : Tendsto f atTop atTop) {T : ℝ} (hp : 0 < T) :
    ∃! l, 0 ≤ l ∧ f l = T := by
  obtain ⟨x,hx,hT⟩ := ((eventually_ge_atTop (0:ℝ)).and (ht.eventually (eventually_ge_atTop T))).exists
  obtain ⟨y,hy,e⟩ := intermediate_value_Icc hx hc.continuousOn (show T ∈ Set.Icc (f 0) (f x) from
    ⟨by linarith, hT⟩)
  exact ⟨y,⟨hy.1,e⟩,fun w hw => hf.injOn hw.1 hy.1 (hw.2.trans e.symm)⟩

theorem unique_Q {μ T : ℝ} (h : 0 < μ) (ht : 0 < T) : ∃! l, 0 ≤ l ∧ Q μ l = T^2 :=
  cross (Qcont μ) (Qmono h) (Qzero μ) (Qtop h) (by positivity)

theorem unique_C {μ : ℝ} (h : 0 < μ) : ∃! l, 0 ≤ l ∧ C μ l = 1 :=
  cross (by unfold C; fun_prop) (Cmono h) (by simp [C]) (Ctop h) one_pos

def scale (μ : ℝ) := μ^2 * exp (π*μ)
def err (x : ℝ) := E x ^ 2 / (2*π^2*x)
def ratio (μ l : ℝ) :=
  D l ^ 4 * err (l+μ) * err (l-μ) / (D (4*μ)^2 * err μ^2)

lemma ratio_lim {l : ℝ → ℝ} (h : Tendsto (fun μ => l μ - μ) atTop atTop) :
    Tendsto (fun μ => ratio μ (l μ)) atTop (𝓝 1) := by
  have k : Tendsto l atTop atTop := by
    simpa using h.atTop_add_atTop (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  have f : Tendsto (fun μ : ℝ => 4*μ) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have z := ((((Dlim.comp k).pow 4).mul (Elim.comp (k.atTop_add_atTop tendsto_id))).mul
    (Elim.comp h)).div (((Dlim.comp f).pow 2).mul (Elim.pow 2)) (by norm_num)
  unfold ratio err
  simpa [Function.comp_def,Pi.div_def] using z

theorem asymptotic {μ l : ℝ} (h : 0 < μ) (k : μ < l) :
    Q μ l ^ 2 = ratio μ l * ((l / scale μ)^2 - (μ / scale μ)^2) := by
  have hl := sub_pos.mpr k
  have h1 := h.trans k
  have := pi_pos
  have := Epos μ
  have := Dpos (show 0 < 4*μ by positivity)
  rw [Qexp, ratio, scale]
  unfold err
  field_simp
  ring

lemma small : Tendsto (fun μ => μ / scale μ) atTop (𝓝 0) := by
  have u := tendsto_id.atTop_mul_atTop₀ (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop pi_pos))
  apply u.inv_tendsto_atTop.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Pi.inv_apply,id_eq,scale, Function.comp_apply]; field_simp

lemma line : Tendsto (fun μ => Q μ (2*μ)^2) atTop (𝓝 0) := by
  have k : Tendsto (fun μ : ℝ => 2*μ - μ) atTop atTop := by
    simpa [two_mul] using (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)
  have u := (ratio_lim (l:=fun μ => 2*μ) k).mul (((small.const_mul 2).pow 2).sub (small.pow 2))
  norm_num at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [asymptotic hx (by linarith : x < 2*x), mul_div_assoc]


/-- The threshold is selected only after existence and uniqueness. -/
def threshold (T μ : ℝ) : ℝ :=
  if h : 0 < μ ∧ 0 < T then (unique_Q h.1 h.2).exists.choose else 0

def unitC (μ : ℝ) : ℝ := if h : 0 < μ then (unique_C h).exists.choose else 0

lemma threshold_spec {T μ : ℝ} (ht : 0 < T) (h : 0 < μ) :
    0 ≤ threshold T μ ∧ Q μ (threshold T μ) = T^2 := by
  rw [threshold, dite_eq_left ⟨h,ht⟩]
  exact (unique_Q h ht).exists.choose_spec

lemma unitC_spec {μ : ℝ} (h : 0 < μ) :
    0 ≤ unitC μ ∧ C μ (unitC μ) = 1 := by
  rw [unitC,dite_eq_left h]
  exact (unique_C h).exists.choose_spec

lemma over_line {T : ℝ} (ht : 0 < T) :
    ∀ᶠ x in atTop, 2*x < threshold T x := by
  filter_upwards [eventually_gt_atTop 0, line.eventually (gt_mem_nhds (show 0 < (T^2)^2 by positivity))]
    with x hx hw
  have v := threshold_spec ht hx
  by_contra! k
  have u := (Qmono hx).monotoneOn v.1 (show 0 ≤ 2*x by positivity) k
  rw [v.2] at u
  exact not_le.mpr hw (pow_le_pow_left₀ (by positivity) u 2)

theorem threshold_limit {T : ℝ} (ht : 0 < T) :
    Tendsto (fun μ => threshold T μ / scale μ) atTop (𝓝 (T^2)) := by
  have k : Tendsto (fun μ => threshold T μ - μ) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [over_line ht] with x hx
    simp; linarith
  have h := ratio_lim k
  have u := (((tendsto_const_nhds (x:=(T^2)^2)).div h one_ne_zero).add (small.pow 2)).sqrt
  rw [zero_pow (by decide : 2 ≠ 0),add_zero,div_one,sqrt_sq (sq_nonneg T)] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0, over_line ht, h.eventually (lt_mem_nhds zero_lt_one)]
    with x hx hl hr
  have v := threshold_spec ht hx
  simp only [Pi.div_apply]
  rw [← v.2, asymptotic hx (by linarith : x < threshold T x), mul_div_cancel_left₀ _ hr.ne',
    sub_add_cancel, sqrt_sq (div_nonneg v.1 (by unfold scale; positivity))]

lemma clock_top {T : ℝ} (ht : 0 < T) : Tendsto (threshold T) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [over_line ht,eventually_gt_atTop 0] with x h hx
  simp; linarith

lemma clock_small {T : ℝ} (ht : 0 < T) :
    Tendsto (fun x => x/threshold T x) atTop (𝓝 0) := by
  have v := small.div (threshold_limit ht) (by positivity)
  rw [zero_div] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (by unfold scale; positivity)]

lemma C_needs {x : ℝ} (hx : 1 ≤ x) : 2*x < unitC x := by
  have h : 0 < x := by linarith
  have u := unitC_spec h
  by_contra! k
  have v := (Cmono h).monotoneOn u.1 (show 0 ≤ 2*x by positivity) k
  rw [u.2, Cexp, show π*(2*x)-2*π*x = 0 by ring, exp_zero, one_mul] at v
  have a := Dpos (show 0 < 2*x by positivity)
  have b := Dpos (show 0 < 4*x by positivity)
  have c := Dmono (by linarith : 2*x < 4*x)
  have d := Dlt (2*x)
  rw [le_div_iff₀ (by positivity)] at v
  nlinarith

theorem rms_limit :
    Tendsto (fun x => unitC x - (2*x + log x / π)) atTop (𝓝 0) := by
  have k : Tendsto unitC atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [eventually_ge_atTop 1] with x hx
    simpa using (show x ≤ unitC x by linarith [C_needs hx])
  have f : Tendsto (fun μ : ℝ => 4*μ) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have u := (((Dlim.comp f).log one_ne_zero).sub
    (((Dlim.comp k).log one_ne_zero).const_mul 2)).div_const π
  norm_num at u
  apply u.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx' : 0 < x := by linarith
  have e := (unitC_spec hx').2
  have al := Dpos (show 0 < unitC x by linarith [C_needs hx])
  have b := Dpos (show 0 < 4*x by positivity)
  rw [Cexp,div_eq_iff (by positivity),one_mul] at e
  have s := congrArg log e
  rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_pow,
    log_mul hx'.ne' b.ne'] at s
  push_cast at s
  have := pi_pos
  field_simp
  linarith

theorem log_power_limit {T : ℝ} (ht : 0 < T) :
    Tendsto (fun μ => log (R μ (threshold T μ)) / threshold T μ) atTop (𝓝 π) := by
  have h := clock_top ht
  have f : Tendsto (fun μ : ℝ => 4*μ) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have a : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have b := (a.mul (clock_small ht))
  have c := (((((Dlim.comp h).log one_ne_zero).const_mul 2).sub
    ((Dlim.comp f).log one_ne_zero)).sub_const (log (T^2))).div_atTop h
  have u := ((((clock_small ht).const_mul (2*π)).const_sub π).sub b).add c
  norm_num at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0, over_line ht] with x hx hl
  have hl0 : 0 < threshold T x := by linarith
  have e := (threshold_spec ht hx).2
  have r := Rpos x (threshold T x)
  have al := Dpos hl0
  have d := Dpos (show 0 < 4*x by positivity)
  rw [Q,div_eq_iff r.ne',Cexp,div_eq_iff (by positivity)] at e
  have s := congrArg log e
  rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_pow,
    log_mul (by positivity) (by positivity), log_mul (by positivity) r.ne',
    log_mul hx.ne' d.ne'] at s
  push_cast at s
  rw [log_pow, mul_comm 4 x] at s
  push_cast at s
  field_simp
  linarith

end Nilpotent.Signals
