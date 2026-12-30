import Nilpotent.Normal
import Nilpotent.Rays
import Nilpotent.Triangular
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace Nilpotent.Normal
open Complex Matrix Filter Incoming
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d ν : ι → ℝ} {B C : Matrix ι ι ℂ} {X : ℂ → ι → ℂ}
  {p : ι → ℂ} {c : ℝ}

def Estimate (d ν : ι → ℝ) (B C : Matrix ι ι ℂ) (X : ℂ → ι → ℂ) :=
  ∀ (h : ℝ) {z : ℂ}, -I*z ∈ slitPlane → radius d B ≤ ‖z‖ → ∀ {H : ℝ}, |z.im-h| ≤ H →
  ∃ v, HasDerivAt (Y d ν B h X) v z ∧ ‖v‖ ≤ control d ν B C H / ‖z‖^2 * ‖Y d ν B h X z‖

variable (he : Estimate d ν B C X)
  (hp : Tendsto (fun t : ℝ => Y d ν B 0 X t) atTop (𝓝 p))

include he hp in
lemma upward {h : ℝ} (hh : 0 < h) :
    Tendsto (fun x => Y d ν B h X (point x h)) atTop (𝓝 (Triangular.weight d h p)) := by
  have v : Tendsto (fun x => Y d ν B 0 X (point x h)) atTop (𝓝 p) := by
    apply Transport.vertical_eventually (G:=fun x y => Y d ν B 0 X (point x y))
      (control_nonneg d ν B C h) hh _ (.inl rfl)
    · simpa [point] using hp
    filter_upwards [eventually_ge_atTop (radius d B)] with x hx
    have nx : 0 < x := lt_of_lt_of_le one_pos ((radius_ge_one _ _).trans hx)
    intro y hy
    have hr : radius d B ≤ ‖point x y‖ := hx.trans (by simpa [point] using re_le_norm (point x y))
    obtain ⟨a,ha,da⟩ := he 0 (slit (.inr nx.ne')) hr (H:=h) (by simp [point,abs_of_nonneg hy.1,hy.2])
    have q : HasDerivAt (point x) I y := by
      unfold point; simpa only [one_mul] using ((hasDerivAt_id' (y:ℂ)).mul_const I).comp_ofReal.const_add (x:ℂ)
    refine ⟨_,ha.scomp y q,?_⟩
    rw [norm_smul,norm_I,one_mul]
    rw [pnorm] at da
    exact da.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (control_nonneg _ _ _ _ _)
      (sq_pos_of_ne_zero nx.ne') (le_add_of_nonneg_right (sq_nonneg _))) (norm_nonneg _))
  rw [tendsto_pi_nhds]
  intro j
  apply ((tendsto_pi_nhds.mp v j).const_smul (Real.exp (-(d j*h)))).congr
  intro x
  simp [Y,Complex.real_smul]

include he in
set_option maxHeartbeats 800000 in
lemma horizontal_deriv {h : ℝ} (hh : radius d B ≤ h) (x : ℝ) :
    ∃ v, HasDerivAt (fun t => Y d ν B h X (point t h)) v x ∧
      ‖v‖ ≤ control d ν B C 0 / (x^2+h^2) * ‖Y d ν B h X (point x h)‖ := by
  have hpos := lt_of_lt_of_le one_pos ((radius_ge_one _ _).trans hh)
  have hr : radius d B ≤ ‖point x h‖ := hh.trans (by
    simpa [point] using im_le_norm (point x h))
  obtain ⟨a,ha,da⟩ := he h (slit (.inl hpos)) hr (H:=0) (by simp [point])
  have q : HasDerivAt (fun t => point t h) 1 x := by
    simpa only [point] using ((hasDerivAt_id' (x:ℂ)).add_const (h*I)).comp_ofReal
  have a1 := ha.scomp x q
  refine ⟨_,a1,?_⟩
  rwa [one_smul,← pnorm]

include he hp in
theorem relative (hs : ∀ i, d i ≠ c → p i = 0) :
    Tendsto (fun y : ℝ => Real.exp (c*y) • Y d ν B y X (point 0 y)) atTop (𝓝 p) := by
  have hlim : Tendsto (fun y : ℝ => Real.pi*control d ν B C 0/y) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _
  have hzero : Tendsto (fun y : ℝ => (Real.pi*control d ν B C 0/y)/(1-Real.pi*control d ν B C 0/y)
      * ‖p‖) atTop (𝓝 0) := by
    simpa using (hlim.div (hlim.const_sub 1) (by norm_num)).mul_const ‖p‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hzero
  filter_upwards [eventually_ge_atTop (radius d B),hlim.eventually (gt_mem_nhds zero_lt_one)] with y hy hq
  have hy' := lt_of_lt_of_le one_pos ((radius_ge_one _ _).trans hy)
  choose a hd hb using horizontal_deriv he hy
  obtain ⟨v,_,hv,_,hu⟩ := Transport.horizontal (control_nonneg d ν B C 0) hy' hd hb
  have e := tendsto_nhds_unique hv (upward he hp hy')
  rw [Triangular.weight_eq d _ _ hs] at e
  have h := mul_le_mul_of_nonneg_left ((hu hq).1 0) (Real.exp_pos (c*y)).le
  rw [e,← Real.norm_of_nonneg (Real.exp_pos (c*y)).le,← norm_smul, smul_sub,smul_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add,add_neg_cancel,Real.exp_zero,
    one_smul,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_neg] at h
  apply h.trans_eq
  have hn := (Real.exp_pos (c*y)).ne'
  field_simp

include he hp in
theorem vanish (hs : ∀ i, d i ≠ c → p i = 0) (hc : 0 < c)
    (hr : ∀ᶠ y : ℝ in atTop, ‖X (point 0 y)‖ ≤ 2 * Real.exp (margin d ν 0) *
      ‖Y d ν B y X (point 0 y)‖) :
    Tendsto (fun y : ℝ => X (y * I)) atTop (𝓝 0) ∧
    Tendsto (fun y : ℝ => y • X (y * I)) atTop (𝓝 0) := by
  have h := (relative he hp hs).norm
  have a := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
  simp only [Real.rpow_one] at a
  have b := (a.mul h).const_mul (2 * Real.exp (margin d ν 0))
  rw [zero_mul,mul_zero] at b
  have k : Tendsto (fun y : ℝ => y • X (y * I)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ b
    filter_upwards [hr,eventually_gt_atTop 0] with y hy hy'
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hy',abs_of_pos (Real.exp_pos _),
      neg_mul,Real.exp_neg,point,ofReal_zero,zero_add] at hy ⊢
    apply (mul_le_mul_of_nonneg_left hy hy'.le).trans_eq
    have hn := (Real.exp_pos (c*y)).ne'
    field_simp
  refine ⟨?_,k⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (by simpa using k.norm :
    Tendsto (fun y : ℝ => ‖y • X (y*I)‖) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 1] with y hy
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < y)]
  exact le_mul_of_one_le_left (norm_nonneg _) hy
