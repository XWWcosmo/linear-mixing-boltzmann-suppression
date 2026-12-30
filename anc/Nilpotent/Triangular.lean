import Nilpotent.Transport

/-! Appendix B.1. Pass from the horizontal comparison to the exact triangular
    selection rule by sending h to infinity *after* both endpoint limits. -/
noncomputable section
namespace Nilpotent.Triangular
open Real Filter
open scoped Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [CompleteSpace E] {C c : ℝ}

def weight (s : ι → ℝ) (h : ℝ) (p : ι → E) (i : ι) : E := exp (-(s i*h)) • p i

omit [CompleteSpace E] [Fintype ι] in
theorem weight_eq (s : ι → ℝ) (p : ι → E) (h : ℝ) (hs : ∀ i, s i ≠ c → p i = 0) :
    weight s h p = exp (-(c*h)) • p := by
  funext i
  by_cases he : s i = c
  · simp [weight, he]
  simp [weight, hs i he]

/-- A bound that retains the exponential attenuation of slow channels. -/
theorem quantitative (s : ι → ℝ) (p m : ι → E) {g : ℝ → ι → E}
    (hC : 0 ≤ C) (hs : ∀ i, s i ≠ c → p i = 0) {h : ℝ} (hh : 0 < h) (hq : π*C/h < 1)
    (hd : ∀ x, ∃ d, HasDerivAt g d x ∧ ‖d‖ ≤ C/(x^2+h^2)*‖g x‖)
    (hp : Tendsto g atTop (𝓝 (fun i => exp (-(s i*h)) • p i)))
    (hm : Tendsto g atBot (𝓝 (fun i => exp (-(s i*h)) • m i))) (i : ι) :
    ‖m i - p i‖ ≤ exp (-((c-s i)*h)) * ((π*C/h)/(1-π*C/h) * ‖p‖) := by
  choose g' hg' he using hd
  obtain ⟨u,v,hu,hv,hb⟩ := Transport.horizontal hC hh hg' he
  have hbound := (hb hq).2
  rw [tendsto_nhds_unique hu hp, tendsto_nhds_unique hv hm] at hbound
  change ‖weight s h m - weight s h p‖ ≤ _ * ‖weight s h p‖ at hbound
  have hpoint := (norm_le_pi_norm (weight s h m - weight s h p) i).trans hbound
  have heq : (weight s h m - weight s h p) i = exp (-(s i*h)) • (m i - p i) := by
    simp [weight, smul_sub]
  rw [heq, weight_eq s p h hs, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)] at hpoint
  apply le_of_mul_le_mul_left _ (exp_pos (-(s i*h)))
  rw [← mul_assoc, ← exp_add, show -(s i*h) + -((c-s i)*h) = -(c*h) by ring]
  exact hpoint.trans_eq (by ring)

theorem transfer_eventually (s : ι → ℝ) (p m : ι → E) (g : ℝ → ℝ → ι → E)
    (hC : 0 ≤ C) (hs : ∀ i, s i ≠ c → p i = 0)
    (hd : ∀ᶠ h in atTop, ∀ x, ∃ d, HasDerivAt (g h) d x ∧ ‖d‖ ≤ C/(x^2+h^2)*‖g h x‖)
    (hp : ∀ᶠ h in atTop, Tendsto (g h) atTop (𝓝 (fun i => exp (-(s i*h)) • p i)))
    (hm : ∀ᶠ h in atTop, Tendsto (g h) atBot (𝓝 (fun i => exp (-(s i*h)) • m i))) :
    ∀ i, s i ≤ c → m i = p i := by
  intro i hi
  have hlim : Tendsto (fun h : ℝ => π*C/h) atTop (𝓝 0) := tendsto_id.const_div_atTop _
  have hzero : Tendsto (fun h : ℝ => (π*C/h)/(1-π*C/h) * ‖p‖) atTop (𝓝 0) := by
    simpa using (hlim.div (hlim.const_sub 1) (by norm_num)).mul_const ‖p‖
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hzero
  filter_upwards [hd, hp, hm, eventually_gt_atTop 0, hlim.eventually (gt_mem_nhds zero_lt_one)]
      with h hder hplus hminus hh hq
  have ha : exp (-((c-s i)*h)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hi) hh.le))
  have hb : 0 < 1 - π*C/h := sub_pos.mpr hq
  exact (quantitative s p m hC hs hh hq hder hplus hminus i).trans
    (mul_le_of_le_one_left (by positivity) ha)

theorem transfer (s : ι → ℝ) (p m : ι → E) (g : ℝ → ℝ → ι → E)
    (hC : 0 ≤ C) (hs : ∀ i, s i ≠ c → p i = 0)
    (hd : ∀ h, 1 ≤ h → ∀ x, ∃ d, HasDerivAt (g h) d x ∧ ‖d‖ ≤ C/(x^2+h^2)*‖g h x‖)
    (hp : ∀ h, 1 ≤ h → Tendsto (g h) atTop (𝓝 (fun i => exp (-(s i*h)) • p i)))
    (hm : ∀ h, 1 ≤ h → Tendsto (g h) atBot (𝓝 (fun i => exp (-(s i*h)) • m i))) :
    ∀ i, s i ≤ c → m i = p i :=
  transfer_eventually s p m g hC hs ((eventually_ge_atTop 1).mono hd)
    ((eventually_ge_atTop 1).mono hp) ((eventually_ge_atTop 1).mono hm)

end Nilpotent.Triangular
