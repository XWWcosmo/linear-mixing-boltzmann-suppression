import Nilpotent.Rays

/-! Uniform error at the positive scattering endpoint as μ approaches zero.
The limiting mass need not have a nonresonant Frobenius basis. -/
noncomputable section
namespace Nilpotent.Coalescence
open Filter Complex Frobenius Dynamics Incoming
open scoped Topology

private def sampled (ρ : ℝ) (X : ℝ → V) (x : ℝ) :=
  Incoming.F ρ (↑(-Real.log x)) (X (-Real.log x))

private theorem global_error {g g' : ℝ → Data} {p : Data} {C x : ℝ}
    (hl : Tendsto g atTop (𝓝 p)) (hC : 0 ≤ C) (hx : 1+2*C ≤ x)
    (d : ∀ z, 1 ≤ z → HasDerivAt g (g' z) z)
    (hb : ∀ z, 1 ≤ z → ‖g' z‖ ≤ C/z^2 * ‖g z‖) :
    dist p (g x) ≤ 4*C*‖g (1+2*C)‖/x := by
  have hx0 : 0 < x := by linarith
  rw [dist_comm,dist_eq_norm]
  refine le_trans (b:=C/x*(2*‖g x‖)) ?_ ?_
  · exact le_of_tendsto ((tendsto_const_nhds.sub hl).norm)
      ((eventually_ge_atTop x).mono fun _ hy => (Transport.tail_bound hC hx hy d hb).2.2)
  calc
    _ ≤ C/x*(2*(2*‖g (1+2*C)‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Transport.tail_bound hC le_rfl hx d hb).1 (by norm_num))
      (by positivity)
    _ = _ := by ring

private theorem ray_error {m ρ : ℝ} {p : Data} {Y : ℂ → V} (hY : Sol m ρ Y)
    (hl : Tendsto (fun z : ℝ => G ρ 0 Y z) atTop (𝓝 p))
    {C x : ℝ} (hc : Incoming.control m ρ 0 ≤ C) (hx : 1+2*C ≤ x) :
    dist p (G ρ 0 Y x) ≤ 4*C*‖G ρ 0 Y ↑(1+2*C)‖/x := by
  have hC := (ctrl_nn _ _ _).trans hc
  have d (z : ℝ) (hz : 1 ≤ z) :
      HasDerivAt (fun t : ℝ => G ρ 0 Y t) (Gd m ρ 0 Y z) z := by
    have u := slit (.inr (by linarith) : 0 < (0:ℝ) ∨ z ≠ 0)
    simp only [point,ofReal_zero,zero_mul,add_zero] at u
    have g := (dG hY 0 u).scomp z (hasDerivAt_id' (z:ℂ)).comp_ofReal
    rw [one_smul] at g
    exact g
  have hb (z : ℝ) (hz : 1 ≤ z) : ‖Gd m ρ 0 Y z‖ ≤ C/z^2 * ‖G ρ 0 Y z‖ := by
    have h : 0 < z := by linarith
    have u := derivative_bound m ρ 0 Y (ofReal_ne_zero.mpr h.ne') (H:=0) (by simp)
    rw [norm_real,Real.norm_eq_abs,abs_of_pos h] at u
    exact u.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (sq_nonneg _))
      (norm_nonneg _))
  exact global_error (g:=fun z : ℝ => G ρ 0 Y z) (g':=fun z : ℝ => Gd m ρ 0 Y z) hl hC hx d hb

private theorem error {m ρ : ℝ} {X : ℝ → V} {p : Data}
    (hm : 9*(1:ℝ)^2/4 < m+ρ^2) (hd : EL 1 m ρ 1 (pack X))
    (hp : Tendsto (sampled ρ X) atTop (𝓝 p))
    {C x : ℝ} (hc : Incoming.control m ρ 0 ≤ C) (hx : 1+2*C ≤ x) :
    dist p (sampled ρ X x) ≤ 4*C*‖sampled ρ X (1+2*C)‖/x := by
  obtain ⟨M⟩ := modes_exist one_pos hm 1
  obtain ⟨c,hc',_⟩ := M.complete one_pos hm hd
  let Y := wave M c
  have hC := (ctrl_nn _ _ _).trans hc
  have hx0 : 0 < x := by linarith
  have hA : 0 < 1+2*C := by linarith
  have he (z : ℝ) (hz : 0 < z) : G ρ 0 Y z = sampled ρ X z := by
    rw [pos_ray M c hz,hc']; rfl
  have hl : Tendsto (fun z : ℝ => G ρ 0 Y z) atTop (𝓝 p) :=
    hp.congr' ((eventually_gt_atTop 0).mono fun z hz => (he z hz).symm)
  rw [← he x hx0,← he _ hA]
  exact ray_error (wave_sol M c) hl hc hx

theorem scatter_limit {ρ : ℝ} {X : ℝ → ℝ → V} {p : ℝ → Data}
    (hd : ∀ μ : ℝ, 0 < μ → EL 1 (μ^2+9/4-ρ^2) ρ 1 (pack (X μ)))
    (hs : ∀ μ : ℝ, 0 < μ → Tendsto (fun x : ℝ => Incoming.F ρ (↑(-Real.log x))
      (X μ (-Real.log x))) atTop (𝓝 (p μ)))
    (he : ∀ t, ∃ a : V, Tendsto (fun μ => X μ t) (𝓝[>] 0) (𝓝 a)) :
    ∃ a : Data, Tendsto p (𝓝[>] 0) (𝓝 a) := by
  have hsample (x : ℝ) : ∃ a, Tendsto (fun μ => sampled ρ (X μ) x) (𝓝[>] 0) (𝓝 a) := by
    obtain ⟨a,ha⟩ := he (-Real.log x)
    have hc : Continuous (Incoming.F ρ (↑(-Real.log x))) := by
      unfold Incoming.F Incoming.B Incoming.v Incoming.w
      fun_prop
    exact ⟨_,hc.continuousAt.tendsto.comp ha⟩
  let C := Incoming.control (1+9/4+ρ^2) ρ 0
  have hC : 0 ≤ C := ctrl_nn _ _ _
  have hbound (μ : ℝ) (hμ : 0 < μ) (hu : μ < 1) :
      Incoming.control (μ^2+9/4-ρ^2) ρ 0 ≤ C := by
    unfold C Incoming.control cost
    have h : |μ^2+9/4-ρ^2| ≤ |1+9/4+ρ^2| := by
      rw [abs_of_pos (show 0 < 1+9/4+ρ^2 by positivity),abs_le]
      constructor <;> nlinarith
    gcongr
  obtain ⟨a,ha⟩ := hsample (1+2*C)
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩)
  intro ε hε
  have ht : ∀ᶠ x : ℝ in atTop, 4*C*(‖a‖+1)/x < ε/4 :=
    (tendsto_id.const_div_atTop _).eventually (gt_mem_nhds (by positivity))
  obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop (1+2*C)).and ht).exists
  obtain ⟨b,hb⟩ := hsample x
  have hε' : ∀ᶠ μ in 𝓝[>] (0:ℝ), dist (p μ) b < ε/2 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      ha.norm.eventually (gt_mem_nhds (show ‖a‖ < ‖a‖ + 1 by linarith)),
      Metric.tendsto_nhds.mp hb (ε/4) (by positivity)] with μ hμ hu ha' hb'
    change 0 < μ at hμ
    change μ < 1 at hu
    change ‖sampled ρ (X μ) (1+2*C)‖ < ‖a‖ + 1 at ha'
    have hm : 9*(1:ℝ)^2/4 < μ^2+9/4-ρ^2+ρ^2 := by nlinarith [sq_pos_of_pos hμ]
    have hx0 : 0 < x := by linarith
    have he' := error hm (hd μ hμ) (hs μ hμ) (hbound μ hμ hu) hx
    have ht' : dist (p μ) (sampled ρ (X μ) x) < ε/4 := by
      refine he'.trans_lt (lt_of_le_of_lt ?_ hx')
      gcongr
    linarith [dist_triangle (p μ) (sampled ρ (X μ) x) b]
  refine ⟨Metric.ball b (ε/2), hε', ?_⟩
  intro i hi j hj
  rw [Metric.mem_ball] at hi hj
  linarith [dist_triangle_right i j b]

end Nilpotent.Coalescence
