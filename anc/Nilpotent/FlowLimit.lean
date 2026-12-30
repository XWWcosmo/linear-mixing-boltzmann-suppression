import Nilpotent.Entire

/-! Continuous dependence of finite-time evolution on the gradient matrix.
The path may end at any complex time. -/
noncomputable section
namespace Nilpotent.General
open Complex Filter Set Matrix
open scoped Topology

private lemma ode_envelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → E} (hd : ∀ r, HasDerivAt g (g' r) r)
    {K ε δ : ℝ} (hk : 0 ≤ K) (he : 0 ≤ ε) (hp : ε < δ)
    (h0 : ‖g 0‖ ≤ δ) (hb : ∀ r ∈ Icc (0:ℝ) 1, ‖g' r‖ ≤ K * ‖g r‖ + ε) :
    ‖g 1‖ ≤ δ * Real.exp ((K+1)*1) := by
  have h (r : ℝ) : HasDerivAt (fun s => δ * Real.exp ((K+1)*s))
      ((K+1)*(δ*Real.exp ((K+1)*r))) r := by
    apply ((((hasDerivAt_id' r).const_mul (K+1)).exp).const_mul δ).congr_deriv
    ring
  apply image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (f:=g) (f':=g') (a:=0) (b:=1) (fun r _ => (hd r).continuousAt.continuousWithinAt)
    (fun r _ => (hd r).hasDerivWithinAt) _ h _ (right_mem_Icc.mpr zero_le_one)
  · simpa using h0
  intro r hr hr'
  have hr0 := hr.1
  refine (hb r (Ico_subset_Icc_self hr)).trans_lt ?_
  rw [hr',add_mul K 1 (δ*_),one_mul]
  exact add_lt_add_right (hp.trans_le (le_mul_of_one_le_right (he.trans hp.le)
    (Real.one_le_exp_iff.mpr (by positivity)))) _

variable {ι : Type*} [Fintype ι] {A M G₀ : Matrix ι ι ℝ} {G : ℕ → Matrix ι ι ℝ}

private def path (f : Flow A M G₀) (x : V ι) (t : ℂ) (r : ℝ) := f.Y (↑r*t) x
private def gen (A M G : Matrix ι ι ℝ) (t : ℂ) (r : ℝ) := t • generator A M G (↑r*t)

private lemma dpath (f : Flow A M G₀) (x : V ι) (t : ℂ) (r : ℝ) :
    HasDerivAt (path f x t) (gen A M G₀ t r (path f x t r)) r := by
  have h0 : HasDerivAt ofReal 1 r := by simpa using! ofRealCLM.hasDerivAt (x:=r)
  have d := (f.ode (↑r*t) x).scomp_of_eq r (h0.mul_const t) rfl
  rw [one_mul] at d
  rw [gen,smul_apply,generator_eval]
  exact d

private lemma gen_diff (G G₀ : Matrix ι ι ℝ) (t : ℂ) (r : ℝ) :
    gen A M G t r - gen A M G₀ t r =
      (t*exp (-2*(↑r*t))) • (generator A M G 0 - generator A M G₀ 0) := by
  simp only [gen,generator,smul_add,smul_sub,add_sub_add_left_eq_sub,mul_zero,exp_zero,one_smul,
    mul_smul]

private lemma continuous_gen (A M : Matrix ι ι ℝ) :
    Continuous (fun G => generator A M G 0) := by
  apply continuous_clm_apply.mpr
  intro x
  simp only [generator_eval,rhs]
  have h : Continuous (fun G : Matrix ι ι ℝ => G.map ofReal) :=
    continuous_matrix fun i j => by simp only [Matrix.map_apply]; fun_prop
  fun_prop

private lemma difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q R : E →L[ℂ] E} {x y : E} {K P δ : ℝ}
    (hq : ‖Q‖ ≤ K) (hr : ‖Q-R‖ ≤ δ) (hy : ‖y‖ ≤ P) :
    ‖Q x - R y‖ ≤ K * ‖x-y‖ + δ*P := by
  have hn := (norm_nonneg _).trans hr
  rw [show Q x - R y = Q (x-y) + (Q-R) y by rw [map_sub,sub_apply]; abel]
  apply (norm_add_le _ _).trans
  exact add_le_add ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _)))
    (((Q-R).le_opNorm _).trans (mul_le_mul hr hy (norm_nonneg _) hn))

theorem flow_limit (f : ∀ n, Flow A M (G n)) (f₀ : Flow A M G₀)
    {x : ℕ → V ι} {x₀ : V ι} (hg : Tendsto G atTop (𝓝 G₀))
    (hx : Tendsto x atTop (𝓝 x₀)) (t : ℂ) :
    Tendsto (fun n => (f n).Y t (x n)) atTop (𝓝 (f₀.Y t x₀)) := by
  let D (n : ℕ) := ‖generator A M (G n) 0 - generator A M G₀ 0‖
  have hD : Tendsto D atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_gen A M).continuousAt.tendsto.comp hg)
  have hp : Continuous (path f₀ x₀ t) :=
    continuous_iff_continuousAt.mpr fun r => (dpath f₀ x₀ t r).continuousAt
  have hb : Continuous (gen A M G₀ t) := by unfold gen generator; fun_prop
  have he : Continuous (fun r : ℝ => t*exp (-2*(↑r*t))) := by fun_prop
  have hi := isCompact_Icc (a:=(0:ℝ)) (b:=1)
  obtain ⟨P,hP⟩ := hi.exists_bound_of_continuousOn hp.continuousOn
  obtain ⟨B,hB⟩ := hi.exists_bound_of_continuousOn hb.continuousOn
  obtain ⟨U,hU⟩ := hi.exists_bound_of_continuousOn he.continuousOn
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hposP := (norm_nonneg _).trans (hP 0 h0)
  have hposB := (norm_nonneg _).trans (hB 0 h0)
  have hposU := (norm_nonneg _).trans (hU 0 h0)
  let K := B+U
  let δ (n : ℕ) := ‖x n - x₀‖ + U*D n*P + 1/((n:ℝ)+1)
  have hδ : Tendsto (fun n => δ n * Real.exp ((K+1)*1)) atTop (𝓝 0) := by
    have h := (((tendsto_iff_norm_sub_tendsto_zero.mp hx).add ((hD.const_mul U).mul_const P)).add
      tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (Real.exp ((K+1)*1))
    simpa [δ] using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) _ hδ
  filter_upwards [hD.eventually (gt_mem_nhds zero_lt_one)] with n hn
  let y := path (f n) (x n) t
  let y₀ := path f₀ x₀ t
  have hh (r : ℝ) := (dpath (f n) (x n) t r).sub (dpath f₀ x₀ t r)
  have hdn : 0 ≤ D n := norm_nonneg _
  have hu : ‖(y-y₀) 0‖ ≤ δ n := by
    simp only [Pi.sub_apply,y,y₀,path,ofReal_zero,zero_mul,(f n).initial,f₀.initial,LinearMap.id_apply,δ]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hlt : U*D n*P < δ n := by
    unfold δ
    exact lt_add_of_le_of_pos (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
  have hbound (r : ℝ) (hr : r ∈ Icc 0 1) :
      ‖gen A M (G n) t r (y r) - gen A M G₀ t r (y₀ r)‖ ≤ K*‖(y-y₀) r‖ + U*D n*P := by
    have hdiff : ‖gen A M (G n) t r - gen A M G₀ t r‖ ≤ U*D n := by
      rw [gen_diff,norm_smul]
      exact mul_le_mul_of_nonneg_right (hU r hr) hdn
    have hk : ‖gen A M (G n) t r‖ ≤ K := by
      apply (norm_le_norm_add_norm_sub (gen A M G₀ t r) (gen A M (G n) t r)).trans
      rw [norm_sub_rev]
      exact add_le_add (hB r hr) (hdiff.trans (mul_le_of_le_one_right hposU hn.le))
    exact difference hk hdiff (hP r hr)
  have h := ode_envelope hh (add_nonneg hposB hposU) (by positivity : 0 ≤ U*D n*P) hlt hu hbound
  simpa only [Pi.sub_apply,path,ofReal_one,one_mul] using h

end Nilpotent.General
