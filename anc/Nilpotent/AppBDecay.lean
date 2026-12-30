import Nilpotent.SplitLimit

/-! Signed waves and the decaying subspace on the positive imaginary axis.
The first-order pair consists of the rescaled field and its covariant
derivative. The canonical pairing on this pair is constant. -/
noncomputable section
namespace Nilpotent.AppB
open Complex General Channels Filter Matrix Nilpotent.Normal Incoming
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M G : Matrix ι ι ℝ} (v : Vacuum A M G)
    (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)

include ha hm hg in
theorem decay_iff_span (x : V ι) :
    (Tendsto (fun y : ℝ => v.f.q x (y*I)) atTop (𝓝 0) ∧
     Tendsto (fun y : ℝ => v.f.r x (y*I)) atTop (𝓝 0)) ↔
    ∃ c : ι → ℂ, x = ∑ i, c i • v.u i := by
  constructor
  · rintro ⟨hq,hr⟩
    obtain ⟨s,t⟩ := v.symplectic ha hm hg
    apply lagrangian _ s t
    intro i
    have hc : Continuous (fun p : V ι × V ι => W p.1 p.2) := by
      simp only [W,dotProduct]; fun_prop
    obtain ⟨a,b⟩ := v.fall i 1
    rw [one_smul] at a b
    have ht := (hc.tendsto _).comp ((a.prodMk_nhds b).prodMk_nhds (hq.prodMk_nhds hr))
    simp only [Function.comp_def,v.f.qr_pair ha hm hg, show W ((0,0) : V ι) (0,0) = 0 by simp [W]] at ht
    simpa using (tendsto_nhds_unique tendsto_const_nhds ht)
  rintro ⟨c,rfl⟩
  have q := tendsto_finsetSum Finset.univ (fun i _ => (v.fall i (c i)).1)
  have r := tendsto_finsetSum Finset.univ (fun i _ => (v.fall i (c i)).2)
  constructor
  · simpa only [Flow.q,map_sum,Prod.fst_sum,Finset.smul_sum,Finset.sum_const_zero] using q
  simpa only [Flow.r,map_sum,Prod.fst_sum,Prod.snd_sum,Finset.smul_sum,
    Finset.sum_sub_distrib,smul_sub,Finset.sum_const_zero] using r

section
variable {d ν : ι → ℝ} {B C : Matrix ι ι ℂ} {X : ℂ → ι → ℂ} {p : ι → ℂ} {c : ℝ}
    (he : Estimate d ν B C X) (hp : asym d ν B X p)

include he hp in
theorem negative_growth (hc : c < 0) (hs : ∀ i, d i ≠ c → p i = 0) (hn : p ≠ 0) :
    Tendsto (fun y : ℝ => ‖X (y*I)‖) atTop atTop := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  change p j ≠ 0 at hj
  let a := Real.exp (-ν j * Real.pi/2) * ‖p j‖
  have ha : 0 < a/2 := half_pos (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hj))
  have hl := (axis_component (relative he hp hs) j).norm
  rw [norm_zero] at hl
  have he' : Tendsto (fun y : ℝ => Real.exp (-c*y)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (neg_pos.mpr hc))
  apply tendsto_atTop_mono' atTop _ (he'.atTop_mul_const ha)
  filter_upwards [hl.eventually (gt_mem_nhds ha)] with y hy
  have hb := (norm_sub_norm_le (oscillation (ν j) y * p j)
    ((Real.exp (c*y) • X (y*I)) j))
  rw [norm_sub_rev,norm_mul,osc_norm] at hb
  have hle : a/2 ≤ ‖(Real.exp (c*y) • X (y*I)) j‖ := by
    change a - _ ≤ _ at hb
    linarith
  have h := hle.trans (norm_le_pi_norm _ j)
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at h
  rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h

/- Left real endpoint in the phase convention on the upper half-plane.
No restrictions on the logarithmic phases ν are needed. -/
include he in
theorem left_limit : ∃ m, Tendsto (fun x : ℝ => Y d ν B 0 X x) atBot (𝓝 m) := by
  let g := fun t : ℝ => Y d ν B 0 X ↑(-(t + radius d B))
  have h (t : ℝ) (ht : 1 ≤ t) :
      HasDerivAt g (deriv g t) t ∧ ‖deriv g t‖ ≤ control d ν B C 0 / t^2 * ‖g t‖ := by
    have ha := radius_ge_one d B
    have hk : 0 < t+radius d B := by linarith
    have hn : ‖(↑(-(t+radius d B)) : ℂ)‖ = t+radius d B := by
      rw [norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hk]
    have hs : -I*(↑(-(t+radius d B)):ℂ) ∈ slitPlane := by simp [mem_slitPlane_iff]; linarith
    obtain ⟨w,dw,hw⟩ := he 0 hs (by rw [hn]; linarith) (H:=0) (by simp)
    have e : HasDerivAt g (-w) t := by
      simpa only [g,ofReal_neg,ofReal_one,neg_smul,one_smul] using!
        dw.scomp_of_eq t (((hasDerivAt_id' t).add_const (radius d B)).neg.ofReal_comp) rfl
    rw [e.deriv,norm_neg]
    rw [hn] at hw
    refine ⟨e,hw.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have : 0 < t := by linarith
    exact div_le_div_of_nonneg_left (control_nonneg _ _ _ _ _) (by positivity) (by gcongr; linarith)
  obtain ⟨m,hm,_⟩ := Transport.tail_limit (control_nonneg d ν B C 0)
    (fun t ht => (h t ht).1) (fun t ht => (h t ht).2)
  refine ⟨m,?_⟩
  simpa [g,Function.comp_def] using hm.comp (tendsto_atTop_add_const_right (atBot : Filter ℝ)
    (-radius d B) tendsto_neg_atBot_atTop)

include he in
theorem left_upward {m : ι → ℂ} (hm : Tendsto (fun t : ℝ => Y d ν B 0 X t) atBot (𝓝 m))
    {h : ℝ} (hh : 0 < h) :
    Tendsto (fun x => Y d ν B h X (point x h)) atBot (𝓝 (Triangular.weight d h m)) := by
  have v : Tendsto (fun x => Y d ν B 0 X (point x h)) atBot (𝓝 m) := by
    apply Transport.vertical_eventually (G:=fun x y => Y d ν B 0 X (point x y))
      (control_nonneg d ν B C h) hh _ (.inr rfl)
    · simpa [point] using hm
    filter_upwards [eventually_le_atBot (-radius d B)] with x hx
    have nx : x < 0 := by linarith [radius_ge_one d B]
    intro y hy
    have hr : radius d B ≤ ‖point x y‖ := by
      have h1 : |x| ≤ ‖point x y‖ := by simpa [point] using abs_re_le_norm (point x y)
      rw [abs_of_neg nx] at h1
      linarith
    obtain ⟨a,ha,da⟩ := he 0 (slit (.inr nx.ne)) hr (H:=h) (by simp [point,abs_of_nonneg hy.1,hy.2])
    have q : HasDerivAt (point x) I y := by
      unfold point; simpa only [one_mul] using ((hasDerivAt_id' (y:ℂ)).mul_const I).comp_ofReal.const_add (x:ℂ)
    refine ⟨_,ha.scomp y q,?_⟩
    rw [norm_smul,norm_I,one_mul]
    rw [pnorm] at da
    exact da.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (control_nonneg _ _ _ _ _)
      (sq_pos_of_ne_zero nx.ne) (le_add_of_nonneg_right (sq_nonneg _))) (norm_nonneg _))
  rw [tendsto_pi_nhds]
  intro j
  apply ((tendsto_pi_nhds.mp v j).const_smul (Real.exp (-(d j*h)))).congr
  intro x
  simp [Y,Complex.real_smul]

include he hp in
theorem connection (hs : ∀ i, d i ≠ c → p i = 0) :
    ∃ m : ι → ℂ, Tendsto (fun t : ℝ => Y d ν B 0 X t) atBot (𝓝 m) ∧
    (∀ i, d i ≤ c → m i = p i) ∧
    ∀ h : ℝ, radius d B ≤ h → Real.pi * control d ν B C 0 / h < 1 →
      ∀ i, ‖m i - p i‖ ≤ Real.exp (-((c - d i)*h)) *
        ((Real.pi * control d ν B C 0 / h) / (1 - Real.pi * control d ν B C 0 / h) * ‖p‖) := by
  obtain ⟨m,hm⟩ := left_limit he
  have hr (h : ℝ) (hh : radius d B ≤ h) : 0 < h :=
    lt_of_lt_of_le one_pos ((radius_ge_one _ _).trans hh)
  refine ⟨m,hm,?_,fun h hh hq i => Triangular.quantitative d p m
    (control_nonneg d ν B C 0) hs (hr h hh) hq (horizontal_deriv he hh)
    (upward he hp (hr h hh)) (left_upward he hm (hr h hh)) i⟩
  exact Triangular.transfer_eventually d p m (fun h x => Y d ν B h X (point x h))
    (control_nonneg d ν B C 0) hs
    ((eventually_ge_atTop (radius d B)).mono (fun _ hh => horizontal_deriv he hh))
    ((eventually_gt_atTop 0).mono (fun _ hh => upward he hp hh))
    ((eventually_gt_atTop 0).mono (fun _ hh => left_upward he hm hh))

end

include ha hm hg in
include ha hm hg in
theorem negative_wave (i : ι) :
    ∃ x : V ι,
      asym (signed v.d) (v.ν ∘ idx) (B v.d v.U) (fun z => X v.f v.d v.L z x)
        (Pi.single (Sum.inr i) 1) ∧
      Tendsto (fun y : ℝ => ‖X v.f v.d v.L (y*I) x‖) atTop atTop := by
  let p : ι ⊕ ι → ℂ := Pi.single (Sum.inr i) 1
  have hn : p ≠ 0 := by
    intro h
    have h' := congrFun h (Sum.inr i)
    simp [p] at h'
  have hs : ∀ j, signed v.d j ≠ -v.d i → p j = 0 := by
    intro j hj
    exact Pi.single_eq_of_ne (show j ≠ Sum.inr i by intro e; subst j; exact hj rfl) _
  have ht := Nilpotent.Normal.exists_unique (X v.f v.d v.L) (size (ι:=ι))
    (same_block v.hd v.hu) (system v.f v.hd v.hl v.hG v.hA)
    (injective v.f ha hm hg v.hd v.hl) p
  obtain ⟨x,hx⟩ := ht.exists
  have he := Channels.estimate v.f v.hd v.hl v.hG v.hA v.hu (x:=x)
  have hgrow := negative_growth (ι:=ι ⊕ ι) (X:=fun z => X v.f v.d v.L z x)
    (d:=signed v.d) (ν:=v.ν ∘ idx) (B:=B v.d v.U) (C:=C v.d (potential M v.L))
    (p:=p) (c:=-v.d i) he hx (neg_lt_zero.mpr (v.hd i)) hs hn
  exact ⟨x,hx,hgrow⟩

end Nilpotent.AppB
