import Nilpotent.AxisExpand

/-! Triangularity and the exact equal-speed block from imaginary-axis asymptotics. -/
noncomputable section
namespace Nilpotent.Channels
open Complex Matrix Filter
open scoped ComplexConjugate Topology

private def osc (a y : ℝ) := exp (I*a*↑(Real.log y))
private lemma osc_norm (a y : ℝ) : ‖osc a y‖ = 1 := by
  unfold osc
  generalize Real.log y = z
  simp [norm_exp]

private lemma pair_phase (a b : ℂ) (ω : ℝ)
    (h : Tendsto (fun y : ℝ => a-b*osc ω y) atTop (𝓝 0)) :
    a=b ∧ (b ≠ 0 → ω = 0) := by
  by_cases hw : ω = 0
  · subst ω
    have hu : Tendsto (fun _ : ℝ => a-b) atTop (𝓝 0) := by simpa [osc] using h
    exact ⟨sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hu),fun _ => rfl⟩
  let s := Real.exp (Real.pi/ω)
  have hs : 0 < s := Real.exp_pos _
  have he (y : ℝ) (hy : 0 < y) : osc ω (s*y) = -osc ω y := by
    unfold osc
    rw [Real.log_mul hs.ne' hy.ne',show Real.log s = Real.pi/ω by exact Real.log_exp _,
      ofReal_add, mul_add,show I*ω*↑(Real.pi/ω:ℝ) = (Real.pi:ℂ)*I by push_cast;field_simp [ofReal_ne_zero.mpr hw],
      exp_add, exp_pi_mul_I,neg_one_mul]
  have g := h.add (h.comp (tendsto_id.const_mul_atTop hs))
  rw [zero_add] at g
  have ha : a+a=0 := by
    apply tendsto_nhds_unique (l:=atTop) (f:=fun _ : ℝ => a+a) tendsto_const_nhds
    apply g.congr'
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply,id_eq, he y hy]
    ring
  have ha' : a = 0 := by linear_combination ha/2
  subst a
  have hb : Tendsto (fun _ : ℝ => ‖b‖) atTop (𝓝 0) := by
    simpa [norm_mul,osc_norm] using h.norm
  have hb' := norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hb)
  exact ⟨hb'.symm,fun h' => (h' hb').elim⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d ν : ι → ℝ)

private def magnitude (i : ι) : ℝ := Real.exp (-ν i*Real.pi/2)/Real.sqrt (2*d i)

omit [Fintype ι] [DecidableEq ι] in
private lemma decompose (i : ι) (y : ℝ) :
    leading d ν i y = ↑(magnitude d ν i) * osc (ν i) y := by
  rw [leading,magnitude,ofReal_div,osc]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem leading_norm (hd : ∀ i, 0 < d i) (i : ι) (y : ℝ) :
    ‖leading d ν i y‖ = Real.exp (-ν i*Real.pi/2)/Real.sqrt (2*d i) := by
  rw [decompose,norm_mul,osc_norm,mul_one,norm_real,Real.norm_eq_abs,magnitude,abs_of_pos]
  have := hd i
  positivity

omit [Fintype ι] [DecidableEq ι] in
private lemma pair_leading (hd : ∀ i, 0 < d i) (i j : ι) (a b : ℂ) (he : d j = d i)
    (h : Tendsto (fun y => a * leading d ν i y - b * conj (leading d ν j y)) atTop (𝓝 0)) :
    b = ↑(Real.exp (-Real.pi * ν i)) * a ∧ (b ≠ 0 → ν j = -ν i) := by
  have hv : Tendsto (fun y => a * ↑(magnitude d ν i) -
      b * ↑(magnitude d ν j) * osc (-(ν j + ν i)) y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply (tendsto_zero_iff_norm_tendsto_zero.mp h).congr
    intro y
    rw [← one_mul ‖a * _ - b * conj _‖, ← osc_norm (-(ν i)) y, ← norm_mul]
    congr 1
    rw [decompose,decompose,map_mul,conj_ofReal]
    have e : osc (-(ν i)) y * osc (ν i) y = 1 := by
      rw [osc,osc,← exp_add, show I*↑(-ν i)*↑(Real.log y) + I*ν i*↑(Real.log y) = 0 by
        rw [ofReal_neg]; ring,exp_zero]
    have e' : osc (-(ν i)) y * conj (osc (ν j) y) = osc (-(ν j + ν i)) y := by
      unfold osc
      rw [← exp_conj, ← exp_add]
      congr 1
      simp
      ring
    linear_combination (a * ↑(magnitude d ν i))*e - (b * ↑(magnitude d ν j))*e'
  obtain ⟨e,k⟩ := pair_phase _ _ _ hv
  have hn (r : ι) : (↑(magnitude d ν r):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by
    have := hd r; unfold magnitude; positivity)
  have hs : b ≠ 0 → ν j = -ν i := fun hb => by
    have := k (mul_ne_zero hb (hn j))
    linarith
  refine ⟨?_,hs⟩
  by_cases hb : b=0
  · rw [hb, zero_mul] at e
    rw [hb,(mul_eq_zero.mp e).resolve_right (hn i),mul_zero]
  have t : magnitude d ν i = Real.exp (-Real.pi * ν i) * magnitude d ν j := by
    rw [magnitude,magnitude,he,hs hb,← mul_div_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [t,ofReal_mul] at e
  apply mul_right_cancel₀ (hn j)
  rw [← e]
  ring

variable (L S : Matrix ι ι ℂ) (q : ι → ℝ → ι → ℂ)
    (hd : ∀ i, 0 < d i) (hl : Lᴴ * L = 1)
    (ha : ∀ i, Tendsto (fun y : ℝ => Real.exp (d i*y) • (L *ᵥ q i y) -
      Pi.single i (leading d ν i y)) atTop (𝓝 0))
    (hs : ∀ i y, 0 < y → q i y = ∑ j, S j i • star (q j y))

private def term (i : ι) (c y : ℝ) := if d i = c then leading d ν i y else 0

include hd ha in
private lemma rescale (i : ι) {c : ℝ} (hc : c ≤ d i) :
    Tendsto (fun y : ℝ => Real.exp (c*y) • (L *ᵥ q i y) -
      Pi.single i (term d ν i c y)) atTop (𝓝 0) := by
  rcases hc.eq_or_lt with rfl | hlt
  · simpa [term] using ha i
  have hv := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (sub_pos.mpr hlt))
  have h := hv.smul (ha i)
  rw [smul_zero] at h
  have hu : Tendsto (fun y : ℝ => Real.exp (-((d i-c)*y)) •
      (Pi.single i (leading d ν i y) : ι → ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Function.comp_def,id_eq,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
      Pi.norm_single,leading_norm d ν hd,zero_mul] using
      hv.mul_const (Real.exp (-ν i*Real.pi/2)/Real.sqrt (2*d i))
  have hp := h.add hu
  rw [add_zero] at hp
  apply hp.congr
  intro y
  simp only [Function.comp_apply,id_eq,smul_sub,sub_add_cancel,smul_smul,
    ← Real.exp_add,show -((d i-c)*y)+d i*y = c*y by ring]
  simp [term,hlt.ne']

private def Z := L.map star * Lᴴ

include hd ha hl in
private lemma left_limit (i : ι) {c : ℝ} (hc : c ≤ d i) (j : ι) :
    Tendsto (fun y : ℝ => (Real.exp (c*y) • (L.map star *ᵥ q i y)) j -
      Z L j i * term d ν i c y) atTop (𝓝 0) := by
  have u := ((Normal.op (Z L)).continuous.tendsto 0).comp (rescale d ν L q hd ha i hc)
  rw [map_zero] at u
  apply (tendsto_pi_nhds.mp u j).congr
  intro y
  simp only [Function.comp_apply, Normal.op_apply,mulVec_sub,mulVec_smul,mulVec_mulVec,
    show Z L * L = L.map star by rw [Z,Matrix.mul_assoc,hl,Matrix.mul_one],
    Pi.sub_apply]
  simp [mulVec,dotProduct,Pi.single_apply]

include hd ha hs in
private lemma right_limit (i : ι) {c : ℝ} (hc : ∀ k, S k i ≠ 0 → c ≤ d k) (j : ι) :
    Tendsto (fun y : ℝ => (Real.exp (c*y) • (L.map star *ᵥ q i y)) j -
      S j i * conj (term d ν j c y)) atTop (𝓝 0) := by
  have h (k : ι) : Tendsto (fun y : ℝ => S k i • star (Real.exp (c*y) • (L *ᵥ q k y) -
      Pi.single k (term d ν k c y))) atTop (𝓝 0) := by
    by_cases he : S k i = 0
    · simp [he]
    simpa only [star_zero,smul_zero] using (rescale d ν L q hd ha k (hc k he)).star.const_smul (S k i)
  have hu := tendsto_finsetSum Finset.univ (fun k _ => h k)
  rw [Finset.sum_const_zero] at hu
  apply (tendsto_pi_nhds.mp hu j).congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [hs i y hy,mulVec_sum,Finset.smul_sum]
  have hc' (k : ι) : star (L *ᵥ q k y) = L.map star *ᵥ star (q k y) := by
    rw [star_mulVec,← mulVec_transpose,conjTranspose_transpose]
  simp only [star_sub,star_smul,star_trivial,hc',smul_sub,Finset.sum_sub_distrib,
    Pi.sub_apply,mulVec_smul,smul_comm (S _ _) (Real.exp _)]
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

include hd ha hl hs in
private lemma match_axis (i : ι) {c : ℝ} (hi : c ≤ d i) (hc : ∀ k, S k i ≠ 0 → c ≤ d k)
    (j : ι) : Tendsto (fun y : ℝ => Z L j i * term d ν i c y - S j i * conj (term d ν j c y))
      atTop (𝓝 0) := by
  have h := (right_limit d ν L S q hd ha hs i hc j).sub (left_limit d ν L q hd hl ha i hi j)
  rw [sub_zero] at h
  apply h.congr
  intro y
  ring

include hd ha hl hs in
private theorem slow_zero (i j : ι) (hji : d j < d i) : S j i = 0 := by
  by_contra h
  classical
  let s := Finset.univ.filter (fun k => S k i ≠ 0)
  obtain ⟨k,hk,hmin⟩ := s.exists_min_image d ⟨j,by simp [s,h]⟩
  have hki : d k < d i := lt_of_le_of_lt (hmin j (by simp [s,h])) hji
  have he : S k i ≠ 0 := (Finset.mem_filter.mp hk).2
  have hlim := match_axis d ν L S q hd hl ha hs i hki.le
    (fun j hj => hmin j (by simp [s,hj])) k
  have hn : Tendsto (fun _ : ℝ => ‖S k i‖ *
      (Real.exp (-ν k*Real.pi/2)/Real.sqrt (2*d k))) atTop (𝓝 0) := by
    simpa [term,hki.ne',norm_mul,leading_norm d ν hd] using hlim.norm
  have hu := tendsto_nhds_unique tendsto_const_nhds hn
  have := hd k
  exact (ne_of_gt (by positivity)) hu

include hd ha hl hs in
theorem triangular_axis (i j : ι) :
    (d j < d i → S j i = 0) ∧
    (d j = d i → S j i = ↑(Real.exp (-Real.pi * ν i)) * (L.map star * Lᴴ) j i ∧
      (S j i ≠ 0 → ν j = -ν i)) := by
  have h := slow_zero d ν L S q hd hl ha hs i
  refine ⟨h j,fun he => ?_⟩
  have ht := match_axis d ν L S q hd hl ha hs i le_rfl
    (fun k hk => le_of_not_gt (fun hki => hk (h k hki))) j
  apply pair_leading d ν hd _ _ _ _ he
  simpa [term,he,Z] using ht

end Nilpotent.Channels
