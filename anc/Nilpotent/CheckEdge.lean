import Nilpotent.ZeroClock

/-! A fixed bare mass at the repeated root. Units H = k = 1.
The parameter m is the signed dimensionless squared mass.
The auxiliary lemmas follow Merge, ModesLimit, ContinuousTail,
ContinuousCoeff, ContinuousPair and ZeroClock with a varying mixing.
The letter ρ labels the fixed bare mass in expressions of the form
`mixing ρ x`. The physical mixing in these expressions varies with x. -/
noncomputable section
namespace Nilpotent.CheckEdge
open Filter Topology Real Signals Vertical

def mixing (m x : ℝ) := √(x^2 + 9/4 - m)
@[fun_prop] theorem mixing_cont (m : ℝ) : Continuous (mixing m) := by unfold mixing; fun_prop

theorem fixed_mass {m : ℝ} (hm : m ≤ 9/4) (x : ℝ) :
    Coalescence.bare (mixing m x) x = m := by
  rw [Coalescence.bare, mixing, sq_sqrt (by nlinarith [sq_nonneg x])]
  ring

theorem power (m : ℝ) : Tendsto (fun x => R x (mixing m x)) (𝓝[>] 0)
    (𝓝 (R 0 (mixing m 0))) := by
  have h : Continuous (fun x => R x (mixing m x)) :=
    (contW.pow 2).div ((contW.comp ((mixing_cont m).add continuous_id)).mul
      (contW.comp ((mixing_cont m).sub continuous_id))) fun x =>
        (mul_pos (wpos _) (wpos _)).ne'
  exact (h.tendsto 0).mono_left nhdsWithin_le_nhds

theorem residue (m : ℝ) : Tendsto (fun x => x^2 * C x (mixing m x)) (𝓝[>] 0)
    (𝓝 (sinh (π*mixing m 0/2)^2/π)) := by
  have h : Tendsto (fun x => sinh (2*π*x)/x) (𝓝[>] 0) (𝓝 (2*π)) := by
    have hd := ((((hasDerivAt_id' (0:ℝ)).const_mul (2*π)).sinh).tendsto_slope_zero).mono_left
      (nhdsGT_le_nhdsNE _)
    simpa only [zero_add,mul_zero,sinh_zero,cosh_zero,one_mul,mul_one,sub_zero,smul_eq_mul,
      inv_mul_eq_div] using hd
  have hn : Continuous (fun x => 2*sinh (π*mixing m x/2)^2) := by fun_prop
  have hl := ((hn.tendsto 0).mono_left nhdsWithin_le_nhds).div h (by positivity)
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  have hk : 0 < sinh (2*π*x) := Real.sinh_pos_iff.mpr (by positivity)
  rw [Pi.div_apply,C]
  field_simp

theorem branch (m : ℝ) : Tendsto (fun x => x^2 * Q x (mixing m x)) (𝓝[>] 0)
    (𝓝 (sinh (π*mixing m 0/2)^2/π / R 0 (mixing m 0))) := by
  apply ((residue m).div (power m) (Rpos _ _).ne').congr
  intro x
  rw [Pi.div_apply,Q,mul_div_assoc]

theorem magnitudes (m : ℝ) :
    Tendsto (fun x => x * √(C x (mixing m x))) (𝓝[>] 0) (𝓝 (sinh (π*mixing m 0/2)/√π)) ∧
    Tendsto (fun x => x * √(Q x (mixing m x))) (𝓝[>] 0)
      (𝓝 (sinh (π*mixing m 0/2)/√π / √(R 0 (mixing m 0)))) := by
  have he : 0 ≤ mixing m 0 := sqrt_nonneg _
  have h : 0 ≤ sinh (π*mixing m 0/2) := sinh_nonneg_iff.mpr (by positivity)
  have a := (residue m).sqrt
  have b := (branch m).sqrt
  rw [sqrt_div (by positivity),sqrt_sq h] at a
  rw [sqrt_div (by positivity),sqrt_div (by positivity),sqrt_sq h] at b
  constructor
  · apply a.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [sqrt_mul (sq_nonneg _),sqrt_sq (le_of_lt hx)]
  · apply b.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [sqrt_mul (sq_nonneg _),sqrt_sq (le_of_lt hx)]
end Nilpotent.CheckEdge

namespace Nilpotent.CheckEdge
open Complex Filter Topology Frobenius Dynamics Set Coalescence
variable {r : ℝ → ℂ} {v w : ℝ → ℕ → V} {ρ x : ℝ}
theorem invL_cont {a : ℝ → V} (ρ : ℝ) (hr : Allowed r) (n : ℕ) (ha : Continuous a) :
    Continuous (fun x => invL (mixing ρ x) x (freq 1 (r x) (n+1)) (a x)) := by
  have h₀ := fun x => (sep hr x n).1
  have h₁ := fun x => (sep hr x n).2.1
  have h₂ := fun x => (sep hr x n).2.2
  have hf : Continuous (fun x => freq 1 (r x) (n+1)) := by have := hr.1; unfold freq; fun_prop
  have hd : Continuous (fun x => den x (freq 1 (r x) (n+1))) := by unfold den; fun_prop
  have c := continuous_pi_iff.mp ha
  have r₀ : Continuous (fun x : ℝ => (mixing ρ x : ℂ)) := by fun_prop
  have hf₃ := hf.add (continuous_const (y:=(3:ℂ)))
  have hp := ((c 2).add (r₀.mul (c 1))).div hf₃ h₁
  have hy := (((c 3).add (hf₃.mul (c 1))).add (r₀.mul hp)).div hd h₂
  have hv := hp.sub (r₀.mul hy)
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((c 0).add hv).div hf h₀
  · exact hy
  · exact hv
  · exact (hf.mul hy).sub (c 1)

def Step (ρ : ℝ) (r : ℝ → ℂ) (v w : ℝ → ℕ → V) :=
  ∀ x : ℝ, 0 < x → ∀ n, L (mixing ρ x) x (freq 1 (r x) (n+1)) (v x (n+1)) =
      gradient 1 (v x n) + w x (n+1)

theorem extend_step {a : ℝ → V} (hr : Allowed r) (ha : Continuous a)
    (h0 : ∀ x : ℝ, 0 < x → v x 0 = a x) (hs : Step ρ r v w)
    (hw : extendsAt w) : extendsAt v := by
  intro n
  induction n with
  | zero => exact ⟨a,ha,h0⟩
  | succ n ih =>
    obtain ⟨b,hb,eb⟩ := ih
    obtain ⟨c,hc,ec⟩ := hw (n+1)
    refine ⟨_, invL_cont ρ hr n (((gradient 1).continuous.comp hb).add hc), ?_⟩
    intro x hx
    simp only [Pi.add_apply,Function.comp_apply,← eb x hx,← ec x hx,← hs x hx]
    obtain ⟨h1,h2,h3⟩ := sep hr x n
    exact (invL_apply h1 h2 h3).symm

theorem uniform_bound (ρ : ℝ) :
    ∃ K : ℝ, ∀ x ∈ Icc (0:ℝ) 1, ‖dynamics 1 (bare (mixing ρ x) x) (mixing ρ x)‖ ≤ K := by
  have h : Continuous (fun x => dynamics 1 (bare (mixing ρ x) x) (mixing ρ x)) := by
    apply continuous_clm_apply.mpr
    intro y
    apply continuous_pi
    intro i
    fin_cases i <;> simp [dynamics, bare] <;> fun_prop
  exact isCompact_Icc.exists_bound_of_continuousOn h.continuousOn

theorem ratio_one {K : ℝ}
    (hk : ∀ x ∈ Icc (0:ℝ) 1, ‖dynamics 1 (bare (mixing ρ x) x) (mixing ρ x)‖ ≤ K) (hr : Allowed r) (hs : Step ρ r v w) (hx : 0 < x) (h1 : x ≤ 1) (n : ℕ) :
    (2*((n:ℝ)+1) - K)*‖v x (n+1)‖ ≤
      ‖gradient 1‖ * ‖v x n‖ + ‖w x (n+1)‖ := by
  have h := sub_eq_iff_eq_add'.mp (hs x hx n)
  have a := norm_add_le (dynamics 1 (bare (mixing ρ x) x) (mixing ρ x) (v x (n+1))) (gradient 1 (v x n) + w x (n+1))
  rw [← h, norm_smul] at a
  have b : 2*((n:ℝ)+1) ≤ ‖freq 1 (r x) (n+1)‖ := by
    apply le_trans _ (abs_re_le_norm _)
    apply le_trans _ (neg_le_abs _)
    rw [freq_re]
    push_cast
    rcases hr.2 x with e|e|e <;> linarith
  linarith [mul_le_mul_of_nonneg_right b (norm_nonneg (v x (n+1))),
    ((dynamics 1 (bare (mixing ρ x) x) (mixing ρ x)).le_opNorm (v x (n+1))).trans (mul_le_mul_of_nonneg_right (hk x ⟨hx.le,h1⟩) (norm_nonneg _)),norm_add_le (gradient 1 (v x n)) (w x (n+1)),
    (gradient 1).le_opNorm (v x n)]

theorem uniform_ratio {s : ℝ → ℂ}
    (hr : Allowed r) (hs : Allowed s) (hv : Step ρ r v w) (hw : Step ρ s w 0) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 < x → x ≤ 1 →
      C * (‖v x (n+1)‖ + ‖w x (n+1)‖) ≤ ‖v x n‖ + ‖w x n‖ := by
  obtain ⟨K,hk⟩ := uniform_bound ρ
  have hh : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [hh.eventually (eventually_ge_atTop
    (C*‖gradient 1‖+K+3))] with n hn
  intro x hx h1
  have ha := ratio_one hk hr hv hx h1 n
  have hb := ratio_one hk hs hw hx h1 n
  simp only [Pi.zero_apply,norm_zero,add_zero] at hb
  by_contra! bad
  have hp : 0 < ‖v x (n+1)‖ + ‖w x (n+1)‖ := by
    apply lt_of_le_of_ne (by positivity)
    intro e
    rw [← e,mul_zero] at bad
    exact (not_lt_of_ge (by positivity)) bad
  linarith [mul_le_mul_of_nonneg_right hn hp.le,
    mul_le_mul_of_nonneg_left bad.le (norm_nonneg (gradient 1)), norm_nonneg (v x (n+1))]

set_option maxHeartbeats 1200000 in
theorem series_limit {s : ℝ → ℂ}
    (hr : Allowed r) (hs : Allowed s) (hv : Step ρ r v w) (hw : Step ρ s w 0)
    (ev : extendsAt v) (ew : extendsAt w) (t : ℝ) :
    ∃ a : V, Tendsto (fun x => series 1 0 (v x) t) (𝓝[>] 0) (𝓝 a) := by
  choose f hf ef using ev
  choose g hg eg using ew
  let a (n : ℕ) (x : ℝ) := Real.exp (-2*n*t)*(‖f n x‖+‖g n x‖)
  have ha (n) : Continuous (a n) :=
    continuous_const.mul ((hf n).norm.add (hg n).norm)
  have hp (n) (x) : 0 ≤ a n x := by unfold a; positivity
  have hI : Icc (0:ℝ) 1 ∈ 𝓝[>] 0 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (show (0:ℝ)<1 by simp))] with x hx h1
    exact ⟨le_of_lt hx,h1⟩
  choose u hu eu using fun n => isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr
      (show (0:ℝ) ≤ 1 by simp)) (ha n).continuousOn
  have b : Summable (fun n => a n (u n)) := by
    apply summable_of_ratio_norm_eventually_le (r:=1/2) (by norm_num)
    filter_upwards [uniform_ratio hr hs hv hw (2*Real.exp (-2*t))] with n hn
    have e (x : ℝ) (hx : 0 < x) (h1 : x ≤ 1) : a (n+1) x ≤ 1/2*a n x := by
      unfold a
      rw [← ef (n+1) x hx,← eg (n+1) x hx,← ef n x hx,← eg n x hx,Nat.cast_add,
        Nat.cast_one, show -2*((n:ℝ)+1)*t = -2*n*t + (-2*t) by ring,Real.exp_add]
      linarith [mul_le_mul_of_nonneg_left (hn x hx h1) (Real.exp_pos (-2*n*t)).le]
    have e0 : a (n+1) 0 ≤ 1/2*a n 0 := by
      apply le_of_tendsto_of_tendsto
        (((ha (n+1)).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
        (((ha n).tendsto 0).mono_left nhdsWithin_le_nhds |>.const_mul (1/2))
      filter_upwards [self_mem_nhdsWithin,hI] with x hx h1
      exact e x hx h1.2
    rw [Real.norm_of_nonneg (hp _ _),Real.norm_of_nonneg (hp _ _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (eu n (hu (n+1))) (by norm_num : (0:ℝ) ≤ 1/2))
    rcases (hu (n+1)).1.eq_or_lt with h|h
    · rw [← h];exact e0
    · exact e _ h (hu (n+1)).2
  have ht := continuousOn_tsum
    (f:=fun n x => exp (freq 1 0 n*t) • f n x) (s:=Icc (0:ℝ) 1)
    (fun n => ((continuous_const (y:=exp (freq 1 0 n*t))).smul (hf n)).continuousOn) b (by
      intro n x hx
      apply le_trans _ (eu n hx)
      simp only [a,norm_smul,norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
        freq_re,zero_re,mul_one,zero_sub,neg_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by positivity))
  refine ⟨_, ((ht 0 (by simp)).mono_of_mem_nhdsWithin hI).tendsto.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact tsum_congr fun n => by simp only [term,ef n x hx]

theorem step_zero (ρ : ℝ) (r : ℝ → ℂ) : Step ρ r 0 0 := by
  intro x _ n
  simp [L]

def Simple (ρ : ℝ) (r : ℝ → ℂ) (v : ℝ → ℕ → V) :=
  Allowed r ∧ extendsAt v ∧ Step ρ r v 0 ∧ ∀ x, 0 < x →
      Rec 1 (r x) (dynamics 1 (bare (mixing ρ x) x) (mixing ρ x)) (gradient 1) (v x)

theorem simple {a : ℝ → V} (hr : Allowed r) (ha : Continuous a)
    (h0 : ∀ x, 0 < x → v x 0 = a x) (hv : ∀ x, 0 < x →
      Rec 1 (r x) (dynamics 1 (bare (mixing ρ x) x) (mixing ρ x)) (gradient 1) (v x)) : Simple ρ r v := by
  have hs : Step ρ r v 0 := by
    intro x hx n
    simp only [L,(hv x hx).2,add_sub_cancel_left,Pi.zero_apply,add_zero]
  exact ⟨hr,extend_step hr ha h0 hs extends_zero,hs,hv⟩

theorem Simple.limit (hv : Simple ρ r v) (t : ℝ) :
    ∃ a, Tendsto (fun x => series 1 (r x) (v x) t) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨a,ha⟩ := series_limit hv.1 hv.1 hv.2.2.1 (step_zero ρ r) hv.2.1 extends_zero t
  have h := ((hv.1.1.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).mul_const (t:ℂ)
  refine ⟨_,(h.cexp.smul ha).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (factor one_pos (hv.2.2.2 x hx) t).symm

theorem heavy_simple {u : ℝ → ℝ} (hr : Allowed (fun x => rate 1 (u x)))
    (hv : ∀ x, 0 < x → ModeRec 1 (bare (mixing ρ x) x) (mixing ρ x) 1 (rate 1 (u x))
      (- (mixing ρ x)*1/rate 1 (u x)) 1 (v x)) : Simple ρ (fun x => rate 1 (u x)) v := by
  let z x := rate 1 (u x)
  let b x := -(mixing ρ x:ℂ)*1/z x
  have hz : Continuous z := hr.1
  have hb : Continuous b := (show Continuous (fun x => -(mixing ρ x:ℂ)*1) by fun_prop).div hz (fun x => rate_nz _)
  refine simple (a:=fun x => ![b x,1,z x*b x,z x*1]) hr ?_
    (fun x hx => (hv x hx).1) (fun x hx => (hv x hx).2)
  apply continuous_pi
  intro i
  fin_cases i
  · exact hb
  · exact continuous_const
  · exact hz.mul hb
  · exact hz.mul continuous_const

theorem qp_cont (ρ : ℝ) : Continuous (fun x => qp (mixing ρ x) x) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (show Continuous (fun x => -(mixing ρ x:ℂ)) by fun_prop).div (show Continuous (fun x => rate 1 x * rate 1 (-x)) by
      unfold rate; fun_prop) (fun x => mul_ne_zero (rate_nz x) (rate_nz (-x)))
  all_goals exact continuous_const

theorem q_step (hv : Simple ρ (rate 1) v) (hw : Simple ρ (fun x => rate 1 (-x)) w) :
    Step ρ (rate 1) (Qpart v w) w := by
  intro x hx n
  have h : freq 1 (rate 1 x) (n+1) = freq 1 (rate 1 (-x)) (n+1) - 2*I*x := by
    simp [freq,rate];ring
  have he : 2*I*(x:ℂ) ≠ 0 := mul_ne_zero (by simp) (ofReal_ne_zero.mpr hx.ne')
  simp only [Qpart,L,map_smul,map_sub]
  rw [smul_comm (freq ..),smul_sub,(hv.2.2.2 x hx).2,h,sub_smul,(hw.2.2.2 x hx).2]
  conv => rhs; rhs; rw [← one_smul ℂ (w x (n+1)),← inv_mul_cancel₀ he]
  unfold scaleQ
  module

theorem q_limit (hv : Simple ρ (rate 1) v) (hw : Simple ρ (fun x => rate 1 (-x)) w)
    (h0 : ∀ x, 0 < x → Qpart v w x 0 = qp (mixing ρ x) x) (t : ℝ) :
    ∃ a, Tendsto (fun x => scaleQ x • (series 1 (rate 1 x) (v x) t -
      series 1 (rate 1 (-x)) (w x) t)) (𝓝[>] 0) (𝓝 a) := by
  have hq := q_step hv hw
  have he := extend_step hv.1 (qp_cont ρ) h0 hq hw.2.1
  obtain ⟨_,ha⟩ := series_limit hv.1 hw.1 hq hw.2.2.1 he hw.2.1 t
  obtain ⟨_,hb⟩ := series_limit hw.1 hw.1 hw.2.2.1 (step_zero _ _) hw.2.1 extends_zero t
  obtain ⟨_,hc⟩ := scaleQ_limit t
  have hd := ((hv.1.1.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).mul_const (t:ℂ)
  refine ⟨_,((hd.cexp.smul ha).add (hc.smul hb)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  have e : series 1 0 (Qpart v w x) t = scaleQ x •
      (series 1 0 (v x) t - series 1 0 (w x) t) := by
    have a := term_summable one_pos (hv.2.2.2 x hx) 0 t
    have b := term_summable one_pos (hw.2.2.2 x hx) 0 t
    unfold series
    rw [← a.tsum_sub b,← (a.sub b).tsum_const_smul]
    apply tsum_congr
    intro n
    simp only [term,Qpart,smul_sub]
    module
  rw [factor one_pos (hv.2.2.2 x hx),factor one_pos (hw.2.2.2 x hx),e]
  module

variable (M : ∀ x, 0 < x → Modes 1 (bare (mixing ρ x) x) (mixing ρ x) 1)
theorem F_limit (t : ℝ) : ∃ a : V, Tendsto
    (fun x : ℝ => if hx : 0<x then (M x hx).F t else 0) (𝓝[>] 0) (𝓝 a) := by
  let f (x : ℝ) := if hx : 0<x then (M x hx).frozen else (0 : ℕ → V)
  have h : Simple ρ 0 f := by
    refine simple (a:=fun _ => ![1,0,(0:ℂ)*1,0*0]) ⟨continuous_const,fun _ => .inl rfl⟩
      continuous_const ?_ ?_ <;> intro x hx <;> simp only [f,dite_eq_left hx]
    · exact (M x hx).f.1
    · exact (M x hx).f.2
  obtain ⟨_,ha⟩ := h.limit t
  refine ⟨_,ha.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [f,dite_eq_left (show 0<x from hx)]; rfl

theorem P_limit (t : ℝ) : ∃ a : V, Tendsto
    (fun x : ℝ => if hx : 0<x then (M x hx).P t else 0) (𝓝[>] 0) (𝓝 a) := by
  let f (x : ℝ) := if hx : 0<x then (M x hx).partner else (0 : ℕ → V)
  let z : ℂ := -3*(↑(1:ℝ) : ℂ)
  let a (x : ℝ) : V := ![bare (mixing ρ x) x,z*mixing ρ x,z*bare (mixing ρ x) x,z*(z*mixing ρ x)]
  have ca : Continuous a := by
    have b : Continuous (fun x => (bare (mixing ρ x) x:ℂ)) := by unfold bare; fun_prop
    apply continuous_pi
    intro i
    fin_cases i
    · exact b
    · exact (continuous_const (y:=z)).mul (show Continuous (fun x => (mixing ρ x:ℂ)) by fun_prop)
    · exact (continuous_const (y:=z)).mul b
    · exact (continuous_const (y:=z)).mul ((continuous_const (y:=z)).mul (show Continuous (fun x => (mixing ρ x:ℂ)) by fun_prop))
  have h : Simple ρ (fun _ => z) f := by
    refine simple ⟨continuous_const,fun _ => .inr (.inl (by simp [z]))⟩ ca ?_ ?_ <;>
      intro x hx <;> simp only [f,dite_eq_left hx]
    · exact (M x hx).p.1
    · exact (M x hx).p.2
  obtain ⟨_,ha⟩ := h.limit t
  refine ⟨_,ha.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [f,dite_eq_left (show 0<x from hx)]; rfl

def heavyUp (x : ℝ) := if hx : 0<x then (M x hx).heavy else (0 : ℕ → V)
def heavyDn (x : ℝ) := star (heavyUp M x)

theorem U_simple : Simple ρ (rate 1) (heavyUp M) := by
  apply heavy_simple (u:=id) (by simpa using arate 1)
  intro x hx
  have h := (M x hx).h
  rw [mu_bare (mixing ρ x) hx] at h
  simpa only [heavyUp,dite_eq_left hx,id_eq] using h

theorem D_simple : Simple ρ (fun x => rate 1 (-x)) (heavyDn M) := by
  apply heavy_simple (u:=fun x => -x) (by simpa using arate (-1))
  intro x hx
  have h := (M x hx).d
  rw [mu_bare (mixing ρ x) hx] at h
  simpa only [heavyDn,heavyUp,dite_eq_left hx] using h

theorem U_limit (t : ℝ) : ∃ a : V, Tendsto
    (fun x : ℝ => if hx : 0<x then (M x hx).U t else 0) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨_,ha⟩ := (U_simple M).limit t
  refine ⟨_,ha.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [heavyUp,dite_eq_left (show 0<x from hx),Modes.U,mu_bare (mixing ρ x) hx]

theorem D_limit (t : ℝ) : ∃ a : V, Tendsto
    (fun x : ℝ => if hx : 0<x then (M x hx).D t else 0) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨_,ha⟩ := (D_simple M).limit t
  refine ⟨_,ha.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [heavyDn,heavyUp,dite_eq_left (show 0<x from hx),Modes.D,mu_bare (mixing ρ x) hx]

theorem q_initial (hx : 0 < x) : Qpart (heavyUp M) (heavyDn M) x 0 = qp (mixing ρ x) x := by
  have hp := rate_nz x
  have hm := rate_nz (-x)
  have hn := ofReal_ne_zero.mpr hx.ne'
  have hr : rate 1 (-x) = rate 1 x + 2*I*x := by simp [rate]; ring
  have a := (M x hx).h.1
  have b := (M x hx).d.1
  rw [mu_bare (mixing ρ x) hx] at a b
  simp only [Qpart,heavyUp,heavyDn,dite_eq_left hx,a,b,qp,scaleQ]
  funext i
  fin_cases i <;> simp
  all_goals field_simp [I_ne_zero]; try rw [hr]
  all_goals ring_nf; simp [I_sq]

theorem Q_limit (t : ℝ) : ∃ a : V, Tendsto
    (fun x : ℝ => if hx : 0<x then (2*I*x)⁻¹ • ((M x hx).U t - (M x hx).D t) else 0)
      (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨_,ha⟩ := q_limit (U_simple M) (D_simple M) (fun _ => q_initial M) t
  refine ⟨_,ha.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [heavyDn,heavyUp,dite_eq_left (show 0<x from hx),Modes.U,Modes.D,mu_bare (mixing ρ x) hx,scaleQ]

end Nilpotent.CheckEdge

namespace Nilpotent.CheckEdge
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

set_option maxHeartbeats 450000 in
theorem scatter_limit {ρ : ℝ} {X : ℝ → ℝ → V} {p : ℝ → Data}
    (hd : ∀ μ : ℝ, 0 < μ → EL 1 (μ^2+9/4-(mixing ρ μ)^2) (mixing ρ μ) 1 (pack (X μ)))
    (hs : ∀ μ : ℝ, 0 < μ → Tendsto (fun x : ℝ => Incoming.F (mixing ρ μ) (↑(-Real.log x))
      (X μ (-Real.log x))) atTop (𝓝 (p μ)))
    (he : ∀ t, ∃ a : V, Tendsto (fun μ => X μ t) (𝓝[>] 0) (𝓝 a)) :
    ∃ a : Data, Tendsto p (𝓝[>] 0) (𝓝 a) := by
  have hsample (x : ℝ) : ∃ a, Tendsto (fun μ => sampled (mixing ρ μ) (X μ) x) (𝓝[>] 0) (𝓝 a) := by
    obtain ⟨a,ha⟩ := he (-Real.log x)
    have hc : Continuous (fun y : ℝ × V => Incoming.F (mixing ρ y.1) (↑(-Real.log x)) y.2) := by
      unfold Incoming.F Incoming.B Incoming.v Incoming.w Incoming.phase Incoming.a
      fun_prop
    have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := (hc.tendsto (0,a)).comp (hx.prodMk_nhds ha)
    refine ⟨Incoming.F (mixing ρ 0) (↑(-Real.log x)) a,?_⟩
    simpa only [Function.comp_def,sampled] using h
  have hu : Continuous (fun x : ℝ =>
      Incoming.control (x^2+9/4-(mixing ρ x)^2) (mixing ρ x) 0) := by
    unfold Incoming.control Incoming.margin cost
    fun_prop
  obtain ⟨C,hk⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn hu.continuousOn
  have hC : 0 ≤ C := (norm_nonneg _).trans (hk 0 (by simp))
  have hbound (μ : ℝ) (hμ : 0 < μ) (hu : μ < 1) :
      Incoming.control (μ^2+9/4-(mixing ρ μ)^2) (mixing ρ μ) 0 ≤ C :=
    (le_abs_self _).trans (hk μ ⟨hμ.le,hu.le⟩)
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
    change ‖sampled (mixing ρ μ) (X μ) (1+2*C)‖ < ‖a‖ + 1 at ha'
    have hm : 9*(1:ℝ)^2/4 < μ^2+9/4-(mixing ρ μ)^2+(mixing ρ μ)^2 := by nlinarith [sq_pos_of_pos hμ]
    have hx0 : 0 < x := by linarith
    have he' := error hm (hd μ hμ) (hs μ hμ) (hbound μ hμ hu) hx
    have ht' : dist (p μ) (sampled (mixing ρ μ) (X μ) x) < ε/4 := by
      refine he'.trans_lt (lt_of_le_of_lt ?_ hx')
      gcongr
    linarith [dist_triangle (p μ) (sampled (mixing ρ μ) (X μ) x) b]
  refine ⟨Metric.ball b (ε/2), hε', ?_⟩
  intro i hi j hj
  rw [Metric.mem_ball] at hi hj
  linarith [dist_triangle_right i j b]

end Nilpotent.CheckEdge

namespace Nilpotent.CheckEdge
open Filter Complex Frobenius Frobenius.Modes Dynamics Incoming
open scoped Topology

variable {ρ : ℝ} {M : ∀ x : ℝ, 0<x → Modes 1 (x^2+9/4-(mixing ρ x)^2) (mixing ρ x) 1} {c : ℝ → J → V}

private def valAt (M : ∀ x : ℝ, 0<x → Modes 1 (x^2+9/4-(mixing ρ x)^2) (mixing ρ x) 1) (d : ℝ → V)
    (x t : ℝ) := if hx : 0<x then (M x hx).combo t (d x) else 0
private def regularAt (M : ∀ x : ℝ, 0<x → Modes 1 (x^2+9/4-(mixing ρ x)^2) (mixing ρ x) 1) (d : ℝ → V) :=
  ∀ t, ∃ v : V, Tendsto (fun x => valAt M d x t) (𝓝[>] 0) (𝓝 v)

private theorem probe (hi : ∀ x (hx : 0<x) i, Asym (M x hx) (c x i) (bd i))
    {d : ℝ → V} (hd : regularAt M d) (i : J) :
    ∃ b : ℂ, Tendsto (fun x => W 1 (mixing ρ x) 0 (valAt M d x 0) (valAt M (fun z => c z i) x 0))
      (𝓝[>] 0) (𝓝 b) := by
  have hs (x : ℝ) : ∃ p, ∀ hx : 0 < x, Asym (M x hx) (d x) p := by
    by_cases h : 0<x
    · obtain ⟨p,hp⟩ := real_limits (M x h) (d x)
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun ht => (h ht).elim⟩
  choose p hp using hs
  have hsol (x : ℝ) (hx : 0<x) : EL 1 (x^2+9/4-(mixing ρ x)^2) (mixing ρ x) 1 (pack (valAt M d x)) := by
    rw [show valAt M d x = fun t => (M x hx).combo t (d x) by funext t; simp [valAt,hx]]
    exact (M x hx).combo_sol one_pos _
  have ht (x : ℝ) (hx : 0<x) : Tendsto (fun y : ℝ => Incoming.F (mixing ρ x) (↑(-Real.log y))
      (valAt M d x (-Real.log y))) atTop (𝓝 (p x)) := by
    simp only [valAt,hx,↓reduceDIte]
    exact hp x hx
  obtain ⟨b,hb⟩ := scatter_limit hsol ht hd
  have hl := (current_cont.tendsto (b,bd i)).comp (hb.prodMk_nhds tendsto_const_nhds)
  refine ⟨_, hl.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0<x at hx
  simp only [valAt,hx,↓reduceDIte]
  exact (scatter_flux (hp x hx) (hi x hx i) 0).symm

private def f0 (_ : ℝ) : V := ![1,0,0,0]
private def f1 (_ : ℝ) : V := ![0,1,0,0]
private def f2 (_ : ℝ) : V := ![0,0,1,0]
private def f3 (_ : ℝ) : V := ![0,0,0,1]
private def fq (x : ℝ) : V := ![0,0,(2*I*x)⁻¹,-(2*I*x)⁻¹]

private theorem clk (hi : ∀ x (hx : 0<x) i, Asym (M x hx) (c x i) (bd i))
    (hp : regularAt M f1) (i : J) :
    ∃ a : ℂ, Tendsto (fun x => c x i 0) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨b,hb⟩ := probe hi hp i
  have hc : Tendsto (fun x => charge 1 (x^2+9/4-(mixing ρ x)^2) (mixing ρ x)) (𝓝[>] 0)
      (𝓝 (charge 1 (0^2+9/4-(mixing ρ 0)^2) (mixing ρ 0))) :=
    (show Continuous (fun x => charge 1 (x^2+9/4-(mixing ρ x)^2) (mixing ρ x)) by unfold charge; fun_prop).continuousWithinAt
  have hne : charge 1 (0^2+9/4-(mixing ρ 0)^2) (mixing ρ 0) ≠ 0 := by
    norm_num [charge]
  refine ⟨_, (hb.div hc hne).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0<x at hx
  have hm : 9*(1:ℝ)^2/4 < x^2+9/4-(mixing ρ x)^2+(mixing ρ x)^2 := by nlinarith [sq_pos_of_pos hx]
  have he : valAt M f1 x 0 = (M x hx).P 0 := by simp [valAt,hx,f1,combo]
  simp only [Pi.div_apply]
  rw [he,valAt,dite_eq_left hx,(M x hx).W_combo,W_same,(M x hx).PF one_pos,
    (M x hx).PU one_pos,(M x hx).PD one_pos]
  simp [charge_ne one_pos hm]

private def response (M : ∀ x : ℝ, 0<x → Modes 1 (x^2+9/4-(mixing ρ x)^2) (mixing ρ x) 1)
    (d : ℝ → V) (c : ℝ → J → V) (i : J) (x : ℝ) : ℂ :=
  W 1 (mixing ρ x) 0 (valAt M d x 0) (valAt M (fun z => c z i) x 0) -
  c x i 0 * W 1 (mixing ρ x) 0 (valAt M d x 0) (valAt M f0 x 0)

set_option maxHeartbeats 450000 in
private theorem Wlimit {f g : ℝ → V} {u v : V}
    (hu : Tendsto f (𝓝[>] 0) (𝓝 u)) (hv : Tendsto g (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun x => W 1 (mixing ρ x) 0 (f x) (g x)) (𝓝[>] 0) (𝓝 (W 1 (mixing ρ 0) 0 u v)) := by
  have hc : Continuous (fun p : ℝ × V × V => W 1 (mixing ρ p.1) 0 p.2.1 p.2.2) := by
    unfold W ω
    fun_prop
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [Function.comp_def] using
    (hc.tendsto (0,u,v)).comp (hx.prodMk_nhds (hu.prodMk_nhds hv))

private theorem resp (hi : ∀ x (hx : 0<x) i, Asym (M x hx) (c x i) (bd i))
    (hf : regularAt M f0) {d : ℝ → V} (hd : regularAt M d) {i : J} {a : ℂ}
    (ha : Tendsto (fun x => c x i 0) (𝓝[>] 0) (𝓝 a)) :
    ∃ b : ℂ, Tendsto (response M d c i) (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨b,hb⟩ := probe hi hd i
  obtain ⟨u,hu⟩ := hd 0
  obtain ⟨v,hv⟩ := hf 0
  have hW := Wlimit (ρ:=ρ) hu hv
  exact ⟨b-a*W 1 (mixing ρ 0) 0 u v,hb.sub (ha.mul hW)⟩

private theorem proc {x : ℝ} (hx : 0 < x) (i : J) :
    response M f2 c i x = 2*I*x*c x i 3 ∧
    response M f3 c i x = -(2*I*x)*c x i 2 ∧
    response M fq c i x = c x i 2 + c x i 3 := by
  let R := M x hx
  have hμ : mu 1 (x^2+9/4-(mixing ρ x)^2) (mixing ρ x) = x := by
    simp [mu,Real.sqrt_sq hx.le]
  have h0 : valAt M f0 x 0 = R.F 0 := by simp [valAt,hx,f0,combo,R]
  have h2 : valAt M f2 x 0 = R.U 0 := by simp [valAt,hx,f2,combo,R]
  have h3 : valAt M f3 x 0 = R.D 0 := by simp [valAt,hx,f3,combo,R]
  have hq : valAt M fq x 0 = (2*I*x)⁻¹ • (R.U 0 - R.D 0) := by
    simp [valAt,hx,fq,combo,R,sub_eq_add_neg]
  have h1 : response M f2 c i x = 2*I*x*c x i 3 := by
    rw [response,h2,h0,valAt,dite_eq_left hx,R.W_combo,W_same,R.UD one_pos,hμ,ofReal_one,
      W_swap 1 (mixing ρ x) 0 (R.U 0) (R.P 0),R.PU one_pos]
    ring
  have h4 : response M f3 c i x = -(2*I*x)*c x i 2 := by
    rw [response,h3,h0,valAt,dite_eq_left hx,R.W_combo,W_same,
      W_swap 1 (mixing ρ x) 0 (R.D 0) (R.U 0),R.UD one_pos,hμ,ofReal_one,
      W_swap 1 (mixing ρ x) 0 (R.D 0) (R.P 0),R.PD one_pos]
    ring
  refine ⟨h1,h4,?_⟩
  have h5 (z : V) : W 1 (mixing ρ x) 0 ((2*I*x)⁻¹ • (R.U 0 - R.D 0)) z =
      (2*I*x)⁻¹ * (W 1 (mixing ρ x) 0 (R.U 0) z - W 1 (mixing ρ x) 0 (R.D 0) z) := by
    simp [W,ω];ring
  have h6 : response M fq c i x = (2*I*x)⁻¹ * (response M f2 c i x - response M f3 c i x) := by
    simp only [response,h2,h3,hq,h5];ring
  rw [h6,h1,h4]
  have hn := ofReal_ne_zero.mpr hx.ne'
  field_simp [I_ne_zero]
  ring

theorem coeff_limit (hi : ∀ x (hx : 0<x) i, Asym (M x hx) (c x i) (bd i))
    (hF : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).F t else 0) (𝓝[>] 0) (𝓝 a))
    (hP : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).P t else 0) (𝓝[>] 0) (𝓝 a))
    (hU : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).U t else 0) (𝓝[>] 0) (𝓝 a))
    (hD : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).D t else 0) (𝓝[>] 0) (𝓝 a))
    (hQ : ∀ t, ∃ a : V, Tendsto
      (fun x : ℝ => if hx : 0<x then (2*I*x)⁻¹ • ((M x hx).U t - (M x hx).D t) else 0)
      (𝓝[>] 0) (𝓝 a)) (i : J) :
    ∃ a b d : ℂ, Tendsto (fun x => c x i 0) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun x => c x i 2 + c x i 3) (𝓝[>] 0) (𝓝 b) ∧
      Tendsto (fun x : ℝ => I*x*(c x i 3 - c x i 2)) (𝓝[>] 0) (𝓝 d) := by
  have hf : regularAt M f0 := by simpa [regularAt,valAt,f0,combo] using hF
  have hp : regularAt M f1 := by simpa [regularAt,valAt,f1,combo] using hP
  have hu : regularAt M f2 := by simpa [regularAt,valAt,f2,combo] using hU
  have hd : regularAt M f3 := by simpa [regularAt,valAt,f3,combo] using hD
  have hq : regularAt M fq := by simpa [regularAt,valAt,fq,combo,sub_eq_add_neg] using hQ
  obtain ⟨a,ha⟩ := clk hi hp i
  obtain ⟨b,hb⟩ := resp hi hf hq ha
  obtain ⟨u,hu'⟩ := resp hi hf hu ha
  obtain ⟨d,hd'⟩ := resp hi hf hd ha
  refine ⟨a,b,(u+d)/2,ha, hb.congr' ?_, ((hu'.add hd').div_const 2).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (proc hx i).2.2
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [(proc (M:=M) (c:=c) hx i).1,(proc (M:=M) (c:=c) hx i).2.1]
  ring

end Nilpotent.CheckEdge

namespace Nilpotent.CheckEdge
open Coalescence
open Filter Complex Frobenius Frobenius.Modes Dynamics Incoming Reflection
open scoped Topology ComplexConjugate Real

variable {ρ : ℝ} {M : ∀ x : ℝ, 0<x → Modes 1 (x^2+9/4-(mixing ρ x)^2) (mixing ρ x) 1} {c : ℝ → J → V}

private theorem exact_data
    (hi : ∀ x (hx : 0<x) i, Asym (M x hx) (c x i) (bd i)) (x : ℝ) (hx : 0 < x) :
    mass (row (c x) 0) = Signals.R x (mixing ρ x) ∧
    conj (coef (c x) 2) = coef (c x) 3 ∧ ‖coef (c x) 2‖^2 = Signals.Q x (mixing ρ x) := by
  have hm : 9*(1:ℝ)^2/4 < x^2+9/4-(mixing ρ x)^2+(mixing ρ x)^2 := by nlinarith [sq_pos_of_pos hx]
  have hμ : mu 1 (x^2+9/4-(mixing ρ x)^2) (mixing ρ x) = x := by simp [mu,Real.sqrt_sq hx.le]
  have hp := Paper.exact_power (M x hx) (c x) hm (Real.sqrt_nonneg _) (hi x hx)
  rw [hμ] at hp
  obtain ⟨ha,hb⟩ := incoming_pair (M x hx) (c x) (hi x hx) 0
  refine ⟨hp, ?_, ?_⟩
  · unfold coef
    rw [map_div₀,(M x hx).mixed (c x) hm ha hb,conj_ofReal,star_def,starRingEnd_self_apply]
  have hc := ((M x hx).readout (c x) hm (Real.sqrt_nonneg _) (hi x hx)).2.2
  rw [hp,hμ] at hc
  exact (eq_div_iff (Signals.Rpos _ _).ne').mpr hc

private theorem norm_log {a : ℝ → ℂ} {p b : ℂ}
    (hp : Tendsto (fun μ => constCoeff (a μ)) (𝓝[>] 0) (𝓝 p))
    (hb : Tendsto (fun μ => logCoeff μ (a μ)) (𝓝[>] 0) (𝓝 b))
    (hq : ∀ μ, 0 < μ → ‖a μ‖^2 = Signals.Q μ (mixing ρ μ)) :
    ‖b‖ = 2 * Real.sinh (π*mixing ρ 0/2) / Real.sqrt π / Real.sqrt (Signals.R 0 (mixing ρ 0)) := by
  have hρ : 0 ≤ mixing ρ 0 := Real.sqrt_nonneg _
  have hz : Tendsto (fun μ : ℝ => (μ:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).ofReal
  have ht := (((hz.const_mul I).mul hp).sub hb).norm.pow 2
  rw [mul_zero,zero_mul,zero_sub,norm_neg] at ht
  have hl := (branch ρ).const_mul 4
  have hc : ‖b‖^2 = 4 * (Real.sinh (π*mixing ρ 0/2)^2 / π / Signals.R 0 (mixing ρ 0)) := by
    refine tendsto_nhds_unique ht (hl.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    change 4 * (x^2 * Signals.Q x (mixing ρ x)) =
      ‖I * x * constCoeff (a x) - logCoeff x (a x)‖^2
    rw [show I * x * constCoeff (a x) - logCoeff x (a x) = 2 * I * x * a x by
          unfold constCoeff logCoeff; ring, norm_mul,norm_mul,norm_mul,norm_I,norm_ofNat,
      norm_real,Real.norm_eq_abs,abs_of_pos hx,mul_pow,hq x hx]
    ring
  have hR := Signals.Rpos 0 (mixing ρ 0)
  have hs : 0 ≤ Real.sinh (π*mixing ρ 0/2) := Real.sinh_nonneg_iff.mpr (by positivity)
  rw [← Real.sqrt_sq (norm_nonneg b),hc,Real.sqrt_mul (by norm_num),
    Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),Real.sqrt_sq hs,
    show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  ring

theorem physical_pair_limit (hi : ∀ x (hx : 0<x) i, Asym (M x hx) (c x i) (bd i))
    (hF : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).F t else 0) (𝓝[>] 0) (𝓝 a))
    (hP : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).P t else 0) (𝓝[>] 0) (𝓝 a))
    (hU : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).U t else 0) (𝓝[>] 0) (𝓝 a))
    (hD : ∀ t, ∃ a : V, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).D t else 0) (𝓝[>] 0) (𝓝 a))
    (hQ : ∀ t, ∃ a : V, Tendsto
      (fun x : ℝ => if hx : 0<x then (2*I*x)⁻¹ • ((M x hx).U t - (M x hx).D t) else 0)
      (𝓝[>] 0) (𝓝 a))    : ∃ p b : ℂ, Tendsto (fun x => constCoeff (coef (c x) 2)) (𝓝[>] 0) (𝓝 p) ∧
      Tendsto (fun x => logCoeff x (coef (c x) 2)) (𝓝[>] 0) (𝓝 b) ∧
      ‖b‖ = 2 * Real.sinh (π*mixing ρ 0/2) / Real.sqrt π / Real.sqrt (Signals.R 0 (mixing ρ 0)) ∧
      ∀ t : ℝ, Tendsto (fun x => pair x t (coef (c x) 2)) (𝓝[>] 0)
        (𝓝 ((Real.exp (-3*t/2):ℂ)*(p+b*↑(-t)))) := by
  obtain ⟨a,u,v,ha,hu,hv⟩ := coeff_limit hi hF hP hU hD hQ 0
  obtain ⟨e,w,z,he,hw,hz⟩ := coeff_limit hi hF hP hU hD hQ 1
  have hr := (power ρ).ofReal
  have hn := ofReal_ne_zero.mpr (Signals.Rpos 0 (mixing ρ 0)).ne'
  let p := (a*conj u + e*conj w) / ↑(Signals.R 0 (mixing ρ 0))
  let b := -(a*conj v + e*conj z) / ↑(Signals.R 0 (mixing ρ 0))
  have hp : Tendsto (fun x => constCoeff (coef (c x) 2)) (𝓝[>] 0) (𝓝 p) := by
    apply (((ha.mul hu.star).add (he.mul hw.star)).div hr hn).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hm,hc,_⟩ := exact_data hi x hx
    rw [constCoeff,hc]
    simp only [Pi.div_apply,coef,hm,star_def,
      innerRow_sum,Fin.sum_univ_two,row,map_add]
    ring
  have hb : Tendsto (fun x => logCoeff x (coef (c x) 2)) (𝓝[>] 0) (𝓝 b) := by
    apply (((ha.mul hv.star).add (he.mul hz.star)).neg.div hr hn).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨hm,hc,_⟩ := exact_data hi x hx
    rw [logCoeff,hc]
    simp only [Pi.div_apply,coef,hm,
      star_def,innerRow_sum,Fin.sum_univ_two,row,map_mul,map_sub,conj_I,conj_ofReal]
    ring
  exact ⟨p,b,hp,hb,norm_log hp hb (fun x hx => (exact_data hi x hx).2.2),
    pair_limit hp hb⟩

end Nilpotent.CheckEdge

namespace Nilpotent.CheckEdge
open Complex Filter Topology Frobenius Frobenius.Modes Dynamics Incoming Set Coalescence
open scoped ComplexConjugate Real
variable {ρ : ℝ}
theorem full_limit {M : ∀ x, 0 < x → Modes 1 (bare (mixing ρ x) x) (mixing ρ x) 1} {c : ℝ → J → V} {p b : ℂ}
    (hp : Tendsto (fun x => constCoeff (coef (c x) 2)) (𝓝[>] 0) (𝓝 p))
    (hb : Tendsto (fun x => logCoeff x (coef (c x) 2)) (𝓝[>] 0) (𝓝 b)) (t : ℝ) :
    ∃ a : ℂ, Tendsto (fun x : ℝ => if hx : 0<x then (M x hx).oscillatory (c x) t else 0)
      (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨_,hu⟩ := U_limit M t
  obtain ⟨_,hd⟩ := D_limit M t
  obtain ⟨_,hq⟩ := Q_limit M t
  have hu' := (tendsto_pi_nhds.mp hu) 1
  have hd' := (tendsto_pi_nhds.mp hd) 1
  have hq' := (tendsto_pi_nhds.mp hq) 1
  refine ⟨_, ((hp.mul ((hu'.add hd').div_const 2)).add (hb.mul hq')).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  have hn := ofReal_ne_zero.mpr hx.ne'
  simp only [dite_eq_left hx,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,oscillatory,
    ← (M x hx).starU t,Pi.star_apply,star_def,constCoeff,logCoeff]
  field_simp [I_ne_zero]
  ring

/-- The coefficient is measured by the quarter-period readout at each
positive frequency. Its two leading powers have the stated finite limit.
The full, untruncated heavy contribution has a finite pointwise limit too. -/
theorem merged (m : ℝ) (hmass : m ≤ 9/4) :
    (∀ x, bare (mixing m x) x = m) ∧
    ∃ (M : ∀ x, 0 < x → Modes 1 (bare (mixing m x) x) (mixing m x) 1) (c : ℝ → J → V) (p b : ℂ),
      (∀ x (hx : 0 < x) i, Asym (M x hx) (c x i) (bd i)) ∧
      (∀ x (hx : 0 < x), Tendsto (sample x ((M x hx).mixedSignal (c x))) atTop
        (𝓝 (coef (c x) 2))) ∧
      Tendsto (fun x => constCoeff (coef (c x) 2)) (𝓝[>] 0) (𝓝 p) ∧
      Tendsto (fun x => logCoeff x (coef (c x) 2)) (𝓝[>] 0) (𝓝 b) ∧
      ‖b‖ = 2 * Real.sinh (π*mixing m 0/2) / Real.sqrt π / Real.sqrt (Signals.R 0 (mixing m 0)) ∧
      (∀ t : ℝ, Tendsto (fun x => (sinusoid x t (coef (c x) 2):ℂ)) (𝓝[>] 0)
        (𝓝 ((Real.exp (-3*t/2):ℂ)*(p+b*↑(-t))))) ∧
      ∀ t : ℝ, ∃ a : ℂ, Tendsto
        (fun x : ℝ => if hx : 0<x then (M x hx).oscillatory (c x) t else 0)
        (𝓝[>] 0) (𝓝 a) := by
  refine ⟨fixed_mass hmass,?_⟩
  have hm (x : ℝ) (hx : 0 < x) : 9*(1:ℝ)^2/4 < bare (mixing m x) x+(mixing m x)^2 := by
    unfold bare
    nlinarith [sq_pos_of_pos hx]
  let M (x : ℝ) (hx : 0 < x) := Classical.choice (modes_exist one_pos (hm x hx) 1)
  choose d hd using fun (x : ℝ) (hx : 0 < x) (i : J) =>
    (exists_unique (M x hx) (hm x hx) (bd i)).exists
  let c (x : ℝ) := if hx : 0 < x then d x hx else (0 : J → V)
  have hi (x : ℝ) (hx : 0 < x) (i : J) : Asym (M x hx) (c x i) (bd i) := by
    simp only [c,dite_eq_left hx]
    exact hd x hx i
  obtain ⟨p,b,hp,hb,hn,hl⟩ := physical_pair_limit (M:=M) hi (F_limit M) (P_limit M)
    (U_limit M) (D_limit M) (Q_limit M)
  refine ⟨M,c,p,b,hi,?_,hp,hb,hn,?_,full_limit hp hb⟩
  · intro x hx
    have h := ((M x hx).readout (c x) (hm x hx) (Real.sqrt_nonneg _) (hi x hx)).1
    rwa [mu_bare (mixing m x) hx] at h
  intro t
  exact (hl t).congr (fun x => pair_sinusoid x t (coef (c x) 2))
end Nilpotent.CheckEdge

