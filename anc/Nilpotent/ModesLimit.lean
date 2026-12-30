import Nilpotent.Merge

/-! # Finite limits of both clock modes in the regular and logarithmic basis -/
noncomputable section
namespace Nilpotent.Coalescence
open Complex Filter Topology Frobenius Dynamics Set

variable {r : ℝ → ℂ} {v w : ℝ → ℕ → V} {ρ x : ℝ}

theorem extends_zero : extendsAt 0 := fun _ => ⟨0,continuous_const, fun _ _ => rfl⟩
theorem step_zero (ρ : ℝ) (r : ℝ → ℂ) : Step ρ r 0 0 := by
  intro x _ n
  simp [L]

def Simple (ρ : ℝ) (r : ℝ → ℂ) (v : ℝ → ℕ → V) :=
  Allowed r ∧ extendsAt v ∧ Step ρ r v 0 ∧ ∀ x, 0 < x →
      Rec 1 (r x) (dynamics 1 (bare ρ x) ρ) (gradient 1) (v x)

theorem simple {a : ℝ → V} (hr : Allowed r) (ha : Continuous a)
    (h0 : ∀ x, 0 < x → v x 0 = a x) (hv : ∀ x, 0 < x →
      Rec 1 (r x) (dynamics 1 (bare ρ x) ρ) (gradient 1) (v x)) : Simple ρ r v := by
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

theorem mu_bare (ρ : ℝ) (hx : 0 < x) : mu 1 (bare ρ x) ρ = x := by
  simp only [mu,bare,one_pow,div_one,sub_add_cancel,add_sub_cancel_right,Real.sqrt_sq hx.le]

theorem arate (σ : ℝ) : Allowed (fun x => rate 1 (σ*x)) := by
  exact ⟨by unfold rate; fun_prop,fun x => Or.inr (Or.inr (by norm_num [rate,div_ofNat_re]))⟩

theorem rate_nz (x : ℝ) : rate 1 x ≠ 0 := by
  have h : (rate 1 x).re ≠ 0 := by norm_num [rate,div_ofNat_re]
  exact fun e => h (by rw [e];simp)

theorem heavy_simple {u : ℝ → ℝ} (hr : Allowed (fun x => rate 1 (u x)))
    (hv : ∀ x, 0 < x → ModeRec 1 (bare ρ x) ρ 1 (rate 1 (u x))
      (-ρ*1/rate 1 (u x)) 1 (v x)) : Simple ρ (fun x => rate 1 (u x)) v := by
  let z x := rate 1 (u x)
  let b x := -(ρ:ℂ)*1/z x
  have hz : Continuous z := hr.1
  have hb : Continuous b := (continuous_const (y:=-(ρ:ℂ)*1)).div hz (fun x => rate_nz _)
  refine simple (a:=fun x => ![b x,1,z x*b x,z x*1]) hr ?_
    (fun x hx => (hv x hx).1) (fun x hx => (hv x hx).2)
  apply continuous_pi
  intro i
  fin_cases i
  · exact hb
  · exact continuous_const
  · exact hz.mul hb
  · exact hz.mul continuous_const

def scaleQ (x : ℝ) : ℂ := (2*I*(x:ℂ))⁻¹
def Qpart (v w : ℝ → ℕ → V) (x : ℝ) (n : ℕ) := scaleQ x • (v x n - w x n)
def qp (ρ x : ℝ) : V := ![-ρ/(rate 1 x*rate 1 (-x)),0,0,-1]
theorem qp_cont (ρ : ℝ) : Continuous (qp ρ) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_const (y:=-(ρ:ℂ))).div (show Continuous (fun x => rate 1 x * rate 1 (-x)) by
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

theorem scaleQ_limit (t : ℝ) :
    ∃ a, Tendsto (fun x => scaleQ x * (exp (rate 1 x*t) - exp (rate 1 (-x)*t)))
      (𝓝[>] 0) (𝓝 a) := by
  refine ⟨_,((log_limit (-t)).ofReal.const_mul (exp ((-3:ℂ)/2*t))).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
  have h : rate 1 x*t = (-3:ℂ)/2*t + (x:ℂ)*(-t)*I := by simp [rate];ring
  have e : rate 1 (-x)*t = (-3:ℂ)/2*t + -((x:ℂ)*(-t))*I := by simp [rate];ring
  rw [h,e,exp_add,exp_add,exp_mul_I,exp_mul_I,cos_neg,sin_neg]
  simp only [logBranch,scaleQ,ofReal_div,ofReal_sin,ofReal_mul,ofReal_neg]
  field_simp
  ring

theorem q_limit (hv : Simple ρ (rate 1) v) (hw : Simple ρ (fun x => rate 1 (-x)) w)
    (h0 : ∀ x, 0 < x → Qpart v w x 0 = qp ρ x) (t : ℝ) :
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

variable (M : ∀ x, 0 < x → Modes 1 (bare ρ x) ρ 1)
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
  let a (x : ℝ) : V := ![bare ρ x,z*ρ,z*bare ρ x,z*(z*ρ)]
  have ca : Continuous a := by
    have b : Continuous (fun x => (bare ρ x:ℂ)) := by unfold bare; fun_prop
    apply continuous_pi
    intro i
    fin_cases i
    · exact b
    · exact continuous_const
    · exact (continuous_const (y:=z)).mul b
    · exact continuous_const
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
  rw [mu_bare ρ hx] at h
  simpa only [heavyUp,dite_eq_left hx,id_eq] using h

theorem D_simple : Simple ρ (fun x => rate 1 (-x)) (heavyDn M) := by
  apply heavy_simple (u:=fun x => -x) (by simpa using arate (-1))
  intro x hx
  have h := (M x hx).d
  rw [mu_bare ρ hx] at h
  simpa only [heavyDn,heavyUp,dite_eq_left hx] using h

theorem U_limit (t : ℝ) : ∃ a : V, Tendsto
    (fun x : ℝ => if hx : 0<x then (M x hx).U t else 0) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨_,ha⟩ := (U_simple M).limit t
  refine ⟨_,ha.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [heavyUp,dite_eq_left (show 0<x from hx),Modes.U,mu_bare ρ hx]

theorem D_limit (t : ℝ) : ∃ a : V, Tendsto
    (fun x : ℝ => if hx : 0<x then (M x hx).D t else 0) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨_,ha⟩ := (D_simple M).limit t
  refine ⟨_,ha.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [heavyDn,heavyUp,dite_eq_left (show 0<x from hx),Modes.D,mu_bare ρ hx]

theorem q_initial (hx : 0 < x) : Qpart (heavyUp M) (heavyDn M) x 0 = qp ρ x := by
  have hp := rate_nz x
  have hm := rate_nz (-x)
  have hn := ofReal_ne_zero.mpr hx.ne'
  have hr : rate 1 (-x) = rate 1 x + 2*I*x := by simp [rate]; ring
  have a := (M x hx).h.1
  have b := (M x hx).d.1
  rw [mu_bare ρ hx] at a b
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
  simp only [heavyDn,heavyUp,dite_eq_left (show 0<x from hx),Modes.U,Modes.D,mu_bare ρ hx,scaleQ]
