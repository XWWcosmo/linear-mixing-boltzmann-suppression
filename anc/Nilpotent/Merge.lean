import Nilpotent.Coalescence

/-! # Uniform control of the late-time series through the repeated root
The difference of normalized heavy solutions is divided by the root gap
before summation. This yields an inhomogeneous recurrence without a small
denominator at zero frequency.
-/
noncomputable section
namespace Nilpotent.Coalescence
open Complex Filter Topology Frobenius Dynamics Set

def bare (ρ x : ℝ) := x^2 + 9/4 - ρ^2
def L (ρ x : ℝ) (z : ℂ) (v : V) := z • v - dynamics 1 (bare ρ x) ρ v
def den (x : ℝ) (z : ℂ) := z^2+3*z+(x:ℂ)^2+9/4
def invL (ρ x : ℝ) (z : ℂ) (a : V) : V :=
  let p := (a 2+ρ*a 1)/(z+3)
  let y := (a 3+(z+3)*a 1+ρ*p)/den x z
  let v := p-ρ*y
  ![(a 0+v)/z,y,v,z*y-a 1]

def Allowed (r : ℝ → ℂ) := Continuous r ∧ ∀ x, (r x).re = 0 ∨ (r x).re = -3 ∨ (r x).re = -3/2
variable {r : ℝ → ℂ} {v w : ℝ → ℕ → V} {ρ x : ℝ} {z : ℂ}

theorem sep (hr : Allowed r) (x : ℝ) (n : ℕ) :
    freq 1 (r x) (n+1) ≠ 0 ∧ freq 1 (r x) (n+1) + 3 ≠ 0 ∧
      den x (freq 1 (r x) (n+1)) ≠ 0 := by
  let z := freq 1 (r x) (n+1)
  have h : z.re ≠ 0 ∧ z.re ≠ -3 ∧ z.re ≠ -3/2 := by
    unfold z; rw [freq_re]
    cases n with
    | zero => norm_num; rcases hr.2 x with h|h|h <;> constructor <;> try constructor
              all_goals linarith
    | succ n =>
      push_cast
      have e : (r x).re ≤ 0 := by rcases hr.2 x with h|h|h <;> linarith
      have := Nat.cast_nonneg (α:=ℝ) n
      exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨fun he => h.1 (by rw [show z=0 from he];simp), ?_, ?_⟩
  · intro he
    exact h.2.1 (by rw [show z = -3 from eq_neg_iff_add_eq_zero.mpr he];simp)
  · have e : den x z = (z-rate 1 x)*(z-rate 1 (-x)) := by
      simp only [den,rate,ofReal_one,ofReal_neg]
      linear_combination (x:ℂ)^2*I_sq
    change den x z ≠ 0
    rw [e]
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> intro eq <;>
      exact h.2.2 (by rw [eq];norm_num [rate,div_ofNat_re])

theorem invL_apply {a : V} (hz : z ≠ 0) (hp : z+3 ≠ 0) (hd : den x z ≠ 0) :
    invL ρ x z (L ρ x z a) = a := by
  let v := L ρ x z a
  have p : (v 2 + ρ*v 1) / (z+3) = a 2 + ρ*a 1 := by
    rw [div_eq_iff hp]
    simp only [v,L,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; simp [dynamics];ring
  have y : (v 3 + (z+3)*v 1+ρ*(a 2+ρ*a 1))/den x z = a 1 := by
    rw [div_eq_iff hd]
    simp only [v,L,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; simp [dynamics,den,bare];ring
  change invL ρ x z v = a
  simp only [invL,p,y,add_sub_cancel_right]
  funext i
  fin_cases i <;> simp only [v,L,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> simp [dynamics,hz]

theorem invL_cont {a : ℝ → V} (ρ : ℝ) (hr : Allowed r) (n : ℕ) (ha : Continuous a) :
    Continuous (fun x => invL ρ x (freq 1 (r x) (n+1)) (a x)) := by
  have h₀ := fun x => (sep hr x n).1
  have h₁ := fun x => (sep hr x n).2.1
  have h₂ := fun x => (sep hr x n).2.2
  have hf : Continuous (fun x => freq 1 (r x) (n+1)) := by have := hr.1; unfold freq; fun_prop
  have hd : Continuous (fun x => den x (freq 1 (r x) (n+1))) := by unfold den; fun_prop
  have c := continuous_pi_iff.mp ha
  have r₀ : Continuous (fun x : ℝ => (ρ : ℂ)) := continuous_const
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

def extendsAt (v : ℝ → ℕ → V) :=
  ∀ n, ∃ a : ℝ → V, Continuous a ∧ ∀ x : ℝ, 0 < x → v x n = a x

def Step (ρ : ℝ) (r : ℝ → ℂ) (v w : ℝ → ℕ → V) :=
  ∀ x : ℝ, 0 < x → ∀ n, L ρ x (freq 1 (r x) (n+1)) (v x (n+1)) =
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

theorem A_bound (ρ : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (a : V) :
    ‖dynamics 1 (bare ρ x) ρ a‖ ≤ (‖dynamics 1 (bare ρ 0) ρ‖+1)*‖a‖ := by
  let b : V := ![0,0,0,-(x:ℂ)^2*a 1]
  have e : dynamics 1 (bare ρ x) ρ a = dynamics 1 (bare ρ 0) ρ a + b := by
    funext i
    fin_cases i <;> simp [dynamics,bare,b] ; ring
  have h : ‖b‖ ≤ ‖a‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr
    intro i
    fin_cases i <;> simp [b,norm_pow,abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans
      (norm_le_pi_norm a 1)
  rw [e,add_mul,one_mul]
  exact (norm_add_le _ _).trans (add_le_add ((dynamics 1 (bare ρ 0) ρ).le_opNorm a) h)

theorem ratio_one (hr : Allowed r) (hs : Step ρ r v w) (hx : 0 < x) (h1 : x ≤ 1) (n : ℕ) :
    (2*((n:ℝ)+1) - (‖dynamics 1 (bare ρ 0) ρ‖+1))*‖v x (n+1)‖ ≤
      ‖gradient 1‖ * ‖v x n‖ + ‖w x (n+1)‖ := by
  have h := sub_eq_iff_eq_add'.mp (hs x hx n)
  have a := norm_add_le (dynamics 1 (bare ρ x) ρ (v x (n+1))) (gradient 1 (v x n) + w x (n+1))
  rw [← h, norm_smul] at a
  have b : 2*((n:ℝ)+1) ≤ ‖freq 1 (r x) (n+1)‖ := by
    apply le_trans _ (abs_re_le_norm _)
    apply le_trans _ (neg_le_abs _)
    rw [freq_re]
    push_cast
    rcases hr.2 x with e|e|e <;> linarith
  linarith [mul_le_mul_of_nonneg_right b (norm_nonneg (v x (n+1))),
    A_bound ρ ⟨hx.le,h1⟩ (v x (n+1)),norm_add_le (gradient 1 (v x n)) (w x (n+1)),
    (gradient 1).le_opNorm (v x n)]

theorem uniform_ratio {s : ℝ → ℂ}
    (hr : Allowed r) (hs : Allowed s) (hv : Step ρ r v w) (hw : Step ρ s w 0) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, 0 < x → x ≤ 1 →
      C * (‖v x (n+1)‖ + ‖w x (n+1)‖) ≤ ‖v x n‖ + ‖w x n‖ := by
  have hh : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [hh.eventually (eventually_ge_atTop
    (C*‖gradient 1‖+‖dynamics 1 (bare ρ 0) ρ‖+3))] with n hn
  intro x hx h1
  have ha := ratio_one hr hv hx h1 n
  have hb := ratio_one hs hw hx h1 n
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
