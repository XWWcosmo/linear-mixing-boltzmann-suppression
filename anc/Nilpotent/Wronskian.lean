import Nilpotent.Axis

/-! # Late end of the imaginary-axis Wronskian
The potentially divergent clock momentum is handled to two orders in the
gradient expansion. The leading momentum of each heavy wave cancels.
-/
noncomputable section
namespace Nilpotent.Legendre
open Complex Frobenius Dynamics Filter Topology Set
open Incoming (τ Z Zτ τder)
open scoped Real

def zeta (s : ℝ) := Real.exp (-s)
def ζ (s : ℝ) : ℂ := ↑(zeta s)
def path (s : ℝ) : ℂ := τ (ζ s * I)
def shifted (v : ℕ → V) (n : ℕ) := v (n+1)
def tail (v : ℕ → V) (s : ℝ) := cseries 0 (shifted v) (path s)

theorem ζ_ne (s : ℝ) : ζ s ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
theorem ζ_lim : Tendsto ζ atTop (𝓝 0) := by
  exact ofReal_zero ▸ (show Tendsto ζ atTop (𝓝 (↑(0:ℝ):ℂ)) from Real.tendsto_exp_neg_atTop_nhds_zero.ofReal)

theorem path_eq (s : ℝ) : path s = ↑s - π/2*I := by
  rw [path,τ,show -I*(ζ s * I) = ζ s by linear_combination -ζ s * I_sq,
    ζ,zeta,← ofReal_log (Real.exp_pos _).le, Real.log_exp, ofReal_neg,neg_neg]

theorem path_Z (s : ℝ) : exp (-2*path s) = -(ζ s)^2 := by
  rw [show -2*path s = -path s + -path s by ring,exp_add,← sq,← Z,path,
    Zτ (mul_ne_zero (ζ_ne s) I_ne_zero),mul_pow,I_sq]; ring

variable {m ρ : ℝ} {v : ℕ → V} {r : ℂ} {A B : Op}

theorem leading_tail (hv : Rec 1 r A B v) : Tendsto (tail v) atTop (𝓝 (v 1)) := by
  have sv : Summable v := by simpa [term] using term_summable one_pos hv 0 0
  have hs := (summable_nat_add_iff 1).mpr sv.norm
  have ht := (summable_nat_add_iff 2).mpr sv.norm
  have e (s : ℝ) (n : ℕ) : ‖cterm 0 (shifted v) n (path s)‖ =
      Real.exp (-2*n*s)*‖v (n+1)‖ := by
    rw [cterm,norm_smul,norm_exp,path_eq]
    simp [freq,shifted]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun s : ℝ => Real.exp (-2*s) * ∑' n : ℕ, ‖v (n+2)‖) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def,id_eq] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (show (-2:ℝ) < 0 by norm_num) tendsto_id)).mul_const
        (∑' n : ℕ, ‖v (n+2)‖)
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [eventually_ge_atTop 0] with s hs'
  have hb : Summable (fun n => cterm 0 (shifted v) n (path s)) := by
    apply Summable.of_norm_bounded hs
    intro n
    rw [e]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (by nlinarith [show 0 ≤ (n:ℝ)*s by positivity]))
  unfold tail cseries
  rw [hb.tsum_eq_zero_add, show cterm 0 (shifted v) 0 (path s) = v 1 by simp [cterm,freq,shifted],
    add_sub_cancel_left,← ht.tsum_mul_left]
  have hn := (summable_nat_add_iff 1).mpr hb.norm
  apply (norm_tsum_le_tsum_norm hn).trans
  apply Summable.tsum_le_tsum _ hn (ht.mul_left _)
  intro n
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp,Nat.cast_add,Nat.cast_one]
  nlinarith [show 0 ≤ (n:ℝ)*s by positivity]

theorem cseries_split (hv : Rec 1 r A B v) (s : ℝ) :
    cseries r v (path s) = exp (r*path s) • (v 0 - (ζ s)^2 • tail v s) := by
  have h : Summable (fun n => cterm 0 (shifted v) n (path s)) := by
    have e := (summable_nat_add_iff 1).mpr (cterm_summable hv (path s))
    apply (e.const_smul (exp (-(r-2)*path s))).congr
    intro n
    unfold cterm shifted
    rw [← mul_smul,← exp_add]
    congr 2
    unfold freq;push_cast;ring
  rw [cseries,(cterm_summable hv (path s)).tsum_eq_zero_add,tail,cseries,
    sub_eq_add_neg,← neg_smul,smul_add]
  rw [show cterm r v 0 (path s) = exp (r*path s) • v 0 by simp [cterm,freq]]
  congr 1
  rw [← h.tsum_const_smul,← (h.const_smul _).tsum_const_smul]
  apply tsum_congr
  intro n
  unfold cterm shifted
  rw [← path_Z,← mul_smul,← mul_smul,← exp_add,← exp_add]
  congr 2
  unfold freq;push_cast;ring

def Behavior (ρ : ℝ) (f : ℝ → V) (a : ℂ) :=
  Tendsto (fun s => f s 0) atTop (𝓝 a) ∧
  Tendsto (fun s => f s 1/ζ s) atTop (𝓝 0) ∧
  Tendsto (fun s => f s 3/ζ s) atTop (𝓝 0) ∧
  Tendsto (fun s => (f s 2 + ρ*f s 1)/ζ s^2) atTop (𝓝 a)

theorem Behavior.add {f g : ℝ → V} {a b : ℂ} (hf : Behavior ρ f a) (hg : Behavior ρ g b) :
    Behavior ρ (fun s => f s + g s) (a+b) := by
  obtain ⟨h,j,k,l⟩ := hf
  obtain ⟨p,q,u,v⟩ := hg
  refine ⟨h.add p,?_,?_,?_⟩
  · simpa only [zero_add,Pi.add_apply,add_div] using j.add q
  · simpa only [zero_add,Pi.add_apply,add_div] using k.add u
  · apply (l.add v).congr
    intro s; simp only [Pi.add_apply]; ring

theorem Behavior.mul {f : ℝ → V} {a : ℂ} (hf : Behavior ρ f a) (x : ℂ) :
    Behavior ρ (fun s => x • f s) (x*a) := by
  obtain ⟨h,j,k,l⟩ := hf
  refine ⟨h.const_mul x,?_,?_,?_⟩
  · simpa only [mul_zero,Pi.smul_apply,smul_eq_mul,mul_div_assoc] using j.const_mul x
  · simpa only [mul_zero,Pi.smul_apply,smul_eq_mul,mul_div_assoc] using k.const_mul x
  · apply (l.const_mul x).congr
    intro s; simp only [Pi.smul_apply,smul_eq_mul]; ring

theorem rate_decay (b : ℕ) (h : r.re < -(b:ℝ)) :
    Tendsto (fun s => exp (r*path s) / ζ s^b) atTop (𝓝 0) := by
  have hu := exp_zero (z:=r+b) (by simp;linarith)
  have hc := hu.mul_const (exp (-r*(π/2*I)))
  rw [zero_mul] at hc
  apply hc.congr
  intro s
  rw [path_eq,ζ,zeta,ofReal_exp,← exp_nat_mul,← exp_sub,← exp_add]
  push_cast
  congr 1
  ring

theorem coef_lim (hv : Rec 1 r A B v) (i : Fin 4) :
    Tendsto (fun s => v 0 i - (ζ s)^2 * tail v s i) atTop (𝓝 (v 0 i)) := by
  simpa using (((ζ_lim.pow 2).mul (tendsto_pi_nhds.mp (leading_tail hv) i)).const_sub (v 0 i))

theorem fast (hv : Rec 1 r A B v) (hr : r.re < -1) (i : Fin 4) :
    Tendsto (fun s => cseries r v (path s) i / ζ s) atTop (𝓝 0) := by
  have h := (rate_decay (r:=r) 1 (by simpa using hr)).mul (coef_lim hv i)
  rw [zero_mul] at h
  apply h.congr
  intro s
  rw [cseries_split hv]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,pow_one]
  ring

theorem fast_zero (hv : Rec 1 r A B v) (hr : r.re < -1) :
    Tendsto (fun s => cseries r v (path s) 0) atTop (𝓝 0) := by
  have h := (fast hv hr 0).mul ζ_lim
  rw [zero_mul] at h
  exact h.congr fun s => div_mul_cancel₀ _ (ζ_ne s)

theorem heavy_behavior {u : ℝ}
    (hv : ModeRec 1 m ρ 1 (rate 1 u) (-ρ*1/rate 1 u) 1 v) :
    Behavior ρ (fun s => cseries (rate 1 u) v (path s)) 0 := by
  have hr : (rate 1 u).re < -1 := by norm_num [rate,div_ofNat_re]
  refine ⟨fast_zero hv.2 hr, fast hv.2 hr 1, fast hv.2 hr 3, ?_⟩
  have e : v 0 2 + ρ*v 0 1 = 0 := by
    have hn := rate_ne one_pos u
    rw [hv.1]
    simp only [Matrix.cons_val,mul_one]
    field_simp;ring
  have t := tendsto_pi_nhds.mp (leading_tail hv.2)
  have a := rate_decay (r:=rate 1 u) 0 (by norm_num;linarith)
  have h := a.mul ((t 2).add ((t 1).const_mul (ρ:ℂ))).neg
  rw [zero_mul] at h
  apply h.congr
  intro s
  have hn := ζ_ne s
  dsimp only; rw [cseries_split hv.2]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,pow_zero,div_one]
  field_simp
  linear_combination -e

variable (M : Modes 1 m ρ 1) (c : V)
theorem partner_behavior : Behavior ρ (fun s => cseries (-3*1) M.partner (path s)) 0 := by
  have hv := M.p.2
  rw [ofReal_one] at hv
  have hr : (-3*1:ℂ).re < -1 := by norm_num
  refine ⟨fast_zero hv hr, fast hv hr 1, fast hv hr 3, ?_⟩
  have h := (rate_decay (r:=-3*1) 2 (by norm_num)).mul
    ((coef_lim hv 2).add ((coef_lim hv 1).const_mul (ρ:ℂ)))
  rw [zero_mul] at h
  apply h.congr
  intro s
  dsimp only; rw [cseries_split hv]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

theorem frozen_behavior : Behavior ρ (fun s => cseries 0 M.frozen (path s)) 1 := by
  have e : M.frozen 1 2 + ρ*M.frozen 1 1 = -1 := by
    have a := congrFun (M.f.2.2 0) 1
    have b := congrFun (M.f.2.2 0) 2
    norm_num [freq,dynamics,gradient,M.f.1] at a b
    linear_combination b + (ρ:ℂ)*a
  have h := tendsto_pi_nhds.mp (leading_tail M.f.2)
  have a (i : Fin 4) (hi : M.frozen 0 i = 0) :
      Tendsto (fun s => cseries 0 M.frozen (path s) i / ζ s) atTop (𝓝 0) := by
    have b := ζ_lim.mul (h i).neg
    rw [zero_mul] at b
    apply b.congr
    intro s
    have hn := ζ_ne s
    rw [cseries_split M.f.2]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,hi,zero_mul,Complex.exp_zero,one_mul]
    field_simp;ring
  refine ⟨?_, a 1 (by simp [M.f.1]),a 3 (by simp [M.f.1]),?_⟩
  · have b := coef_lim M.f.2 0
    simp only [show M.frozen 0 0 = 1 by simp [M.f.1]] at b
    apply b.congr
    intro s
    dsimp only; rw [cseries_split M.f.2]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,M.f.1,Matrix.cons_val,zero_mul,Complex.exp_zero,one_mul]
  · have b := ((h 2).add ((h 1).const_mul (ρ:ℂ))).neg
    rw [e,neg_neg] at b
    apply b.congr
    intro s
    have hn := ζ_ne s
    dsimp only; rw [cseries_split M.f.2]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,M.f.1,Matrix.cons_val,zero_mul,Complex.exp_zero,one_mul]
    field_simp
    ring

theorem axis_behavior : Behavior ρ (fun s => axis M c (zeta s)) (c 0) := by
  have h := ((((frozen_behavior M).mul (c 0)).add ((partner_behavior M).mul (c 1))).add
    ((heavy_behavior M.h).mul (c 2))).add ((heavy_behavior M.d).mul (c 3))
  rw [mul_one (c 0),mul_zero (c 1),mul_zero (c 2),mul_zero (c 3),add_zero,add_zero,add_zero] at h
  exact h

theorem zero_slope {g : ℝ → ℝ} {a : ℝ} (hg : HasDerivAt g a 0) (hz : g 0 = 0) :
    Tendsto (fun s => (g (zeta s):ℂ)/ζ s) atTop (𝓝 (a:ℂ)) := by
  have h : Tendsto zeta atTop (𝓝[≠] 0) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero,
      Eventually.of_forall (fun _ => (Real.exp_pos _).ne')⟩
  apply (hg.tendsto_slope_zero.comp h).ofReal.congr
  intro s
  simp [ζ,hz,div_eq_mul_inv,mul_comm]

theorem pair_form {q : ℝ} (f : Sol q ρ) (y : ℝ) (a : V) :
    pair f y a = ↑(f.Ap y) * X ρ y a - (f.A y/y : ℂ) * (X ρ y a - a 0) -
      I * (↑(f.Bp y) * (-I*(a 1/y)) - (f.B y/y : ℂ)*(I*(a 3/y) - (-I*(a 1/y)))) := by
  rw [pair,Xp,Yp,Y_eq,div_mul_eq_div_div,div_I]
  ring

variable (f : Sol (m+ρ^2-2) ρ)
theorem pair_late (hq : 0 < m+ρ^2-2) (hρ : 0 < ρ) :
    Tendsto (fun s => pair f (zeta s) (axis M c (zeta s))) atTop (𝓝 (f.Ap 0*c 0)) := by
  obtain ⟨hw,hv⟩ := f.regular hq hρ
  have ha := zero_slope (f.dA hw hv 0) f.at_zero.1
  have hb := zero_slope (f.dB hw 0) f.at_zero.2.1
  have hz : Tendsto zeta atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have hu := (((f.Ap_cont hw hv).tendsto 0).comp hz).ofReal
  have hv' := (((f.Bp_cont hw).tendsto 0).comp hz).ofReal
  obtain ⟨h₀,h₁,h₃,hx⟩ := axis_behavior M c
  have h := ((hu.mul hx).sub (ha.mul (hx.sub h₀))).sub
    (((hv'.mul (h₁.const_mul (-I))).sub
      (hb.mul ((h₃.const_mul I).sub (h₁.const_mul (-I))))).const_mul I)
  simp only [sub_self,mul_zero,sub_zero] at h
  apply h.congr
  intro s
  rw [pair_form,X_eq]
  rfl

theorem pair_value (hq : 0 < m+ρ^2-2) (hρ : 0 < ρ) {y : ℝ} (hy : 0 < y) :
    pair f y (M.full (τ (y*I)) c) = f.Ap 0 * c 0 := by
  apply tendsto_nhds_unique _ (pair_late M c f hq hρ)
  exact tendsto_const_nhds.congr fun s =>
    pair_const M c f hq hρ hy (show 0 < zeta s from Real.exp_pos _)
