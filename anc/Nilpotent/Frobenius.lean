import Nilpotent.Dynamics
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module

/-! # The finite-wavenumber Frobenius series in time coordinates
For the first-order system X' = A X + exp(-2Ht) B X, use the powers
exp((r-2nH)t), i.e. the powers of z in (3.1b) up to a constant.
The absolute convergence proof also controls the velocity components.
-/
noncomputable section
namespace Nilpotent.Frobenius
open Nilpotent.Dynamics Complex Filter Topology

abbrev V := Fin 4 → ℂ
abbrev Op := V →L[ℂ] V

def freq (H : ℝ) (r : ℂ) (n : ℕ) : ℂ := r - 2 * H * n
def Rec (H : ℝ) (r : ℂ) (A B : Op) (v : ℕ → V) : Prop :=
  r • v 0 = A (v 0) ∧ ∀ n, freq H r (n+1) • v (n+1) = A (v (n+1)) + B (v n)

def term (H : ℝ) (r : ℂ) (v : ℕ → V) (n : ℕ) (t : ℝ) :=
  exp (freq H r n * t) • v n
def series (H : ℝ) (r : ℂ) (v : ℕ → V) (t : ℝ) :=
  ∑' n, term H r v n t
def diffTerm (H : ℝ) (r : ℂ) (v : ℕ → V) (n : ℕ) (t : ℝ) :=
  exp (freq H r n * t) • (freq H r n • v n)
def damp (H t : ℝ) : ℂ := ↑(Real.exp (-2*H*t))

variable {H m ρ k : ℝ} {r : ℂ} {A B : Op} {v : ℕ → V}

theorem rec_exists {v₀ : V} (e : r • v₀ = A v₀)
    (nr : ∀ n : ℕ, ∀ w : V, freq H r (n+1) • w = A w → w = 0) (B : Op) :
    ∃ v, v 0 = v₀ ∧ Rec H r A B v := by
  let T (n : ℕ) : V →ₗ[ℂ] V := freq H r (n+1) • LinearMap.id - A.toLinearMap
  have sur (n : ℕ) : Function.Surjective (T n) := by
    rw [← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w h
    exact nr n w (sub_eq_zero.mp h)
  let v (n : ℕ) : V := Nat.rec v₀ (fun j w => Function.surjInv (sur j) (B w)) n
  refine ⟨v,rfl,e,fun n => ?_⟩
  have h : freq H r (n+1) • v (n+1) - A (v (n+1)) = B (v n) :=
    Function.surjInv_eq (sur n) (B (v n))
  exact sub_eq_iff_eq_add'.mp h

theorem freq_re (H : ℝ) (r : ℂ) (n : ℕ) :
    (freq H r n).re = r.re - 2*H*n := by simp [freq]

theorem small_ratio (hH : 0 < H) (hv : Rec H r A B v) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * ‖v (n+1)‖ ≤ ‖v n‖ := by
  have hh : Tendsto (fun n : ℕ => 2*H*(n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [hh.eventually (eventually_ge_atTop (C*‖B‖+‖A‖+r.re+1))] with n hn
  have hf : C*‖B‖+‖A‖+1 ≤ ‖freq H r (n+1)‖ := by
    apply le_trans _ (abs_re_le_norm _)
    apply le_trans _ (neg_le_abs _)
    rw [freq_re]
    push_cast
    linarith
  have h := norm_add_le (A (v (n+1))) (B (v n))
  rw [← hv.2 n, norm_smul] at h
  by_contra! hbad
  have hp : 0 < ‖v (n+1)‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro he; rw [← he, mul_zero] at hbad; exact (not_lt_of_ge (norm_nonneg _)) hbad)
  linarith [A.le_opNorm (v (n+1)), B.le_opNorm (v n),
    mul_le_mul_of_nonneg_right hf hp.le, mul_le_mul_of_nonneg_left hbad.le (norm_nonneg B)]

theorem term_summable (hH : 0 < H) (hv : Rec H r A B v) (s : ℂ) (t : ℝ) :
    Summable (fun n => term H s v n t) := by
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  filter_upwards [small_ratio hH hv (2 * Real.exp (-2*H*t))] with n hn
  simp only [term, norm_smul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero,
    freq_re, Nat.cast_add, Nat.cast_one]
  rw [show (s.re-2*H*((n:ℝ)+1))*t = (s.re-2*H*n)*t + (-2*H*t) by ring, Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left hn (Real.exp_pos ((s.re-2*H*n)*t)).le]

theorem diff_rec (hv : Rec H r A B v) (n : ℕ) (t : ℝ) :
    diffTerm H r v (n+1) t = A (term H r v (n+1) t) + damp H t • B (term H r v n t) := by
  simp only [diffTerm, term, hv.2, smul_add, map_smul, damp, ofReal_exp]
  rw [show freq H r (n+1) * t = (-2*H*t : ℝ) + freq H r n * t by
    unfold freq; push_cast; ring, exp_add, mul_smul, mul_smul]

theorem diff_summable (hH : 0 < H) (hv : Rec H r A B v) (t : ℝ) :
    Summable (fun n => diffTerm H r v n t) := by
  have hs := term_summable hH hv r t
  rw [← summable_nat_add_iff 1]
  simp_rw [diff_rec hv]
  exact ((summable_nat_add_iff 1).mpr (hs.mapL A)).add ((hs.mapL B).const_smul _)

theorem series_deriv (hH : 0 < H) (hr : r.re ≤ 0) (hv : Rec H r A B v) (t : ℝ) :
    HasDerivAt (series H r v)
      (A (series H r v t) + damp H t • B (series H r v t)) t := by
  have hs := term_summable hH hv r t
  have ht : t ∈ Set.Ioi (t-1) := by simp
  have dd (n : ℕ) (u : ℝ) (_ : u ∈ Set.Ioi (t-1)) :
      HasDerivAt (term H r v n) (diffTerm H r v n u) u := by
    apply ((((hasDerivAt_id' u).ofReal_comp.const_mul (freq H r n)).cexp).smul_const
      (v n)).congr_deriv
    rw [ofReal_one, mul_one, mul_smul]; rfl
  have le (n : ℕ) (u : ℝ) (hu : u ∈ Set.Ioi (t-1)) :
      ‖diffTerm H r v n u‖ ≤ ‖diffTerm H r v n (t-1)‖ := by
    simp only [diffTerm, norm_smul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Real.exp_le_exp, freq_re]
    exact mul_le_mul_of_nonpos_left (le_of_lt hu) (sub_nonpos.mpr (hr.trans (by positivity)))
  apply (hasDerivAt_tsum_of_isPreconnected (diff_summable hH hv (t-1)).norm
    isOpen_Ioi isPreconnected_Ioi dd le ht hs ht).congr_deriv
  unfold series
  rw [(diff_summable hH hv t).tsum_eq_zero_add, hs.tsum_eq_zero_add, map_add, map_add]
  simp_rw [diff_rec hv]
  have sa := (summable_nat_add_iff 1).mpr (hs.mapL A)
  have sb := hs.mapL B
  rw [sa.tsum_add (sb.const_smul (damp H t)), sb.tsum_const_smul, ← B.map_tsum hs,
    ← A.map_tsum ((summable_nat_add_iff 1).mpr hs), hs.tsum_eq_zero_add, map_add]
  simp only [diffTerm, term, show freq H r 0 = r by simp [freq], hv.1, map_smul, add_assoc]

theorem factor (hH : 0 < H) (hv : Rec H r A B v) (t : ℝ) :
    series H r v t = exp (r*t) • series H 0 v t := by
  unfold series
  rw [← (term_summable hH hv 0 t).tsum_const_smul]
  apply tsum_congr
  intro n
  simp only [term, ← mul_smul, ← exp_add]
  rw [show freq H r n * t = r*t + freq H 0 n * t by unfold freq; ring]

theorem error_bound (hH : 0 < H) (hv : Rec H r A B v) {t : ℝ} (ht : 0 ≤ t) :
    ‖series H 0 v t - v 0‖ ≤ Real.exp (-2*H*t) * ∑' n : ℕ, ‖v (n+1)‖ := by
  have hs := term_summable hH hv 0 t
  have hs' := (summable_nat_add_iff 1).mpr hs.norm
  have sv : Summable v := by simpa [term] using term_summable hH hv 0 0
  have sv' := (summable_nat_add_iff 1).mpr sv.norm
  unfold series
  rw [hs.tsum_eq_zero_add, show term H 0 v 0 t = v 0 by simp [term, freq],
    add_sub_cancel_left, ← sv'.tsum_mul_left]
  apply (norm_tsum_le_tsum_norm hs').trans
  apply Summable.tsum_le_tsum _ hs' (sv'.mul_left _)
  intro n
  simp only [term, norm_smul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero, freq_re, zero_re, Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  linarith [show 0 ≤ 2*H*(n:ℝ)*t by positivity]

theorem leading (hH : 0 < H) (hv : Rec H r A B v) :
    Tendsto (series H 0 v) atTop (𝓝 (v 0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he := Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (show -2*H < 0 by linarith) tendsto_id)
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 0).mono fun _ ht => error_bound hH hv ht)
  simpa only [Function.comp_def, id_eq, zero_mul] using he.mul_const (∑' n : ℕ, ‖v (n+1)‖)

def dynamics (H m ρ : ℝ) : Op :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ![w 2,w 3,-3*H*(w 2 + ρ*w 1) - ρ*w 3, -3*H*w 3 + ρ*w 2 - m*w 1]
      map_add' := by intro x y; ext i; fin_cases i <;> simp <;> ring
      map_smul' := by intro c x; ext i; fin_cases i <;> simp <;> ring }

def gradient (k : ℝ) : Op :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ![0,0,-(k:ℂ)^2*w 0,-(k:ℂ)^2*w 1]
      map_add' := by intro x y; ext i; fin_cases i <;> simp <;> ring
      map_smul' := by intro c x; ext i; fin_cases i <;> simp <;> ring }

def pack (X : ℝ → V) : Fields :=
  ⟨fun t => X t 0, fun t => X t 1, fun t => X t 2, fun t => X t 3⟩

theorem component {X : ℝ → V} {x : V} {t : ℝ} (hd : HasDerivAt X x t) (i : Fin 4) :
    HasDerivAt (fun u => X u i) (x i) t :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℂ) i).hasFDerivAt.comp_hasDerivAt t hd

theorem finite_solution (hH : 0 < H) (hr : r.re ≤ 0)
    (hv : Rec H r (dynamics H m ρ) (gradient k) v) :
    EL H m ρ k (pack (series H r v)) := by
  rw [el_iff_motion]
  intro t
  have d := component (series_deriv hH hr hv t)
  have hs : damp H t = (scale H t ^ 2)⁻¹ := by
    unfold damp scale
    rw [show -2*H*t = -(↑(2:ℕ)*(H*t)) by norm_num; ring, Real.exp_neg,
      Real.exp_nat_mul, ofReal_inv, ofReal_pow]
  refine ⟨(d 0).congr_deriv ?_, (d 1).congr_deriv ?_, (d 2).congr_deriv ?_, (d 3).congr_deriv ?_⟩ <;>
    simp [dynamics, gradient, pack, hs, div_eq_mul_inv] <;> ring

def ModeRec (H m ρ k : ℝ) (r : ℂ) (x y : ℂ) (v : ℕ → V) : Prop :=
  v 0 = ![x,y,r*x,r*y] ∧ Rec H r (dynamics H m ρ) (gradient k) v

theorem roots {w : V} (hn : w ≠ 0) (e : r • w = dynamics H m ρ w) :
    r * (r + 3*H) * (r^2+3*H*r+m+ρ^2) = 0 := by
  have h (i : Fin 4) := congrFun e i
  have hx : r*w 0 = w 2 := h 0
  have hy : r*w 1 = w 3 := h 1
  have a : r*w 2 = -3*H*(w 2 + ρ*w 1)-ρ*w 3 := h 2
  have b : r*w 3 = -3*H*w 3+ρ*w 2-m*w 1 := h 3
  rw [← hx, ← hy] at a b
  have nz : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra! he
    apply hn
    funext i
    fin_cases i <;> simp [← hx, ← hy, he.1, he.2]
  have det := (kernel_iff (r^2+3*H*r) (ρ*(r+3*H)) (-(ρ*r)) (r^2+3*H*r+m)).mp
    ⟨w 0,w 1,nz, by linear_combination a, by linear_combination b⟩
  linear_combination det

theorem roots_re (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) {w : V}
    (hn : w ≠ 0) (e : r • w = dynamics H m ρ w) :
    r.re = 0 ∨ r.re = -3*H ∨ r.re = -3*H/2 := by
  let a := rate H (mu H m ρ)
  let b := rate H (-mu H m ρ)
  have ab : a+b = -3*H := by simp only [a,b,rate,ofReal_neg]; ring
  have f : (r-a)*(r-b) = r^2+3*H*r+m+ρ^2 := by
    linear_combination (a-r)*ab - char_rate hH (heavy_mu hH hm).2.1
  have he := roots hn e
  rw [← f] at he
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at he
  rcases he with (he|he)|(he|he) <;> rw [he] <;> simp [a,b,rate,div_ofNat_re]

theorem nr (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2)
    (hr : r.re = 0 ∨ r.re = -3*H ∨ r.re = -3*H/2)
    (n : ℕ) (w : V) (hw : freq H r (n+1) • w = dynamics H m ρ w) : w = 0 := by
  by_contra hn
  have e := roots_re hH hm hn hw
  rw [freq_re] at e
  cases n with
  | zero => norm_num at e; rcases e with e|e|e <;> rcases hr with h|h|h <;> linarith
  | succ n =>
    push_cast at e
    have h : r.re ≤ 0 := by rcases hr with h|h|h <;> linarith
    have hp : 0 ≤ H*(n:ℝ) := by positivity
    rcases e with e|e|e <;> linarith

theorem mode_exists (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2)
    {x y : ℂ} (e : EL H m ρ 0 (wave r x y)) (hn : x ≠ 0 ∨ y ≠ 0) (k : ℝ) :
    ∃ v, ModeRec H m ρ k r x y v := by
  let w : V := ![x,y,r*x,r*y]
  have nw : w ≠ 0 := by
    intro h
    exact hn.elim (fun hx => hx (congrFun h 0)) (fun hy => hy (congrFun h 1))
  have he : r • w = dynamics H m ρ w := by
    rw [wave_iff (.inr rfl)] at e
    simp only [ofReal_zero] at e
    funext i
    fin_cases i <;> simp [w,dynamics]
    · linear_combination e.1
    · linear_combination e.2
  exact rec_exists he (nr hH hm (roots_re hH hm nw he)) (gradient k)

theorem frozen_exists (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) (k : ℝ) :
    ∃ v, ModeRec H m ρ k 0 1 0 v := by
  apply mode_exists hH hm _ (.inl one_ne_zero)
  rw [wave_iff (.inr rfl)]
  simp

theorem partner_exists (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) (k : ℝ) :
    ∃ v, ModeRec H m ρ k (-3*H) m (-3*H*ρ) v := by
  apply mode_exists hH hm
  · rw [wave_iff (.inr rfl)]
    simp only [ofReal_zero]
    constructor <;> ring
  · by_contra! h
    have h₁ := ofReal_eq_zero.mp h.1
    have h₂ := ofReal_eq_zero.mp ((mul_eq_zero.mp h.2).resolve_left
      (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hH.ne')))
    rw [h₁,h₂] at hm
    nlinarith

theorem heavy_exists (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) (k : ℝ)
    {u : ℝ} (hu : u^2 = (m+ρ^2)/H^2 - 9/4) {y : ℂ} (hy : y ≠ 0) :
    ∃ v, ModeRec H m ρ k (rate H u) (-ρ*y/rate H u) y v :=
  mode_exists hH hm (heavyWave_sol hH hu y).1 (.inr hy) k

/-! ## The conserved symplectic product -/

open scoped ComplexConjugate
def ω (ρ : ℝ) (x y : V) : ℂ :=
  x 0 * (y 2 + ρ*y 1) + x 1*y 3 - (x 2 + ρ*x 1)*y 0 - x 3*y 1
def W (H ρ t : ℝ) (x y : V) : ℂ := scale H t ^ 3 * ω ρ x y

theorem W_same (H ρ t : ℝ) (x : V) : W H ρ t x x = 0 := by unfold W ω; ring
theorem W_swap (H ρ t : ℝ) (x y : V) : W H ρ t x y = -W H ρ t y x := by unfold W ω; ring
theorem W_smul (H ρ t : ℝ) (x y : V) (a b : ℂ) :
    W H ρ t (a • x) (b • y) = (scale H t ^ 3 * a * b) * ω ρ x y := by
  simp only [W,ω,Pi.smul_apply,smul_eq_mul]; ring

variable {X Y : ℝ → V}

theorem W_const (hX : EL H m ρ k (pack X)) (hY : EL H m ρ k (pack Y)) (t s : ℝ) :
    W H ρ t (X t) (Y t) = W H ρ s (X s) (Y s) := by
  have d (u : ℝ) : HasDerivAt (fun z => W H ρ z (X z) (Y z)) 0 u := by
    obtain ⟨a,b,c,d⟩ := el_iff_motion.mp hX u
    obtain ⟨e,f,g,h⟩ := el_iff_motion.mp hY u
    apply ((dvolume H u).mul ((((a.mul (g.add (f.const_mul (ρ:ℂ)))).add
      (b.mul h)).sub ((c.add (b.const_mul (ρ:ℂ))).mul e)).sub (d.mul f))).congr_deriv
    simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,pack]
    ring
  exact is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt) (fun u => (d u).deriv) t s

theorem omega_cont {x y : V} (a : Tendsto X atTop (𝓝 x)) (b : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun t => ω ρ (X t) (Y t)) atTop (𝓝 (ω ρ x y)) := by
  rw [tendsto_pi_nhds] at a b
  exact ((((a 0).mul ((b 2).add ((b 1).const_mul (ρ:ℂ)))).add ((a 1).mul (b 3))).sub
    (((a 2).add ((a 1).const_mul (ρ:ℂ))).mul (b 0))).sub ((a 3).mul (b 1))

theorem W_limit {s : ℂ} {w : ℕ → V} (hH : 0 < H)
    (hr : r.re ≤ 0) (hs : s.re ≤ 0)
    (hv : Rec H r (dynamics H m ρ) (gradient k) v)
    (hw : Rec H s (dynamics H m ρ) (gradient k) w) {c : ℂ}
    (hc : Tendsto (fun t : ℝ => exp ((3*H+r+s)*t)) atTop (𝓝 c)) (t : ℝ) :
    W H ρ t (series H r v t) (series H s w t) = c * ω ρ (v 0) (w 0) := by
  have he : Tendsto (fun u => ω ρ (series H 0 v u) (series H 0 w u)) atTop
      (𝓝 (ω ρ (v 0) (w 0))) := by
    exact omega_cont (leading hH hv) (leading hH hw)
  apply tendsto_nhds_unique (l := atTop) (f := fun u => W H ρ u (series H r v u) (series H s w u))
  · exact tendsto_const_nhds.congr (fun u =>
      W_const (finite_solution hH hr hv) (finite_solution hH hs hw) t u)
  · apply (hc.mul he).congr
    intro u
    rw [factor hH hv, factor hH hw, W_smul]
    simp only [scale, ofReal_exp, ← exp_nat_mul, ← exp_add]
    push_cast
    ring_nf

theorem exp_zero {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun t : ℝ => exp (z*t)) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero]
  exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hz tendsto_id)

theorem exp_one {z : ℂ} (hz : z = 0) :
    Tendsto (fun t : ℝ => exp (z*t)) atTop (𝓝 1) := by simp [hz]

theorem heavy_pair {u : ℝ} {y z : ℂ} {w : ℕ → V} (hH : 0 < H)
    (hv : ModeRec H m ρ k (rate H u) (-ρ*y/rate H u) y v)
    (hw : ModeRec H m ρ k (rate H (-u)) (-ρ*z/rate H (-u)) z w) (t : ℝ) :
    W H ρ t (series H (rate H u) v t) (series H (rate H (-u)) w t) =
      2*I*u*H*y*z := by
  rw [W_limit hH (by simp [rate,div_ofNat_re]; linarith)
    (by simp [rate,div_ofNat_re]; linarith) hv.2 hw.2
    (exp_one (by simp only [rate,ofReal_neg]; ring)), hv.1, hw.1]
  have e (a : ℝ) (b : ℂ) : rate H a * (-ρ*b/rate H a) = -ρ*b := by
    have hn := rate_ne hH a
    field_simp
  simp only [ω, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, e]
  simp [rate, ofReal_neg]
  ring

theorem partner_pair {w : ℕ → V} (hH : 0 < H)
    (hv : ModeRec H m ρ k (-3*H) m (-3*H*ρ) v)
    (hw : ModeRec H m ρ k 0 1 0 w) (t : ℝ) :
    W H ρ t (series H (-3*H) v t) (series H 0 w t) = 3*H*(m+(ρ:ℂ)^2) := by
  rw [W_limit hH (by simp; linarith) (by simp) hv.2 hw.2 (exp_one (by ring)), hv.1, hw.1]
  simp [ω]
  ring

theorem partner_heavy {u : ℝ} {x y : ℂ} {w : ℕ → V} (hH : 0 < H)
    (hv : ModeRec H m ρ k (-3*H) m (-3*H*ρ) v)
    (hw : ModeRec H m ρ k (rate H u) x y w) (t : ℝ) :
    W H ρ t (series H (-3*H) v t) (series H (rate H u) w t) = 0 := by
  rw [W_limit hH (by simp; linarith) (by simp [rate,div_ofNat_re]; linarith)
    hv.2 hw.2 (exp_zero (by simp [rate,div_ofNat_re]; linarith)), zero_mul]
