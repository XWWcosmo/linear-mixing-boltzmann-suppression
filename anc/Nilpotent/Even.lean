import Nilpotent.Canonical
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
namespace Nilpotent.General.Even
open Complex Filter Topology
variable {ι : Type*} [Fintype ι]
def freq (H : ℝ) (r : ℂ) (n : ℕ) : ℂ := r - 2 * H * n
def Rec (H : ℝ) (r : ℂ) (A B : (V ι →L[ℂ] V ι)) (v : ℕ → (V ι)) : Prop :=
  r • v 0 = A (v 0) ∧ ∀ n, freq H r (n+1) • v (n+1) = A (v (n+1)) + B (v n)

def term (H : ℝ) (r : ℂ) (v : ℕ → (V ι)) (n : ℕ) (t : ℝ) :=
  exp (freq H r n * t) • v n
def series (H : ℝ) (r : ℂ) (v : ℕ → (V ι)) (t : ℝ) :=
  ∑' n, term H r v n t
def diffTerm (H : ℝ) (r : ℂ) (v : ℕ → (V ι)) (n : ℕ) (t : ℝ) :=
  exp (freq H r n * t) • (freq H r n • v n)
def damp (H t : ℝ) : ℂ := ↑(Real.exp (-2*H*t))

variable {H m ρ k : ℝ} {r : ℂ} {A B : (V ι →L[ℂ] V ι)} {v : ℕ → (V ι)}

theorem rec_exists {v₀ : (V ι)} (e : r • v₀ = A v₀)
    (nr : ∀ n : ℕ, ∀ w : (V ι), freq H r (n+1) • w = A w → w = 0) (B : (V ι →L[ℂ] V ι)) :
    ∃ v, v 0 = v₀ ∧ Rec H r A B v := by
  let T (n : ℕ) : (V ι) →ₗ[ℂ] (V ι) := freq H r (n+1) • LinearMap.id - A.toLinearMap
  have sur (n : ℕ) : Function.Surjective (T n) := by
    rw [← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w h
    exact nr n w (sub_eq_zero.mp h)
  let v (n : ℕ) : (V ι) := Nat.rec v₀ (fun j w => Function.surjInv (sur j) (B w)) n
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
omit [Fintype ι] in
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

def cterm (r : ℂ) (v : ℕ → (V ι)) (n : ℕ) (τ : ℂ) := exp (freq 1 r n * τ) • v n
def cseries (r : ℂ) (v : ℕ → (V ι)) (τ : ℂ) := ∑' n, cterm r v n τ
def cdiff (r : ℂ) (v : ℕ → (V ι)) (n : ℕ) (τ : ℂ) :=
  exp (freq 1 r n * τ) • (freq 1 r n • v n)

private theorem exp_bound (r τ z : ℂ) (n : ℕ) (hz : z ∈ Metric.ball τ 1) :
    ‖exp (freq 1 r n * z)‖ ≤
      Real.exp (‖r‖ * (‖τ‖ + 1) - r.re * (τ.re-1)) *
        ‖exp (freq 1 r n * (↑(τ.re - 1) : ℂ))‖ := by
  rw [norm_exp, norm_exp, ← Real.exp_add, Real.exp_le_exp]
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1 : (τ - z).re ≤ 1 := (re_le_norm _).trans (by rw [norm_sub_rev]; exact hz.le)
  rw [sub_re] at h1
  have h2 : ‖z‖ ≤ ‖τ‖ + 1 := by linarith [norm_sub_norm_le z τ]
  have h3 : (r*z).re ≤ ‖r‖ * (‖τ‖ + 1) := by
    apply (re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg r)
  rw [freq, sub_mul, sub_re]
  simp only [sub_re, mul_re, mul_im, ofReal_re, ofReal_im, natCast_re, natCast_im,
    re_ofNat, im_ofNat, zero_mul, mul_zero, add_zero, sub_zero]
  rw [mul_re] at h3
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) n)]

theorem cterm_summable (hv : Rec 1 r A B v) (τ : ℂ) :
    Summable (fun n => cterm r v n τ) := by
  apply Summable.of_norm_bounded ((term_summable one_pos hv r (τ.re-1)).norm.mul_left
    (Real.exp (‖r‖ * (‖τ‖ + 1) - r.re * (τ.re-1))))
  intro n
  simp only [cterm, term, norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_bound r τ τ n (Metric.mem_ball_self one_pos))
    (norm_nonneg _)

omit [Fintype ι] in
theorem cdiff_rec (hv : Rec 1 r A B v) (n : ℕ) (τ : ℂ) :
    cdiff r v (n+1) τ = A (cterm r v (n+1) τ) + exp (-2*τ) • B (cterm r v n τ) := by
  simp only [cdiff, cterm, hv.2, smul_add, map_smul]
  rw [show freq 1 r (n+1) * τ = -2*τ + freq 1 r n * τ by
    unfold freq; push_cast; ring, exp_add, mul_smul, mul_smul]

theorem cdiff_summable (hv : Rec 1 r A B v) (τ : ℂ) :
    Summable (fun n => cdiff r v n τ) := by
  have hs := cterm_summable hv τ
  rw [← summable_nat_add_iff 1]
  simp_rw [cdiff_rec hv]
  exact ((summable_nat_add_iff 1).mpr (hs.mapL A)).add ((hs.mapL B).const_smul _)

theorem cseries_deriv (hv : Rec 1 r A B v) (τ : ℂ) :
    HasDerivAt (cseries r v) (A (cseries r v τ) + exp (-2*τ) • B (cseries r v τ)) τ := by
  let C := Real.exp (‖r‖ * (‖τ‖ + 1) - r.re * (τ.re-1))
  have hs := cterm_summable hv τ
  have ht := Metric.mem_ball_self (x := τ) (one_pos : (0 : ℝ) < 1)
  have dd (n : ℕ) (z : ℂ) (_ : z ∈ Metric.ball τ 1) :
      HasDerivAt (cterm r v n) (cdiff r v n z) z := by
    apply ((((hasDerivAt_id' z).const_mul (freq 1 r n)).cexp).smul_const (v n)).congr_deriv
    rw [mul_one, mul_smul]; rfl
  have hle (n : ℕ) (z : ℂ) (hz : z ∈ Metric.ball τ 1) :
      ‖cdiff r v n z‖ ≤ C * ‖diffTerm 1 r v n (τ.re-1)‖ := by
    simp only [cdiff, diffTerm, norm_smul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_bound r τ z n hz)
      (norm_nonneg _)) (norm_nonneg _)
  apply (hasDerivAt_tsum_of_isPreconnected
    ((diff_summable one_pos hv (τ.re-1)).norm.mul_left C)
    Metric.isOpen_ball (convex_ball τ 1).isPreconnected dd hle ht hs ht).congr_deriv
  unfold cseries
  rw [(cdiff_summable hv τ).tsum_eq_zero_add, hs.tsum_eq_zero_add, map_add, map_add]
  simp_rw [cdiff_rec hv]
  have sa := (summable_nat_add_iff 1).mpr (hs.mapL A)
  have sb := hs.mapL B
  rw [sa.tsum_add (sb.const_smul (exp (-2*τ))), sb.tsum_const_smul, ← B.map_tsum hs,
    ← A.map_tsum ((summable_nat_add_iff 1).mpr hs), hs.tsum_eq_zero_add, map_add]
  simp only [cdiff, cterm, show freq 1 r 0 = r by simp [freq], hv.1, map_smul, add_assoc]

omit [Fintype ι] in
theorem cseries_real (r : ℂ) (v : ℕ → (V ι)) (t : ℝ) : cseries r v t = series 1 r v t := rfl

theorem cseries_shift (hv : Rec 1 r A B v) (τ : ℂ) :
    cseries r v (τ - I * Real.pi) = exp (r * (-I * Real.pi)) • cseries r v τ := by
  unfold cseries
  rw [← (cterm_summable hv τ).tsum_const_smul]
  apply tsum_congr
  intro n
  unfold cterm
  rw [show freq 1 r n * (τ - I * Real.pi) =
    r * (-I * Real.pi) + freq 1 r n * τ + n * (2 * Real.pi * I) by
      unfold freq; push_cast; ring, exp_add, exp_nat_mul_two_pi_mul_I, mul_one, exp_add, mul_smul]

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

