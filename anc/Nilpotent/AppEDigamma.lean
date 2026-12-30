import Nilpotent.AppEPower
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Appendix E. The imaginary part of Γ'/Γ from Euler's product,
including local control for termwise differentiation. -/
noncomputable section
namespace Nilpotent.AppE
open Real Set Filter Vertical Signals Finset
open scoped Topology ComplexConjugate

def psiIm (a t : ℝ) :=
  (deriv Complex.Gamma (z a t) / Complex.Gamma (z a t)).im

def I (t : ℝ) := psiIm (3/4) t

lemma vertical_deriv {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun s => log (W a s)) (-2 * psiIm a t) t := by
  have hz : HasDerivAt (z a) Complex.I t := by
    have ht : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
      have u := Complex.ofRealCLM.hasDerivAt (x:=t)
      rw [show Complex.ofRealCLM 1 = 1 by simp] at u
      exact u
    have ht' := (ht.mul_const Complex.I).const_add (a:ℂ)
    rw [one_mul] at ht'
    exact ht'
  have hg := (Complex.hasDerivAt_Gamma_of_re_pos (s:=z a t)
    (by simpa [z] using ha)).differentiableAt.hasDerivAt
  have hv := ((hg.comp t hz).norm_sq).log (positive ha t).ne'
  convert hv using 1
  · rfl
  simp only [Function.comp_apply, psiIm, Complex.div_im, Complex.sq_norm, Complex.inner,
    Complex.I_im, Complex.I_re, Complex.mul_I_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma log_gamma_deriv {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun s => log ‖Complex.Gamma (z a s)‖) (-psiIm a t) t := by
  have h := (vertical_deriv ha t).div_const 2
  simp only [W, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    neg_mul, neg_div] at h
  exact h

def frac (a : ℝ) (n : ℕ) (t : ℝ) := t / ((a+n)^2+t^2)

def summand (a : ℝ) (n : ℕ) (t : ℝ) :=
  log ((a+n)^2 / ((a+n)^2+t^2))

lemma term_deriv {a : ℝ} (ha : 0 < a) (n : ℕ) (t : ℝ) :
    HasDerivAt (summand a n) (-2 * frac a n t) t := by
  have hd : HasDerivAt (fun t : ℝ => (a+n)^2+t^2) (2*t) t := by
    simpa using ((hasDerivAt_id' t).fun_pow 2).const_add ((a+n)^2)
  have hp : 0 < (a+n)^2+t^2 := by positivity
  have hg := (((hasDerivAt_const t ((a+n)^2)).fun_div hd hp.ne').log (by dsimp; positivity))
  convert hg using 1
  · rfl
  unfold frac
  field_simp
  ring

lemma majorant {a : ℝ} (ha : 1/2 ≤ a) :
    Summable (fun n : ℕ => 1/(a+n)^2) := by
  have hp : 0 < a := by linarith
  refine summable_of_sum_range_le (c:=3/a) (by intro; positivity) fun N => ?_
  calc
    _ ≤ ∑ n ∈ range N, (3/(a+n) - 3/(a+↑(n+1))) := by
      apply sum_le_sum
      intro n _
      push_cast
      field_simp
      nlinarith [show 0 ≤ (n:ℝ) by positivity]
    _ = 3/(a+↑(0:ℕ)) - 3/(a+↑N) := Finset.sum_range_sub' (fun n => 3/(a+n)) _
    _ ≤ _ := by rw [Nat.cast_zero,add_zero]; exact sub_le_self _ (by positivity)

lemma summable_frac {a : ℝ} (ha : 1/2 ≤ a) (t : ℝ) :
    Summable (fun n => frac a n t) := by
  have hp : 0 < a := by linarith
  apply Summable.of_norm_bounded ((majorant ha).mul_left |t|)
  intro n
  rw [frac, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (a+n)^2+t^2),
    ← mul_div_assoc, mul_one]
  gcongr
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma sum_deriv {a : ℝ} (ha : 1/2 ≤ a) (t : ℝ) :
    Summable (fun n => summand a n t) ∧
    HasDerivAt (fun y => ∑' n, summand a n y) (-2 * ∑' n, frac a n t) t := by
  let B := |t|+1
  have hp : 0 < a := by linarith
  have ht : t ∈ Ioo (-B) B := abs_lt.mp (by unfold B; linarith)
  have h0 : 0 ∈ Ioo (-B) B := abs_lt.mp (by unfold B; simp; positivity)
  have hz : Summable (fun n => summand a n 0) := by
    have hz (n : ℕ) : summand a n 0 = 0 := by
      rw [summand, zero_pow (by decide), add_zero, div_self (by positivity), log_one]
    simp [hz]
  have hd (n : ℕ) (x : ℝ) (_ : x ∈ Ioo (-B) B) :
      HasDerivAt (summand a n) (-2 * frac a n x) x := term_deriv hp n x
  have hu (n : ℕ) (x : ℝ) (hx : x ∈ Ioo (-B) B) :
      ‖-2 * frac a n x‖ ≤ 2 * B * (1/(a+n)^2) := by
    rw [Real.norm_eq_abs, frac, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_div, abs_of_pos (by positivity : 0 < (a+n)^2+x^2), ←mul_div_assoc, ←mul_div_assoc, mul_one]
    gcongr
    · exact (abs_lt.mpr hx).le
    · exact le_add_of_nonneg_right (sq_nonneg _)
  rw [←tsum_mul_left]
  have hs := (majorant ha).mul_left (2*B)
  have hc := (convex_Ioo (-B) B).isPreconnected
  constructor
  · exact summable_of_summable_hasDerivAt_of_isPreconnected (g:=summand a)
      (g':=fun n x => -2*frac a n x) hs isOpen_Ioo hc hd hu h0 hz ht
  · exact hasDerivAt_tsum_of_isPreconnected (g:=summand a)
      (g':=fun n x => -2*frac a n x) hs isOpen_Ioo hc hd hu h0 hz ht

lemma sum_value {a : ℝ} (ha : 1/2 ≤ a) (t : ℝ) :
    (∑' n, summand a n t) = log (W a t / W a 0) := by
  have hp : 0 < a := by linarith
  have h := (P_limit hp 0 t).log (div_pos (positive hp t) (positive hp 0)).ne'
  apply tendsto_nhds_unique (((sum_deriv ha t).1.tendsto_sum_tsum_nat).comp
    (tendsto_add_atTop_nat 1))
  apply h.congr
  intro n
  simp only [Function.comp_apply, P, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, summand]
  rw [Real.log_prod (by intros; positivity)]

theorem digamma_series {a : ℝ} (ha : 1/2 ≤ a) (t : ℝ) :
    psiIm a t = ∑' n, frac a n t := by
  have hp : 0 < a := by linarith
  have h := (sum_deriv ha t).2
  simp_rw [sum_value ha, log_div (positive hp _).ne' (positive hp _).ne'] at h
  linarith [h.unique ((vertical_deriv hp t).sub_const (log (W a 0)))]

lemma half_psi (t : ℝ) :
    psiIm (1/2) t = π/2 * tanh (π*t) := by
  have h := vertical_deriv (a:=1/2) (by norm_num) t
  simp_rw [half, log_div pi_pos.ne' (cosh_pos _).ne'] at h
  have hc := (((hasDerivAt_id' t).const_mul π).cosh.log (cosh_pos _).ne').const_sub (log π)
  have e := h.unique hc
  rw [tanh_eq_sinh_div_cosh]
  simp only [mul_one] at e
  simp only [div_eq_mul_inv] at e ⊢
  linarith

theorem psi_odd (t : ℝ) : I (-t) = -I t := by
  simp only [I, digamma_series (by norm_num : (1:ℝ)/2 ≤ 3/4), frac, neg_sq,
    neg_div, tsum_neg]

theorem psi_bound {t : ℝ} (ht : 0 < t) :
    0 < I t ∧ I t < π/2 * tanh (π*t) := by
  have ha : (1:ℝ)/2 ≤ 3/4 := by norm_num
  rw [I, digamma_series ha, ←half_psi, digamma_series le_rfl]
  have hu (n : ℕ) : frac (3/4) n t < frac (1/2) n t := by
    unfold frac
    apply div_lt_div_of_pos_left ht (by positivity)
    nlinarith [show 0 ≤ (n:ℝ) by positivity]
  exact ⟨(summable_frac ha t).tsum_pos (by intro; unfold frac; positivity) 0
    (by unfold frac; positivity), (summable_frac ha t).tsum_lt_tsum (fun n => (hu n).le)
      (hu 0) (summable_frac le_rfl t)⟩

theorem psi_small {t : ℝ} (ht : 0 < t) : I t < π/2 :=
  (psi_bound ht).2.trans (mul_lt_of_lt_one_right (by positivity) (tanh_lt_one _))

theorem psi_abs (t : ℝ) : |I t| < π/2 := by
  have hp {u : ℝ} (hu : 0 < u) : |I u| < π/2 := by
    rw [abs_of_pos (psi_bound hu).1]
    exact psi_small hu
  rcases lt_trichotomy 0 t with h|h|h
  · exact hp h
  · subst t
    have he := psi_odd 0
    rw [neg_zero] at he
    rw [show I 0 = 0 by linarith, abs_zero]
    positivity
  · simpa [psi_odd] using hp (neg_pos.mpr h)

theorem weight_log_deriv (x : ℝ) :
    HasDerivAt (fun y => log (weight y)) (-I (x/2)) x := by
  have h := (vertical_deriv (a:=3/4) (by norm_num) (x/2)).comp x
    ((hasDerivAt_id' x).div_const 2)
  convert h using 1
  · rfl
  rw [I]
  ring

lemma log_gammaDen (μ l : ℝ) :
    log (gammaDen μ l) = (log (weight (l+μ)) + log (weight (l-μ))) / 2 := by
  rw [gammaDen, Real.log_sqrt (mul_pos (wpos _) (wpos _)).le, log_mul (wpos _).ne' (wpos _).ne']

theorem log_gammaDen_deriv (μ l : ℝ) :
    HasDerivAt (fun u => log (gammaDen μ u)) ((-I ((l+μ)/2) - I ((l-μ)/2))/2) l ∧
    |deriv (fun u => log (gammaDen μ u)) l| ≤ π/2 := by
  have hd : HasDerivAt (fun u => log (gammaDen μ u)) ((-I ((l+μ)/2) - I ((l-μ)/2))/2) l := by
    simp_rw [log_gammaDen]
    have h1 := (weight_log_deriv (l+μ)).comp l ((hasDerivAt_id' l).add_const μ)
    have h2 := (weight_log_deriv (l-μ)).comp l ((hasDerivAt_id' l).sub_const μ)
    convert (h1.fun_add h2).div_const 2 using 1
    · rfl
    ring
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  have h₁ := abs_lt.mp (psi_abs ((l+μ)/2))
  have h₂ := abs_lt.mp (psi_abs ((l-μ)/2))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Nilpotent.AppE
