import Nilpotent.Moments

/-! # Concentration of the Legendre moments
The density d(t)^(n+1) has an exactly computable second moment in u.
An integration by parts then localises the data at v(0)=1.
-/
noncomputable section
namespace Nilpotent.Legendre
open MeasureTheory Set Filter Topology Complex

def momentKernel (n : ℕ) (t : ℝ) := d t ^ (n+1)
def area (n : ℕ) := ∫ t in Ioi (0:ℝ), momentKernel n t

theorem momentKernel_pos (n : ℕ) (t : ℝ) : 0 < momentKernel n t := pow_pos (d_pos t) _

theorem momentKernel_eq (n : ℕ) (t : ℝ) :
    powD (1+n) t = ↑(momentKernel n t) := by
  rw [powD, show (1 + n : ℂ) = ↑(n+1 : ℕ) by push_cast; ring, cpow_natCast, momentKernel,
    ofReal_pow]

theorem momentKernel_int (n : ℕ) : IntegrableOn (momentKernel n) (Ioi 0) := by
  have h := (powD_integrable (1+n) (by simp; positivity)).re
  simpa [momentKernel_eq] using! h

theorem area_pos (n : ℕ) : 0 < area n := by
  rw [area, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun t => (momentKernel_pos n t).le) (momentKernel_int n)]
  have h : Function.support (momentKernel n) = univ :=
    Set.eq_univ_of_forall (fun t => (momentKernel_pos n t).ne')
  rw [h, univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem second_int (n : ℕ) :
    IntegrableOn (fun t => u t ^ 2 * momentKernel n t) (Ioi 0) := by
  have h : (fun t => u t ^ 2 * momentKernel n t) = fun t => momentKernel n t - momentKernel (n+1) t := by
    funext t
    unfold momentKernel
    rw [pow_succ _ (n+1)]
    unfold d
    ring
  rw [h]
  exact (momentKernel_int n).sub (momentKernel_int (n+1))

theorem second_moment (n : ℕ) :
    (∫ t in Ioi (0:ℝ), u t ^ 2 * momentKernel n t) = area n / (2*n+3) := by
  have hd (t : ℝ) : HasDerivAt (fun t => u t * momentKernel n t)
      (momentKernel n t - (2*n+3) * (u t ^ 2 * momentKernel n t)) t := by
    apply ((du t).fun_mul ((dderiv t).pow (n+1))).congr_deriv
    simp only [momentKernel, Pi.pow_apply, Nat.add_sub_cancel, pow_succ _ n, Nat.cast_add, Nat.cast_one]
    unfold d
    ring
  have hl : Tendsto (fun t => u t * momentKernel n t) atTop (𝓝 0) := by
    simpa [momentKernel] using! ulimit.mul (dlimit.pow (n+1))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t)
    ((momentKernel_int n).sub ((second_int n).const_mul (2*n+3))) hl
  rw [integral_sub (momentKernel_int n) ((second_int n).const_mul _), integral_const_mul,
    show u 0 = 0 by simp [u], zero_mul, sub_zero] at h
  rw [eq_div_iff (by positivity : (2*(n:ℝ)+3) ≠ 0), area]
  linarith

theorem modulus_bound (g : ℝ → ℂ) (hg : ContinuousAt g 0) (hg0 : g 0 = 1)
    (C : ℝ) (hb : ∀ t, 0 ≤ t → ‖g t‖ ≤ C) (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, ∀ t, 0 ≤ t → ‖g t - 1‖ ≤ ε + A * u t ^ 2 := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hg ε he
  have hu : StrictMono u := strictMono_of_deriv_pos fun t => (du t).deriv.symm ▸ d_pos t
  have hp : 0 < u δ := by simpa [u] using hu hδ
  have hc : 0 ≤ C := (norm_nonneg _).trans (hb 0 le_rfl)
  let A := (C+1) / u δ^2
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨A, fun t ht => ?_⟩
  rcases lt_or_ge t δ with hlt | hge
  · have hnear := h (x:=t) (by simpa [Real.dist_eq, abs_of_nonneg ht] using hlt)
    rw [dist_eq_norm, hg0] at hnear
    exact hnear.le.trans (le_add_of_nonneg_right (mul_nonneg ha (sq_nonneg _)))
  have h₁ : C+1 ≤ A * u t ^ 2 := by
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (hu.monotone hge) 2) ha
    simpa [A, hp.ne'] using h₂
  have h₃ := norm_sub_le (g t) 1
  rw [norm_one] at h₃
  linarith [hb t ht]

theorem localise (g : ℝ → ℂ) (hg : Continuous g) (hg0 : g 0 = 1)
    (C : ℝ) (hb : ∀ t, 0 ≤ t → ‖g t‖ ≤ C) :
    Tendsto (fun n : ℕ => (∫ t in Ioi (0:ℝ), ↑(momentKernel n t) * g t) / ↑(area n)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A,hA⟩ := modulus_bound g hg.continuousAt hg0 C hb (ε/2) (by positivity)
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ) + 3) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    exact fun n => by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hl : Tendsto (fun n : ℕ => A/(2*n+3)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  filter_upwards [hl.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))] with n hn
  have hc : Continuous (momentKernel n) :=
    (continuous_iff_continuousAt.mpr fun t => (dderiv t).continuousAt).pow _
  have hi : IntegrableOn (fun t => ↑(momentKernel n t)*g t) (Ioi 0) := by
    apply ((momentKernel_int n).mul_const C).mono' (((Complex.continuous_ofReal.comp hc).mul hg).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    rw [Pi.mul_apply, Function.comp_apply, norm_mul, Complex.norm_of_nonneg (momentKernel_pos n t).le]
    exact mul_le_mul_of_nonneg_left (hb t h.out.le) (momentKernel_pos n t).le
  have h₁ := (momentKernel_int n).const_mul (ε/2)
  have h₂ := (second_int n).const_mul A
  have he : ‖∫ t in Ioi (0:ℝ), ↑(momentKernel n t)*g t - (↑(momentKernel n t):ℂ)‖ ≤
      ∫ t in Ioi (0:ℝ), (ε/2)*momentKernel n t + A * (u t ^ 2 * momentKernel n t) := by
    apply norm_integral_le_of_norm_le (h₁.add h₂)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t h
    rw [← mul_sub_one, norm_mul, Complex.norm_of_nonneg (momentKernel_pos n t).le]
    exact (mul_le_mul_of_nonneg_left (hA t h.out.le) (momentKernel_pos n t).le).trans_eq (by rw [Pi.add_apply]; ring)
  have hi' : IntegrableOn (fun t => (↑(momentKernel n t):ℂ)) (Ioi 0) := (momentKernel_int n).ofReal
  rw [integral_sub hi hi', integral_complex_ofReal, integral_add h₁ h₂,
    integral_const_mul, integral_const_mul, second_moment] at he
  have hp := area_pos n
  rw [dist_eq_norm, div_sub_one (ofReal_ne_zero.mpr hp.ne'), norm_div,
    Complex.norm_of_nonneg hp.le, div_lt_iff₀ hp]
  refine he.trans_lt ?_
  change ε / 2 * area n + A * (area n / (2*n+3)) < _
  rw [show A * (area n / (2*n+3)) = (A/(2*n+3)) * area n by ring, ← add_mul]
  apply mul_lt_mul_of_pos_right _ hp
  change A/(2*n+3) < ε/2 at hn
  linarith


variable {q ρ : ℝ} (f : Sol q ρ)
variable (hb : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |f.w t| ≤ C ∧ |f.v t| ≤ C)
include hb

theorem Sol.by_parts (s : ℂ) (hs : 0 < s.re) :
    2*s * L f.w s = ∫ t in Ioi (0:ℝ), powD s t * ↑(f.v t) := by
  obtain ⟨C,h⟩ := hb
  have hd (t : ℝ) : HasDerivAt (fun t => powD s t * (f.w t : ℂ))
      (powD s t * ↑(f.v t) - 2*s * (test s t * ↑(f.w t))) t := by
    apply ((dpowD s t).fun_mul (f.dw t).ofReal_comp).congr_deriv
    unfold test powD
    ring
  have hv : IntegrableOn (fun t => powD s t * ↑(f.v t)) (Ioi 0) := by
    have hc : Continuous (fun t => powD s t * ↑(f.v t)) :=
      continuous_iff_continuousAt.mpr fun t =>
        ((dpowD s t).fun_mul (f.dv t).ofReal_comp).continuousAt
    apply ((powD_integrable s hs).norm.mul_const C).mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h t ht.out.le).2 (norm_nonneg _)
  have hl : Tendsto (fun t => powD s t * (f.w t:ℂ)) atTop (𝓝 0) := by
    apply (powD_zero s hs).zero_mul_isBoundedUnder_le
    apply isBoundedUnder_of_eventually_le (a := C)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa using (h t ht).1
  have hi := (f.integrable ⟨C,h⟩ s hs).const_mul (2*s)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) (hv.sub hi) hl
  rw [f.w0, ofReal_zero, mul_zero, sub_zero, integral_sub hv hi, integral_const_mul] at he
  exact (sub_eq_zero.mp he).symm

theorem Sol.scaled (s : ℂ) (hs : s.re = 0) :
    Tendsto (fun n : ℕ => 2*(s+1+n) * L f.w (s+1+n) / ↑(area n)) atTop (𝓝 1) := by
  obtain ⟨C,h⟩ := hb
  let g := fun t => powD s t * (f.v t:ℂ)
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t =>
    ((dpowD s t).fun_mul (f.dv t).ofReal_comp).continuousAt
  have hg : g 0 = 1 := by simp [g, powD, d, u, f.v0]
  have hn (t : ℝ) (ht : 0 ≤ t) : ‖g t‖ ≤ C := by
    simpa only [g, powD, norm_mul, norm_cpow_eq_rpow_re_of_pos (d_pos t), hs, Real.rpow_zero,
      one_mul, norm_real, Real.norm_eq_abs] using (h t ht).2
  apply (localise g hc hg C hn).congr'
  filter_upwards with n
  have hp : 0 < (s+1+n:ℂ).re := by simp [hs]; positivity
  rw [f.by_parts ⟨C,h⟩ _ hp]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [← momentKernel_eq, show s+1+n = s+(1+n:ℂ) by ring]
  simp only [g, powD, cpow_add _ _ (ofReal_ne_zero.mpr (d_pos t).ne')]
  ring


theorem Sol.ratio (s : ℂ) (hs : s.re = 0) :
    Tendsto (fun n : ℕ => L f.w (s+1+n) / L f.w (1+n)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => 2*(1+(n:ℂ))*L f.w (1+n) / ↑(area n)) atTop (𝓝 1) := by
    simpa using f.scaled hb 0 rfl
  have ht : Tendsto (fun n : ℕ => 1+(n:ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    exact fun n => by linarith
  have hi : Tendsto (fun n : ℕ => s / (1+(n:ℂ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht).ofReal.const_mul s
  have hl := ((f.scaled hb s hs).div h0 one_ne_zero).div (hi.const_add 1) (by simp)
  simp only [div_one, add_zero] at hl
  apply hl.congr'
  filter_upwards [h0.eventually_ne one_ne_zero] with n hn
  have h1 : (1+(n:ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h2 : (s+1+(n:ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [hs] at this; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h3 : (area n : ℂ) ≠ 0 := ofReal_ne_zero.mpr (area_pos n).ne'
  have h4 : L f.w (1+n) ≠ 0 := by intro h; simp [h] at hn
  rw [Pi.div_apply, Pi.div_apply, show 1+s/(1+(n:ℂ)) = (s+1+(n:ℂ))/(1+(n:ℂ)) by field_simp; ring]
  field_simp

theorem Sol.Lne (hq : 0 < q) : L f.w 1 ≠ 0 := by
  intro he
  have hall (n : ℕ) : L f.w (1+n) = 0 := by
    induction n with
    | zero => simpa using he
    | succ n ih =>
      have h := f.recur hb (1+n) (by simp; positivity)
      have hne : (q:ℂ) + (2*(1+n)+1)*(2*(1+n)+2) ≠ 0 := by
        have hpos : 0 < q + (2*(1+(n:ℝ))+1)*(2*(1+n)+2) := by positivity
        exact_mod_cast hpos.ne'
      rw [ih, mul_zero] at h
      push_cast
      rw [← add_assoc]
      exact (mul_eq_zero.mp h.symm).resolve_left hne
  obtain ⟨n,hn⟩ := ((f.scaled hb 0 rfl).eventually_ne one_ne_zero).exists
  simp [hall] at hn

end Nilpotent.Legendre
