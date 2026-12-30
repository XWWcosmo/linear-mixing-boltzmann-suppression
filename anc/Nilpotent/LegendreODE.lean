import Nilpotent.Legendre
import Nilpotent.Transport
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
namespace Nilpotent.Legendre
open Real Filter Set
open scoped Topology

variable (q ρ : ℝ)

private def op (t : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((q*d t-ρ^2) • ContinuousLinearMap.fst ℝ ℝ ℝ)

private def K := 1 + |q| + ρ^2
private theorem Kpos : 0 < K q ρ := by unfold K; positivity

private theorem op_apply (t : ℝ) (v : ℝ × ℝ) :
    op q ρ t v = (v.2,(q*d t-ρ^2)*v.1) := rfl

private theorem op_max {L b : ℝ} (v : ℝ × ℝ) (hL : 1 ≤ L) (hb : |b| ≤ L) :
    ‖(v.2, b * v.1)‖ ≤ L * ‖v‖ := by
  rw [Prod.norm_mk, Prod.norm_def, norm_mul, Real.norm_eq_abs b]
  apply max_le
  · exact (le_max_right ‖v.1‖ ‖v.2‖).trans (le_mul_of_one_le_left (by positivity) hL)
  · exact mul_le_mul hb (le_max_left ‖v.1‖ ‖v.2‖) (norm_nonneg v.1) (zero_le_one.trans hL)

private theorem bound_op (t : ℝ) (v : ℝ × ℝ) :
    ‖op q ρ t v‖ ≤ K q ρ * ‖v‖ := by
  have ha : |q*d t-ρ^2| ≤ K q ρ := by
    have he := abs_sub (q*d t) (ρ^2)
    rw [abs_mul, abs_of_pos (d_pos t), abs_of_nonneg (sq_nonneg ρ)] at he
    have hd : d t ≤ 1 := sub_le_self _ (sq_nonneg _)
    unfold K
    linarith [mul_le_of_le_one_right (abs_nonneg q) hd]
  have hK : 1 ≤ K q ρ := by unfold K; linarith [abs_nonneg q, sq_nonneg ρ]
  rw [op_apply]
  exact op_max v hK ha

private def step : ℕ → ℝ → ℝ × ℝ
  | 0 => fun _ => (0,1)
  | n+1 => fun t => ∫ s in (0:ℝ)..t, op q ρ s (step n s)

private def derivStep : ℕ → ℝ → ℝ × ℝ
  | 0 => fun _ => 0
  | n+1 => fun t => op q ρ t (step q ρ n t)

private theorem step_d (n : ℕ) (t : ℝ) :
    HasDerivAt (step q ρ n) (derivStep q ρ n t) t := by
  induction n generalizing t with
  | zero => exact hasDerivAt_const _ _
  | succ n ih =>
    have hc : Continuous (step q ρ n) := continuous_iff_continuousAt.mpr fun x => (ih x).continuousAt
    have hu : Continuous u := continuous_iff_continuousAt.mpr fun x => (du x).continuousAt
    have hd : Continuous d := continuous_const.sub (hu.pow 2)
    have h : Continuous (fun s => op q ρ s (step q ρ n s)) :=
      hc.snd.prodMk (((continuous_const.mul hd).sub continuous_const).mul hc.fst)
    exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private theorem step_zero (n : ℕ) : step q ρ (n+1) 0 = 0 := by simp [step]

private theorem step_bound (n : ℕ) (t : ℝ) :
    ‖step q ρ n t‖ ≤ (1/2:ℝ)^n * exp (2*K q ρ * |t|) := by
  have hK := Kpos q ρ
  induction n generalizing t with
  | zero =>
    simpa [step, Prod.norm_mk] using (Real.one_le_exp_iff.mpr
      (show 0 ≤ 2*K q ρ*|t| by positivity))
  | succ n ih =>
    have aux (r : ℝ) (hr : |r| = 1) (z : ℝ) (hz : 0 ≤ z) :
        ‖step q ρ (n+1) (r*z)‖ ≤ (1/2:ℝ)^(n+1) * exp (2*K q ρ*z) := by
      let f (x : ℝ) := step q ρ (n+1) (r*x)
      let f' (x : ℝ) := r • op q ρ (r*x) (step q ρ n (r*x))
      have hf (x : ℝ) : HasDerivAt f (f' x) x := by
        simpa only [mul_one] using! (step_d q ρ (n+1) (r*x)).scomp_of_eq x
          ((hasDerivAt_id' x).const_mul r) rfl
      have hB (x : ℝ) : HasDerivAt (fun t => (1/2:ℝ)^(n+1) * exp (2*K q ρ*t))
          (K q ρ*((1/2:ℝ)^n * exp (2*K q ρ*x))) x := by
        apply ((((hasDerivAt_id' x).const_mul (2*K q ρ)).exp).const_mul _).congr_deriv
        ring
      apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := f) (f' := f') (a:=0) (b:=z) (fun x _ => (hf x).continuousAt.continuousWithinAt)
        (fun x _ => (hf x).hasDerivWithinAt) _ hB _ (right_mem_Icc.mpr hz)
      · simp only [f,mul_zero,step_zero,norm_zero]; positivity
      intro x hx
      unfold f'
      rw [norm_smul, Real.norm_eq_abs, hr, one_mul]
      have he := ih (r*x)
      rw [abs_mul, hr, one_mul, abs_of_nonneg hx.1] at he
      exact (bound_op _ _ _ _).trans (mul_le_mul_of_nonneg_left he hK.le)
    rcases le_total 0 t with h|h
    · simpa [abs_of_nonneg h] using aux 1 (by norm_num) t h
    simpa [abs_of_nonpos h] using aux (-1) (by norm_num) (-t) (neg_nonneg.mpr h)

private theorem geometric : Summable (fun n : ℕ => (1/2:ℝ)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem summ (t : ℝ) : Summable (fun n => step q ρ n t) :=
  .of_norm_bounded (geometric.mul_right (exp (2*K q ρ * |t|))) (fun n => step_bound q ρ n t)

private def series (t : ℝ) := ∑' n, step q ρ n t

private theorem series_d (t : ℝ) : HasDerivAt (series q ρ) (op q ρ t (series q ρ t)) t := by
  let R := |t|+1
  have hK := Kpos q ρ
  let m := fun n : ℕ => (1/2:ℝ)^n * (2*K q ρ * exp (2*K q ρ*R))
  have hu : Summable m := geometric.mul_right _
  have hd : ∀ n : ℕ, ∀ y ∈ Ioo (-R) R, ‖derivStep q ρ n y‖ ≤ m n := by
    intro n y hy
    have hk : |y| ≤ R := abs_le.mpr ⟨hy.1.le,hy.2.le⟩
    cases n with
    | zero => simp only [derivStep, norm_zero, m]; positivity
    | succ n =>
      apply (bound_op q ρ y (step q ρ n y)).trans
      refine (mul_le_mul_of_nonneg_left (step_bound q ρ n y) hK.le).trans ?_
      unfold m
      rw [show (1/2:ℝ)^(n+1)*(2*K q ρ * exp (2*K q ρ*R)) =
          K q ρ * ((1/2:ℝ)^n * exp (2*K q ρ*R)) by ring]
      gcongr
  have ht : t ∈ Ioo (-R) R := abs_lt.mp (by unfold R; linarith)
  apply (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => step_d q ρ n y) hd ht (summ q ρ t) ht).congr_deriv
  have hs : Summable (fun n => derivStep q ρ n t) :=
    .of_norm_bounded hu (fun n => hd n t ht)
  rw [hs.tsum_eq_zero_add]
  simp only [derivStep, zero_add, series]
  exact ((op q ρ t).map_tsum (summ q ρ t)).symm

theorem exists_sol : Nonempty (Sol q ρ) := by
  have h0 : series q ρ 0 = (0,1) := by
    rw [series, (summ q ρ 0).tsum_eq_zero_add]
    simp [step]
  refine ⟨⟨fun t => (series q ρ t).1, fun t => (series q ρ t).2, by simp [h0], by simp [h0],
    fun t => ?_, fun t => ?_⟩⟩
  · exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (series_d q ρ t)
  · exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (series_d q ρ t)

variable {q ρ}

namespace Sol
variable (f : Sol q ρ)

theorem out_deriv (t : ℝ) : HasDerivAt f.out
    (((q*d t*f.w t : ℝ) : ℂ)*Complex.exp (-Complex.I*ρ*t)) t := by
  apply (((f.dv t).ofReal_comp.add ((f.dw t).ofReal_comp.const_mul (Complex.I*ρ))).mul
    (((hasDerivAt_id' t).ofReal_comp.const_mul (-Complex.I*ρ)).cexp)).congr_deriv
  push_cast
  simp only [Pi.add_apply]
  linear_combination -(ρ:ℂ)^2 * ↑(f.w t) * Complex.exp (-Complex.I*ρ*t) * Complex.I_sq

theorem out_norm (t : ℝ) :
    ‖f.out t‖ = ‖(f.v t : ℂ) + Complex.I*ρ*f.w t‖ := by
  simp [out, Complex.norm_exp]

theorem w_bound (hρ : 0 < ρ) (t : ℝ) : |f.w t| ≤ ‖f.out t‖ / ρ := by
  rw [le_div_iff₀' hρ, out_norm]
  simpa [abs_mul, abs_of_pos hρ] using
    Complex.abs_im_le_norm ((f.v t : ℂ) + Complex.I*ρ*f.w t)

theorem v_bound (t : ℝ) : |f.v t| ≤ ‖f.out t‖ := by
  rw [out_norm]
  simpa using Complex.abs_re_le_norm ((f.v t : ℂ) + Complex.I*ρ*f.w t)

theorem d_le {t : ℝ} (ht : 1 ≤ t) : d t ≤ 1/t^2 := by
  have ht' : 0 < t := by linarith
  have h := Real.cosh_sq_sub_sinh_sq t
  have he : d t = 1 / cosh t ^ 2 := by
    rw [d, u, tanh_eq_sinh_div_cosh, div_pow]
    field_simp
    linarith
  rw [he]
  exact one_div_le_one_div_of_le (by positivity)
    ((pow_le_pow_left₀ ht'.le (self_le_sinh_iff.mpr ht'.le) 2).trans (by linarith))

theorem limit (hq : 0 < q) (hρ : 0 < ρ) : ∃ l : ℂ, Tendsto f.out atTop (𝓝 l) := by
  obtain ⟨l,hl,_⟩ := Transport.tail_limit (C:=q/ρ) (g:=f.out)
    (g':=fun t => ((q*d t*f.w t : ℝ) : ℂ)*Complex.exp (-Complex.I*ρ*t))
    (by positivity) (fun t _ => f.out_deriv t) (by
      intro t ht
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, norm_eq_abs,
        abs_mul, abs_mul, abs_of_pos hq, abs_of_pos (d_pos t)]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, neg_zero, zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one]
      calc
        _ ≤ q*(1/t^2)*(‖f.out t‖/ρ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (d_le ht) hq.le) (w_bound f hρ t)
            (abs_nonneg _) (by positivity)
        _ = _ := by ring)
  exact ⟨l,hl⟩

theorem bounded (hq : 0 < q) (hρ : 0 < ρ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |f.w t| ≤ C ∧ |f.v t| ≤ C := by
  obtain ⟨l,hl⟩ := f.limit hq hρ
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hl.norm.eventually
    (gt_mem_nhds (show ‖l‖ < ‖l‖+1 by linarith)))
  have hc : Continuous f.out := continuous_iff_continuousAt.mpr fun t => (f.out_deriv t).continuousAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.image_of_continuousOn (hc.norm.continuousOn (s:=Icc 0 A))).bddAbove
  let M := max B (‖l‖+1)
  refine ⟨max (M/ρ) M, fun t ht => ?_⟩
  have hm : ‖f.out t‖ ≤ M := by
    rcases le_total t A with ha | ha
    · exact le_max_of_le_left (hB ⟨t,⟨ht,ha⟩,rfl⟩)
    exact le_max_of_le_right (hA t ha).le
  exact ⟨le_max_of_le_left ((f.w_bound hρ t).trans (div_le_div_of_nonneg_right hm hρ.le)),
    le_max_of_le_right ((f.v_bound t).trans hm)⟩

end Sol
end Nilpotent.Legendre
