import Nilpotent.CCR

/-! # Observable versus the leading smooth signal for the unit-speed pair
Cosmic time in units H = k = 1, so z = exp(-t).
The two errors are explicit bounds valid for all t ≥ 0.
-/
noncomputable section
namespace Nilpotent.Frobenius.Modes
open Nilpotent.Dynamics Nilpotent.Reflection Complex Filter Topology
open scoped ComplexConjugate Real

variable {ρ t m : ℝ} (M : Modes 1 m ρ 1) (c : Fin 2 → V)

def mixedSignal (s : ℝ) :=
  (∑ i, c i 0 * conj ((M.combo s (c i)) 1)) / ↑(mass (row c 0))

def coef (c : Fin 2 → V) (j : Fin 4) :=
  innerRow (row c 0) (row c j) / ↑(mass (row c 0))

def oscillatory (s : ℝ) := coef c 2 * conj (M.U s 1) + conj (coef c 2) * M.U s 1

variable (hm : 9*(1:ℝ)^2/4 < m+ρ^2)
    (hx : ∀ i j, W 1 ρ t (star (M.combo t (c i))) (M.combo t (c j)) =
      if i=j then -2*I else 0)
    (hy : ∀ i j, W 1 ρ t (M.combo t (c i)) (M.combo t (c j)) = 0)

include hm hx hy in
theorem decomposition (s : ℝ) :
    M.mixedSignal c s = M.F s 1 + coef c 1 * M.P s 1 + M.oscillatory c s := by
  have hn := ofReal_ne_zero.mpr (M.power_pos c hm hx hy).ne'
  have h : conj (coef c 2) = coef c 3 := by
    unfold coef
    rw [map_div₀,M.mixed c hm hx hy,conj_ofReal,star_def,starRingEnd_self_apply]
  have a : conj (M.F s 1) = M.F s 1 := congrFun (M.realF one_pos hm s) 1
  have b : conj (M.P s 1) = M.P s 1 := congrFun (M.realP one_pos hm s) 1
  have d : conj (M.D s 1) = M.U s 1 := by
    rw [← M.starU,Pi.star_apply,star_def,starRingEnd_self_apply]
  rw [mixedSignal,oscillatory,h,coef,coef,coef]
  simp only [Fin.sum_univ_two,combo,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,map_add,map_mul,a,b,d]
  field_simp
  rw [← innerRow_self]
  simp only [innerRow_sum,Fin.sum_univ_two,row]
  ring

include hm hx hy in
theorem amplitude_sq :
    ‖coef c 2‖^2 = ‖innerRow (clockRow c) (row c 2)‖^2 / mass (row c 0) := by
  have hp := M.power_pos c hm hx hy
  have h : innerRow (clockRow c) (row c 2) =
      ↑((rms c)⁻¹) * innerRow (row c 0) (row c 2) := by
    simp only [innerRow_sum,Fin.sum_univ_two,clockRow,row]
    ring
  rw [h,coef,norm_div,norm_mul,mul_pow,div_pow,norm_real,norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs, inv_pow,rms, Real.sq_sqrt hp.le]
  field_simp

include hm in
theorem frozen_first : M.frozen 1 1 = -ρ / (↑(mu 1 m ρ)^2 + (1:ℂ)/4) := by
  have h (i : Fin 4) := congrFun (M.f.2.2 0) i
  have a := h 1
  have b := h 2
  have d := h 3
  norm_num [freq,dynamics,gradient,M.f.1] at a b d
  have hμ := congrArg ofReal (heavy_mu one_pos hm).2.1
  push_cast at hμ
  norm_num at hμ
  have hu : 0 < (mu 1 m ρ)^2 + 1/4 := by positivity
  have hn := ofReal_ne_zero.mpr hu.ne'
  push_cast at hn
  apply (eq_div_iff hn).mpr
  linear_combination d + (ρ:ℂ)*b + ((ρ:ℂ)^2+1)*a + M.frozen 1 1*hμ

def tail (v : ℕ → V) (l : ℕ) := ∑' n : ℕ, ‖v (n+l)‖

theorem frozen_tail {s : ℝ} (hs : 0 ≤ s) :
    ‖M.F s 1 - (Real.exp (-2*s):ℂ) * M.frozen 1 1‖ ≤
      Real.exp (-4*s) * tail M.frozen 2 := by
  have a := term_summable one_pos M.f.2 0 s
  have b := (summable_nat_add_iff 1).mpr a
  have d := (summable_nat_add_iff 2).mpr a.norm
  have sv : Summable M.frozen := by simpa [term] using term_summable one_pos M.f.2 0 0
  have sv' := (summable_nat_add_iff 2).mpr sv.norm
  have he : M.F s - M.frozen 0 - (Real.exp (-2*s):ℂ) • M.frozen 1 =
      ∑' n : ℕ, term 1 0 M.frozen (n+2) s := by
    rw [F,series,a.tsum_eq_zero_add,b.tsum_eq_zero_add]
    have h0 : term 1 0 M.frozen 0 s = M.frozen 0 := by simp [term,freq]
    have h1 : term 1 0 M.frozen (0+1) s = (Real.exp (-2*s):ℂ) • M.frozen 1 := by
      simp [term,freq]
    rw [h0,h1,add_sub_cancel_left,add_sub_cancel_left]
  have hc := norm_le_pi_norm
    (M.F s - M.frozen 0 - (Real.exp (-2*s):ℂ) • M.frozen 1) 1
  rw [Pi.sub_apply,Pi.sub_apply, Pi.smul_apply,smul_eq_mul,he, M.f.1] at hc
  simp only [Matrix.cons_val_one,Matrix.cons_val_zero,sub_zero] at hc
  apply hc.trans
  apply (norm_tsum_le_tsum_norm d).trans
  unfold tail
  rw [← sv'.tsum_mul_left]
  apply Summable.tsum_le_tsum _ d (sv'.mul_left _)
  intro n
  simp only [term,norm_smul,norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
    freq_re,zero_re,Nat.cast_add,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  nlinarith [show 0 ≤ (n:ℝ)*s by positivity]

theorem heavy_tail {s : ℝ} (hs : 0 ≤ s) :
    ‖M.U s 1 - exp (rate 1 (mu 1 m ρ)*s)‖ ≤ Real.exp (-7*s/2) * tail M.heavy 1 := by
  have hv := (norm_le_pi_norm (series 1 0 M.heavy s - M.heavy 0) 1).trans
    (error_bound one_pos M.h.2 hs)
  rw [Pi.sub_apply,M.h.1] at hv
  simp only [Matrix.cons_val, mul_one] at hv
  rw [U,factor one_pos M.h.2,Pi.smul_apply,smul_eq_mul,
    show ∀ a b : ℂ, a*b-a = a*(b-1) by intros; ring,norm_mul,norm_exp]
  apply (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans_eq
  rw [← mul_assoc, ← Real.exp_add]
  have he : (rate 1 (mu 1 m ρ)*s).re + -2*s = -7*s/2 := by
    simp [rate,div_ofNat_re]; ring
  rw [he]; rfl

def sinusoid (u s : ℝ) (a : ℂ) :=
  2*‖a‖ * Real.exp (-3*s/2) * Real.cos (-u*s-arg a)

theorem polar (u s : ℝ) (a : ℂ) :
    a*conj (exp (rate 1 u*s)) + conj a*exp (rate 1 u*s) = ↑(sinusoid u s a) := by
  rw [show conj a*exp (rate 1 u*s) = conj (a*conj (exp (rate 1 u*s))) by
    rw [map_mul,starRingEnd_self_apply],add_conj]
  have he : a*conj (exp (rate 1 u*s)) =
      ↑‖a‖ * ↑(Real.exp (-3*s/2)) * exp (↑(arg a + u*s) * I) := by
    rw [← exp_conj, show conj (rate 1 u*s) = ↑(-3*s/2:ℝ) + ↑(u*s)*I by
      simp [rate,map_ofNat];ring,exp_add,← ofReal_exp,ofReal_add,add_mul,exp_add]
    linear_combination -(↑(Real.exp (-3*s/2)) * exp (↑(u*s)*I)) * norm_mul_exp_arg_mul_I a
  rw [he,← ofReal_mul,re_ofReal_mul,exp_ofReal_mul_I_re,ofReal_inj,sinusoid,
    show -u*s-arg a = -(arg a + u*s) by ring,Real.cos_neg]
  ring

theorem oscillation_tail {s : ℝ} (hs : 0 ≤ s) :
    ‖M.oscillatory c s - ↑(sinusoid (mu 1 m ρ) s (coef c 2))‖ ≤
      2*‖coef c 2‖ * tail M.heavy 1 * Real.exp (-7*s/2) := by
  rw [oscillatory,← polar]
  have id (a x y : ℂ) : a*conj x+conj a*x-(a*conj y+conj a*y) =
      a*conj (x-y)+conj a*(x-y) := by rw [map_sub];ring
  rw [id]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_conj,norm_conj]
  linarith [mul_le_mul_of_nonneg_left (M.heavy_tail hs) (norm_nonneg (coef c 2))]

include hm hx hy in
theorem smooth_subtracted {s : ℝ} (hs : 0 ≤ s) :
    ‖M.mixedSignal c s - coef c 1 * M.P s 1 - M.oscillatory c s -
      (Real.exp (-2*s):ℂ) * (-ρ / (↑(mu 1 m ρ)^2 + (1:ℂ)/4))‖ ≤
      Real.exp (-4*s) * tail M.frozen 2 := by
  rw [M.decomposition c hm hx hy,← M.frozen_first hm,add_sub_right_comm,
    add_sub_cancel_right, add_sub_cancel_right]
  exact M.frozen_tail hs

def cutoff (u ρ A : ℝ) := (2*A*(u^2+1/4)/ρ)^2

theorem envelope {u ρ A : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ A) (s : ℝ) :
    ρ * Real.exp (-2*s) / (u^2+1/4) < 2*A * Real.exp (-3*s/2) ↔
    Real.exp (-s) < cutoff u ρ A := by
  have he : Real.exp (-2*s) = Real.exp (-s/2) * Real.exp (-3*s/2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hs : Real.exp (-s) = Real.exp (-s/2)^2 := by rw [sq,← Real.exp_add,add_halves]
  rw [he,hs,cutoff,sq_lt_sq₀ (by positivity) (by positivity)]
  field_simp

theorem asymptotic_cutoff {l : ℝ → ℝ}
    (hl : Tendsto (fun u => l u / (u^2 * Real.exp (π*u))) atTop (𝓝 1)) :
    Tendsto (fun u => cutoff u (l u) 1 / (4*Real.exp (-(2*π*u)))) atTop (𝓝 1) := by
  have hq : Tendsto (fun u : ℝ => u^2) atTop atTop :=
    tendsto_pow_atTop (by decide)
  have ha : Tendsto (fun u : ℝ => 1+(1/4)/u^2) atTop (𝓝 1) := by
    simpa using (hq.const_div_atTop (1/4)).const_add 1
  have h := (ha.div hl one_ne_zero).pow 2
  rw [div_one, one_pow] at h
  apply h.congr'
  have hn : ∀ᶠ u in atTop, 0 < l u / (u^2 * Real.exp (π*u)) :=
    hl.eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [hn,eventually_gt_atTop (0:ℝ)] with u he hu
  have hp := (div_pos_iff_of_pos_right (by positivity : 0 < u^2 * Real.exp (π*u))).mp he
  rw [Pi.div_apply,cutoff,Real.exp_neg,show 2*π*u = π*u+π*u by ring,Real.exp_add]
  field_simp
  ring
