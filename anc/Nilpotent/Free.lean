import Nilpotent.Fock

/-! # Exact decoupled branch of (5.9)
Projection on the clock commutes with the evolution at zero mixing. Matching
the projected incoming data determines its entire solution, including its norm.
-/
noncomputable section
namespace Nilpotent.Incoming
open Complex Frobenius Frobenius.Modes Dynamics Reflection Filter Topology

def clockOnly (X : V) : V := ![X 0, 0, X 2, 0]
def freeZ (t : ℝ) := (Real.exp (-t) : ℂ)
def freeField (a : ℂ) (t : ℝ) : V :=
  ![a*(freeZ t+I)*exp (I*freeZ t), 0, -a*I*freeZ t^2*exp (I*freeZ t), 0]

variable {m : ℝ}

theorem project_free {X : ℝ → V} (hx : EL 1 m 0 1 (pack X)) :
    EL 1 m 0 1 (pack (fun t => clockOnly (X t))) := by
  rw [el_iff_motion] at *
  intro t
  have h := hx t
  simp [pack, clockOnly] at h ⊢
  exact ⟨h.1, hasDerivAt_const _ _, h.2.2.1, hasDerivAt_const _ _⟩

theorem free_sol (a : ℂ) : EL 1 m 0 1 (pack (freeField a)) := by
  rw [el_iff_motion]
  intro t
  have hd : HasDerivAt freeZ (-freeZ t) t := by
    apply (hasDerivAt_id' t).neg.exp.ofReal_comp.congr_deriv
    simp [freeZ]
  have he := (hd.const_mul I).cexp
  have hz : 1 / scale 1 t = freeZ t := by simp [freeZ,scale, Real.exp_neg]
  simp only [pack, freeField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, ofReal_zero, ofReal_one, zero_mul, add_zero, sub_zero, mul_zero, hz]
  norm_num
  refine ⟨?_,hasDerivAt_const t _, ?_,hasDerivAt_const t _⟩
  · apply (((hd.add_const I).const_mul a).fun_mul he).congr_deriv
    linear_combination -a * exp (I * freeZ t) * freeZ t * I_sq
  apply (((hd.pow 2).const_mul (a*I)).fun_mul he).neg.congr_deriv
  norm_num
  linear_combination a * exp (I * freeZ t) * freeZ t^3 * I_sq

theorem free_F (a : ℂ) {x : ℝ} (hx : 0 < x) (j i : J) :
    F 0 (↑(-Real.log x)) (freeField a (-Real.log x)) j i =
    if j = 0 then a * (2 + 2*I*(x:ℂ)⁻¹ - ((x:ℂ)⁻¹)^2)
    else a * exp (2*I*x) * ((x:ℂ)⁻¹)^2 := by
  have h1 : freeZ (-Real.log x) = x := by simp [freeZ,Real.exp_log hx]
  have h2 : Z (↑(-Real.log x)) = x := by simp [Z,← ofReal_exp,Real.exp_log hx]
  have h3 : exp (2*↑(-Real.log x)) = ((x:ℂ)⁻¹)^2 := by
    rw [two_mul, exp_add, ← ofReal_exp, Real.exp_neg, Real.exp_log hx, ofReal_inv, sq]
  have hn := ofReal_ne_zero.mpr hx.ne'
  simp only [F,phase,B,Incoming.a,w,v,freeField,h1,h2,ofReal_zero,mul_zero,zero_div,add_zero,
    sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    exp_add,h3]
  fin_cases j
  · simp [b,s,exp_neg]
    have := exp_ne_zero (I*x)
    field_simp
    linear_combination -a * ((x:ℂ)^2 - 1) * I_sq
  · norm_num [b,s]
    rw [show 2*I*x = I*x + I*x by ring, exp_add]
    field_simp
    linear_combination a * ((x:ℂ)^2 - 1) * I_sq


def freeIncoming : Data := fun j _ => if j=0 then ↑(Real.sqrt 2) else 0

theorem limit_free :
    Tendsto (fun x : ℝ => F 0 (↑(-Real.log x))
      (freeField (↑(Real.sqrt 2)/2) (-Real.log x))) atTop (𝓝 freeIncoming) := by
  have hi : Tendsto (fun x : ℝ => (x:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).ofReal
  rw [tendsto_pi_nhds]
  intro j
  rw [tendsto_pi_nhds]
  intro i
  by_cases h : j = 0
  · have hl := ((((hi.const_mul (2*I)).const_add 2).sub (hi.pow 2)).const_mul
      (↑(Real.sqrt 2)/2 : ℂ))
    have hx : (↑(Real.sqrt 2)/2 : ℂ)*(2 + 2*I*0 - 0^2) = freeIncoming j i := by
      simp [freeIncoming,h]
    rw [hx] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [free_F _ hx, ite_eq_left h]
  have hz : Tendsto (fun x : ℝ => (x:ℂ)⁻¹ ^2) atTop (𝓝 0) := by simpa using hi.pow 2
  have hb : IsBoundedUnder (· ≤ ·) atTop
      ((fun z : ℂ => ‖z‖) ∘ (fun x : ℝ => exp (2*I*x))) := by
    apply isBoundedUnder_of_eventually_le (a:=1)
    filter_upwards with x
    simp [norm_exp]
  have ht := (hz.zero_mul_isBoundedUnder_le hb).const_mul (↑(Real.sqrt 2)/2 : ℂ)
  rw [mul_zero, show (0:ℂ) = freeIncoming j i by simp [freeIncoming,h]] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [free_F _ hx, ite_eq_right h]
  ring

theorem clockOnly_F (t : ℂ) (X : V) (j i : J) :
    F 0 t (clockOnly X) j i = (F 0 t X j 0 + F 0 t X j 1)/2 := by
  norm_num [F,B,w,v,clockOnly,phase,b,s,Incoming.a]
  ring

theorem projected_free {M : Modes 1 m 0 1} {c : V} {j : J} (hi : Asym M c (bd j)) :
    Tendsto (fun x : ℝ => F 0 (↑(-Real.log x)) (clockOnly (M.combo (-Real.log x) c)))
      atTop (𝓝 freeIncoming) := by
  rw [tendsto_pi_nhds]
  intro a
  rw [tendsto_pi_nhds]
  intro i
  have he := tendsto_pi_nhds.mp hi a
  have ht := ((tendsto_pi_nhds.mp he 0).add (tendsto_pi_nhds.mp he 1)).div_const 2
  rw [show (bd j a 0 + bd j a 1) / 2 = freeIncoming a i by
    fin_cases j <;> fin_cases a <;> norm_num [bd,freeIncoming]] at ht
  exact ht.congr fun x => (clockOnly_F _ _ _ _).symm

theorem frozen_free (M : Modes 1 m 0 1) (hm : 9*(1:ℝ)^2/4 < m+0^2)
    {c : V} {j : J} (hi : Asym M c (bd j)) : c 0 = ↑(Real.sqrt 2)/2 * I := by
  obtain ⟨p,hp,_⟩ := M.complete one_pos hm (project_free (M.combo_sol one_pos c))
  obtain ⟨q,hq,_⟩ := M.complete one_pos hm (free_sol (↑(Real.sqrt 2)/2))
  have hp' : Asym M p freeIncoming := by simp_rw [Asym,hp]; exact projected_free hi
  have hq' : Asym M q freeIncoming := by simp_rw [Asym,hq]; exact limit_free
  have he := (exists_unique M hm _).unique hp' hq'
  have hφ (t : ℝ) : M.combo t c 0 =
      ↑(Real.sqrt 2)/2 * (freeZ t+I)*exp (I*freeZ t) := by
    exact congrFun (((hp t).symm.trans (congrArg (M.combo t) he)).trans (hq t)) 0
  have hx : Tendsto freeZ atTop (𝓝 0) := by
    simpa only [freeZ,ofReal_zero] using! Real.tendsto_exp_neg_atTop_nhds_zero.ofReal
  have hl := ((hx.add_const I).const_mul (↑(Real.sqrt 2)/2 : ℂ)).mul ((hx.const_mul I).cexp)
  simp only [zero_add, mul_zero, Complex.exp_zero, mul_one] at hl
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp (M.combo_limit one_pos c) 0) (hl.congr fun t => (hφ t).symm)

theorem free_power (M : Modes 1 m 0 1) (hm : 9*(1:ℝ)^2/4 < m+0^2)
    (c : J → V) (hi : ∀ i, Asym M (c i) (bd i)) :
    mass (row c 0) = Signals.R (mu 1 m 0) 0 := by
  have hw (x : ℝ) : Vertical.weight (-x) = Vertical.weight x := by
    rw [Vertical.weight, Vertical.weight, neg_div, Vertical.evenW]
  rw [Signals.R, zero_add, zero_sub, hw, ← sq,
    div_self (pow_ne_zero _ (Vertical.wpos _).ne')]
  simp [mass, row, Fin.sum_univ_two, frozen_free M hm (hi 0), frozen_free M hm (hi 1),
    Real.sq_sqrt, div_pow]
  norm_num

end Nilpotent.Incoming
