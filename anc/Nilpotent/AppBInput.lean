import Nilpotent.AppBMode

/-! The two BD boundary conditions imply both of the limits needed at
the upper endpoint of the ray integral. -/
noncomputable section
namespace Nilpotent.AppB
open Matrix Complex General Channels Volterra Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A M : Matrix ι ι ℝ}
    (f : Flow A M 1) {x : V ι} {L : Matrix ι ι ℂ} {a : ι → ℝ} {i : ι}

omit [Fintype ι] [DecidableEq ι] in
lemma factor_cancel (a : ι → ℝ) {t : ℝ} (ht : 0 < t) (i : ι) :
    factor a t i * incident (fun _ => 1) a i t = 1 := by
  rw [factor,incident,← ofReal_log ht.le]
  simp only [ofReal_neg, ofReal_one, mul_one]
  rw [mul_assoc,←mul_assoc (exp _),←exp_add,show -I * ↑t - I * ↑(a i) * ↑(Real.log t) +
    (I * ↑t - I * ↑(a i) * -↑(Real.log t)) = 0 by ring,exp_zero,one_mul]
  field_simp

lemma factor_limit {u : ℝ → ι → ℂ} {b : ℂ}
    (ht : Tendsto (fun t : ℝ => L *ᵥ u t -
      Pi.single i (b*incident (fun _ => 1) a i t)) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ => strip L a t (u t)) atTop (𝓝 (b • Pi.single i (1:ℂ))) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have hb : IsBoundedUnder (· ≤ ·) atTop ((fun x => ‖x‖) ∘ (fun t : ℝ => factor a t j)) := by
    apply isBoundedUnder_of_eventually_le (a:=Real.sqrt 2)
    filter_upwards [eventually_gt_atTop 0] with t h
    rw [Function.comp_apply, factor,norm_mul,norm_exp,←ofReal_log h.le]
    simp [mul_re,mul_im,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hh := (tendsto_pi_nhds.mp ht j).zero_mul_isBoundedUnder_le hb
  have hlim := hh.add_const ((b • Pi.single i (1:ℂ)) j)
  rw [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with t h
  by_cases hij : j = i
  · subst j
    simp only [Pi.sub_apply,Pi.single_eq_same,Pi.smul_apply,smul_eq_mul,strip]
    linear_combination -b * factor_cancel a h i
  · simp [strip,Pi.single_eq_of_ne hij,mul_comm]

lemma boundary (hd : BD f (fun _ => 1) a L (Normal.D a) i x) :
    Tendsto (fun t : ℝ => w f x L a t) atTop (𝓝 (Pi.single i (1:ℂ))) ∧
    Tendsto (fun t : ℝ => w' f x L a t) atTop (𝓝 0) := by
  obtain ⟨q,r⟩ := Channels.asymptotic f (fun _ => zero_lt_one) hd
  have hq : Tendsto (fun t : ℝ => w f x L a t) atTop (𝓝 (Pi.single i (1:ℂ))) := by
    simpa only [one_smul] using! factor_limit (i:=i) (a:=a) (L:=L)
      (u:=fun t => f.q x t) (b:=1) (by simpa only [one_mul] using q)
  have hr := factor_limit (i:=i) (a:=a) (L:=L)
      (u:=fun t => f.r x t) (b:=I) (by simpa only [ofReal_one,mul_one] using r)
  exact ⟨hq,by simpa only [sub_self] using! hr.sub (hq.const_smul I)⟩

end Nilpotent.AppB
