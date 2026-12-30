import Nilpotent.UVData

/-! # A controlled first correction to the incoming columns
On the real ray the phases have norm one. Each row of the corrected
variable has a primitive for its leading forcing, of order 1/t on the
incident speed block and of order 1/t² elsewhere.
-/
noncomputable section
namespace Nilpotent.Normal
open Complex Filter Matrix Set Topology

private theorem tail {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → E} {c : E} {n : ℕ} {K : ℝ} (hk : 0 ≤ K) (hn : 1 ≤ n)
    (h : Tendsto g atTop (𝓝 c))
    (d : ∀ᶠ t : ℝ in atTop, HasDerivAt g (g' t) t ∧ ‖g' t‖ ≤ K/t^(n+1)) :
    ∀ᶠ t : ℝ in atTop, ‖g t - c‖ ≤ K/t^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 d
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with a ha ha0
  rw [norm_sub_rev]
  refine le_of_tendsto ((h.sub_const (g a)).norm) ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  let F (t : ℝ) := K/a^n-K/t^n
  let k (t : ℝ) := n*K/t^(n+1)
  have hF (t : ℝ) (ht : a ≤ t) : HasDerivAt F (k t) t := by
    have hp := ha0.trans_le ht
    apply (((hasDerivAt_const t K).div ((hasDerivAt_id' t).pow n)
      (pow_ne_zero _ hp.ne')).const_sub (K/a^n)).congr_deriv
    unfold k
    have he : t^(n-1)*t = t^n := by rw [← pow_succ,Nat.sub_add_cancel hn]
    simp only [Pi.pow_apply,zero_mul,zero_sub,neg_div,neg_neg,mul_one]
    field_simp
    ring_nf
    rw [pow_mul];linear_combination K*t^n*he
  have hd (t : ℝ) (ht : a ≤ t) := hN t (ha.trans ht)
  have hB (t : ℝ) (ht : t ∈ Ico a b) : ‖g' t‖ ≤ k t := by
    have hp := ha0.trans_le ht.1
    exact (hd t ht.1).2.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left hk (by exact_mod_cast hn)) (by positivity))
  have he : ‖g b - g a‖ ≤ F b :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (fun t ht => ((hd t ht.1).1.sub_const _).continuousAt.continuousWithinAt)
      (fun t ht => ((hd t ht.1).1.sub_const _).hasDerivWithinAt)
      (by simp [F]) (fun t ht => (hF t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hF t ht.1).hasDerivWithinAt) hB (right_mem_Icc.mpr hb)
  have := ha0.trans_le hb
  exact he.trans (sub_le_self _ (by positivity))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d ν : ι → ℝ} {B C : Matrix ι ι ℂ} {x : ℂ → ι → ℂ} {p : ι → ℂ}
    {j : ι} {a : ℂ}

def wave (d ν : ι → ℝ) (i : ι) (t : ℝ) := exp (I*d i*t-I*ν i*Incoming.τ t)

omit [Fintype ι] [DecidableEq ι] in
theorem wave_norm (d ν : ι → ℝ) (i : ι) {t : ℝ} (ht : 0 < t) : ‖wave d ν i t‖ = 1 := by
  rw [wave,norm_exp]
  simp [Incoming.τpos ht]

omit [Fintype ι] [DecidableEq ι] in
theorem weight_inv (d ν : ι → ℝ) (i : ι) (t : ℝ) : weight d ν 0 t i * wave d ν i t = 1 := by
  simp only [weight,wave,← exp_add]
  simp

omit [Fintype ι] [DecidableEq ι] in
theorem weight_one (d ν : ι → ℝ) (i : ι) {t : ℝ} (ht : 0 < t) : ‖weight d ν 0 t i‖ = 1 := by
  simpa only [norm_mul,wave_norm d ν i ht,mul_one,norm_one] using
    congrArg norm (weight_inv d ν i t)

omit [DecidableEq ι] in
theorem weighted (d ν : ι → ℝ) (B : Matrix ι ι ℂ) (x : ℂ → ι → ℂ) (i : ι) (t : ℝ) :
    wave d ν i t * Y d ν B 0 x t i = T d B t (x t) i := by
  rw [show Y d ν B 0 x t i = weight d ν 0 t i * T d B t (x t) i by rw [Y,weight,← mul_assoc],
    ← mul_assoc,mul_comm (wave ..),weight_inv,one_mul]

theorem real_dY (hb : block d ν B) (hx : Sol d B C x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => Y d ν B 0 x s) (dY d ν B C 0 x t) t := by
  have hs : -I*(t:ℂ) ∈ slitPlane := by simp [mem_slitPlane_iff];linarith
  simpa only [one_smul] using! (Y_deriv hb hx 0 hs).scomp t (hasDerivAt_id' (t:ℂ)).comp_ofReal

theorem first_rate (hb : block d ν B) (hx : Sol d B C x) (hp : asym d ν B x p) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ᶠ t : ℝ in atTop, ‖x t‖ ≤ m ∧ ‖Y d ν B 0 x t - p‖ ≤ m/t := by
  let R := control d ν B C 0
  let U := ‖p‖ + 1
  let m := 2 * Real.exp (margin d ν 0) * U
  have hr : 0 ≤ R := control_nonneg _ _ _ _ _
  have hu : 0 < U := by unfold U; positivity
  have hm : 0 ≤ m := by unfold m; positivity
  have he : ∀ᶠ t : ℝ in atTop, 0 < t ∧ radius d B ≤ ‖(t:ℂ)‖ ∧ ‖Y d ν B 0 x t‖ ≤ U := by
    filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (radius d B),
      hp.norm.eventually (gt_mem_nhds (show ‖p‖ < U by unfold U; linarith))] with t ht hv hw
    exact ⟨ht,by rwa [norm_real,Real.norm_eq_abs,abs_of_pos ht],hw.le⟩
  have htail := tail (n:=1) (K:=R*U) (g':=fun t : ℝ => dY d ν B C 0 x t)
    (by positivity) le_rfl hp (by
      filter_upwards [he] with t ht
      have hs : -I*(t:ℂ) ∈ slitPlane := by simp [mem_slitPlane_iff];linarith [ht.1]
      obtain ⟨v,hv,h⟩ := estimate hb hx 0 hs ht.2.1 (H:=0) (by simp)
      rw [hv.unique (Y_deriv hb hx 0 hs),norm_real,Real.norm_eq_abs,abs_of_pos ht.1] at h
      refine ⟨real_dY hb hx ht.1,h.trans ?_⟩
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left ht.2.2 (div_nonneg hr (sq_nonneg _)))
  refine ⟨m+R*U,by positivity,?_⟩
  filter_upwards [he,htail] with t ht hv
  rw [pow_one] at hv
  refine ⟨(recover d ν B 0 x ht.2.1 (H:=0) (by simp)).trans ?_,
    hv.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hm) ht.1.le)⟩
  exact (mul_le_mul_of_nonneg_left ht.2.2 (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))

theorem first_column (hb : block d ν B) (hx : Sol d B C x)
    (hp : asym d ν B x (Pi.single j a)) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ᶠ t : ℝ in atTop, ‖x t‖ ≤ m ∧
      ‖x t - wave d ν j t • (Pi.single j a : ι → ℂ)‖ ≤ m/t := by
  obtain ⟨m,hm,h⟩ := first_rate hb hx hp
  refine ⟨m+‖op (K d B)‖*m,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with t ht h0
  refine ⟨ht.1.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  have he : ‖T d B t (x t) - wave d ν j t • (Pi.single j a : ι → ℂ)‖ ≤ m/t := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hq := (norm_le_pi_norm _ i).trans ht.2
    have e : wave d ν i t * (Pi.single j a : ι → ℂ) i =
        wave d ν j t * (Pi.single j a : ι → ℂ) i := by rw [Pi.single_apply];split <;> simp_all
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← weighted,← e,← mul_sub,norm_mul,
      wave_norm _ _ _ h0,one_mul]
    exact hq
  rw [add_div]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (T d B t (x t)) _).trans
  rw [add_comm]
  apply add_le_add he
  rw [norm_sub_rev,T,add_sub_cancel_left,norm_smul,norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos h0,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((op_le ..).trans (mul_le_mul_of_nonneg_left ht.1
    (norm_nonneg _))) (by positivity)

def gap (d : ι → ℝ) (i j : ι) := I*d j - I*d i
def first (d ν : ι → ℝ) (i j : ι) (u : ℂ) :=
  if d i = d j then u/(gap ν i j - 1) else 0
def second (d : ι → ℝ) (i j : ι) (u : ℂ) :=
  if d i = d j then 0 else u/gap d i j
def beat (d ν : ι → ℝ) (i j : ι) (t : ℝ) := weight d ν 0 t i * wave d ν j t
def primitive (d ν : ι → ℝ) (i j : ι) (u : ℂ) (t : ℝ) :=
  beat d ν i j t * (first d ν i j u/t + second d i j u/(t:ℂ)^2)

omit [Fintype ι] [DecidableEq ι] in
theorem algebra (d ν : ι → ℝ) (i j : ι) (u : ℂ) :
    gap d i j * first d ν i j u = 0 ∧
    (gap ν i j - 1)*first d ν i j u + gap d i j*second d i j u = u := by
  by_cases h : d i = d j
  · have hn : gap ν i j - 1 ≠ 0 := by
      intro e
      have k := congrArg Complex.re e
      norm_num [gap] at k
    simp [first,second,h,show gap d i j = 0 by simp [gap,h]]; field_simp
  have hn : gap d i j ≠ 0 := sub_ne_zero.mpr (fun e =>
    h (ofReal_injective (mul_left_cancel₀ I_ne_zero e.symm)))
  simp [first,second,h]; field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem beat_deriv (d ν : ι → ℝ) (i j : ι) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (beat d ν i j) ((gap d i j + gap ν i j*(t:ℂ)⁻¹)*beat d ν i j t) t := by
  have e : beat d ν i j = fun x : ℝ =>
      exp (gap d i j*x - gap ν i j*Incoming.τ x) := by
    funext x
    simp only [beat,weight,wave,← exp_add,gap]
    congr 1
    push_cast
    ring
  rw [e]
  have hs : -I*(t:ℂ) ∈ slitPlane := by simp [mem_slitPlane_iff];linarith
  have h := (((hasDerivAt_id' (t:ℂ)).const_mul (gap d i j)).sub
    ((Incoming.τder hs).const_mul (gap ν i j))).cexp
  simpa only [mul_one,mul_neg,sub_neg_eq_add,mul_comm (exp _)] using! h.comp_ofReal

omit [Fintype ι] [DecidableEq ι] in
theorem primitive_deriv (d ν : ι → ℝ) (i j : ι) (u : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (primitive d ν i j u)
      (beat d ν i j t * ((t:ℂ)⁻¹^2*u + (t:ℂ)⁻¹^3*((gap ν i j-2)*second d i j u))) t := by
  have hz : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have h1 := ((hasDerivAt_const (t:ℂ) (first d ν i j u)).div (hasDerivAt_id' (t:ℂ)) hz).comp_ofReal
  have h2 := ((hasDerivAt_const (t:ℂ) (second d i j u)).div ((hasDerivAt_id' (t:ℂ)).pow 2)
    (pow_ne_zero _ hz)).comp_ofReal
  apply ((beat_deriv d ν i j ht).mul (h1.add h2)).congr_deriv
  simp only [Pi.pow_apply,Pi.add_apply,Pi.div_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  obtain ⟨ha,hb⟩ := algebra d ν i j u
  field_simp
  linear_combination beat d ν i j t * (t:ℂ)^2 * ha + beat d ν i j t * (t:ℂ) * hb

omit [Fintype ι] [DecidableEq ι] in
theorem beat_norm (d ν : ι → ℝ) (i j : ι) {t : ℝ} (ht : 0 < t) :
    ‖beat d ν i j t‖ = 1 := by rw [beat,norm_mul,wave_norm _ _ _ ht,weight_one _ _ _ ht,mul_one]

omit [Fintype ι] [DecidableEq ι] in
theorem primitive_zero (d ν : ι → ℝ) (i j : ι) (u : ℂ) :
    Tendsto (primitive d ν i j u) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero (𝕜:=ℝ)
  have e := (h.ofReal.const_mul (first d ν i j u)).add
    ((h.ofReal.pow 2).const_mul (second d i j u))
  simp at e
  rw [tendsto_zero_iff_norm_tendsto_zero]
  rw [← norm_zero (E:=ℂ)]
  apply e.norm.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [primitive,norm_mul (beat ..),beat_norm _ _ _ _ ht,one_mul,
    div_eq_mul_inv]

theorem rem_lead (d ν : ι → ℝ) (B C : Matrix ι ι ℂ) (i j : ι) (a : ℂ)
    {t m : ℝ} {y : ι → ℂ} (ht : 0 < t) (hy : ‖y‖ ≤ m)
    (h : ‖y - wave d ν j t • (Pi.single j a : ι → ℂ)‖ ≤ m/t) :
    ‖rem d ν B C t y i - wave d ν j t * (R₂ d ν B C i j * a)‖ ≤
      (‖op (R₂ d ν B C)‖*m + ‖op (K d B * C)‖*m)/t := by
  have h₁ := (norm_le_pi_norm _ i).trans ((op_le (R₂ d ν B C) _).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
  have h₂ := (norm_le_pi_norm _ i).trans ((op_le (K d B * C) _).trans
    (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
  rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    show (R₂ d ν B C *ᵥ Pi.single j a) i = _ from dotProduct_single (R₂ d ν B C i) a j] at h₁
  rw [rem,Pi.add_apply,add_sub_right_comm,add_div,mul_div_assoc]
  apply (norm_add_le _ _).trans (add_le_add h₁ ?_)
  rw [Pi.smul_apply,norm_smul,norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos ht,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem corrected_tail (hb : block d ν B) (hx : Sol d B C x)
    (hp : asym d ν B x (Pi.single j a)) (i : ι) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ᶠ t : ℝ in atTop,
      ‖Y d ν B 0 x t i - primitive d ν i j (R₂ d ν B C i j*a) t -
        (Pi.single j a : ι → ℂ) i‖ ≤ m/t^2 := by
  obtain ⟨m,hm,hx'⟩ := first_column hb hx hp
  let u := R₂ d ν B C i j*a
  let z := (gap ν i j-2)*second d i j u
  let R := ‖op (R₂ d ν B C)‖*m + ‖op (K d B * C)‖*m
  have hr : 0 ≤ R := by unfold R;positivity
  have h := (tendsto_pi_nhds.mp hp i).sub (primitive_zero d ν i j u)
  rw [sub_zero] at h
  refine ⟨R+‖z‖,by positivity,tail (n:=2)
    (g':=fun t : ℝ => dY d ν B C 0 x t i - beat d ν i j t *
      ((t:ℂ)⁻¹^2*u + (t:ℂ)⁻¹^3*z)) (by positivity) (by decide) h ?_⟩
  filter_upwards [hx',eventually_gt_atTop (0:ℝ)] with t hy ht
  refine ⟨(hasDerivAt_pi.mp (real_dY hb hx ht) i).sub (primitive_deriv d ν i j u ht),?_⟩
  let e := rem d ν B C t (x t) i - wave d ν j t * u
  have he : ‖e‖ ≤ R/t := rem_lead d ν B C i j a ht hy.1 hy.2
  have eq : dY d ν B C 0 x t i - beat d ν i j t *((t:ℂ)⁻¹^2*u+(t:ℂ)⁻¹^3*z) =
      weight d ν 0 t i * (t:ℂ)⁻¹^2*e - beat d ν i j t * (t:ℂ)⁻¹^3*z := by
    unfold dY beat e
    ring
  rw [eq,add_div]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,norm_pow,norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos ht,weight_one _ _ _ ht,
    beat_norm _ _ _ _ ht,one_mul]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq
    field_simp;ring
  · exact le_of_eq (by field_simp;ring)

def correction (d ν : ι → ℝ) (B C : Matrix ι ι ℂ) (i j : ι) (a : ℂ) :=
  first d ν i j (R₂ d ν B C i j*a) - K d B i j*a

theorem expansion (hb : block d ν B) (hx : Sol d B C x)
    (hp : asym d ν B x (Pi.single j a)) (i : ι) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ᶠ t : ℝ in atTop, ‖x t i - wave d ν j t *
      ((Pi.single j a : ι → ℂ) i + correction d ν B C i j a/t)‖ ≤ m/t^2 := by
  obtain ⟨m,hm,h⟩ := first_column hb hx hp
  obtain ⟨r,hr,h'⟩ := corrected_tail hb hx hp i
  let u := R₂ d ν B C i j*a
  let p : ι → ℂ := Pi.single j a
  refine ⟨r+‖second d i j u‖+‖op (K d B)‖*m,by positivity,?_⟩
  filter_upwards [h,h',eventually_gt_atTop 0] with t ht hy h0
  let y := Y d ν B 0 x t i - primitive d ν i j u t - p i
  let e := (K d B *ᵥ (x t - wave d ν j t • p)) i
  have he : ‖e‖ ≤ ‖op (K d B)‖*(m/t) :=
    (norm_le_pi_norm _ i).trans ((op_le ..).trans
      (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)))
  have eq : x t i - wave d ν j t * (p i + correction d ν B C i j a/t) =
      wave d ν i t*y + wave d ν j t*(second d i j u/(t:ℂ)^2) - (t:ℂ)⁻¹*e := by
    have eu : wave d ν i t * p i = wave d ν j t * p i := by
      unfold p
      rw [Pi.single_apply];split <;> simp_all
    have ew : wave d ν i t * beat d ν i j t = wave d ν j t := by
      rw [beat,← mul_assoc,mul_comm _ (weight ..),weight_inv,one_mul]
    have ec : correction d ν B C i j a = first d ν i j u - K d B i j*a := rfl
    unfold y e
    rw [mul_sub,mul_sub,weighted,primitive,← mul_assoc,ew,eu,T,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      show (K d B *ᵥ p) i = K d B i j*a from dotProduct_single (K d B i) a j,ec]
    ring
  rw [eq,add_div,add_div]
  apply (norm_sub_le _ _).trans
  apply add_le_add ((norm_add_le _ _).trans ?_) ?_
  · simp only [norm_mul,wave_norm _ _ _ h0,one_mul,norm_div,norm_pow,norm_real,
      Real.norm_eq_abs,abs_of_pos h0]
    exact add_le_add hy le_rfl
  · rw [norm_mul,norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos h0]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by field_simp)

end Nilpotent.Normal
