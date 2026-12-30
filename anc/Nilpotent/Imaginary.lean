import Nilpotent.Power
import Nilpotent.Vacuum
import Nilpotent.Axis
import Nilpotent.Growth

noncomputable section
namespace Nilpotent.Legendre
open Filter Complex Frobenius Incoming
open scoped Topology
variable {m ρ : ℝ} (M : Modes 1 m ρ 1) (c : V)

def dataY (y : ℝ) := Real.exp y • G ρ y (Incoming.wave M c) (point 0 y)

lemma ylimit (hi : Asym M c (bd 1)) : Tendsto (dataY M c) atTop (𝓝 (bd 1)) := by
  have hx := wave_sol M c
  have r := (ray_iff M c (bd 1)).mpr hi
  have u : ∀ j, s j ≠ 1 → bd 1 j = 0 := by
    intro j hj; fin_cases j
    · exact False.elim (hj (by simp [s]))
    · ext; simp [bd]
  have hlim : Tendsto (fun y : ℝ => Real.pi*control m ρ 0/y) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _
  have hzero : Tendsto (fun y : ℝ => (Real.pi*control m ρ 0/y)/(1-Real.pi*control m ρ 0/y)
      * ‖bd 1‖) atTop (𝓝 0) := by
    simpa using (hlim.div (hlim.const_sub 1) (by norm_num)).mul_const ‖bd 1‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hzero
  filter_upwards [eventually_ge_atTop 1,hlim.eventually (gt_mem_nhds zero_lt_one)] with y hy hq
  have hy' : 0 < y := by linarith
  choose d hd he using along hx y hy
  obtain ⟨p,_,hp,_,hb⟩ := Transport.horizontal (ctrl_nn m ρ 0) hy' hd he
  have e : p = Triangular.weight s y (bd 1) :=
    tendsto_nhds_unique hp (up hx hy' (.inl rfl) r)
  rw [Triangular.weight_eq s _ _ u,one_mul] at e
  have h := mul_le_mul_of_nonneg_left ((hb hq).1 0) (Real.exp_pos y).le
  rw [e,← Real.norm_of_nonneg (Real.exp_pos y).le,← norm_smul, smul_sub,smul_smul,
    Real.norm_of_nonneg (Real.exp_pos y).le,← Real.exp_add,add_neg_cancel,Real.exp_zero,
    one_smul,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_neg] at h
  apply h.trans_eq
  have hn := (Real.exp_pos y).ne'
  field_simp

def P (ρ y : ℝ) := (mul ρ y)⁻¹
def T (j i : J) (y : ℝ) := P ρ y * Incoming.B ρ (τ (y*I)) (axis M c y) j i / (y*I)^2
def phaseY (ρ : ℝ) (i : J) (y : ℝ) := exp (-(a ρ i*τ (y*I))) / boost (-ρ) y

lemma ty {y : ℝ} (hy : 0 < y) : τ (y*I) = -↑(Real.log y)-Real.pi/2*I := by
  rw [τ,show -I*(y * I) = y by linear_combination -(y:ℂ) * I_sq,← ofReal_log hy.le]

lemma T_eq (j i : J) {y : ℝ} (hy : 0 < y) : T M c j i y = dataY M c y j i * phaseY ρ i y := by
  have hn := mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero
  have h2 : exp (2*τ (y*I)) = ((y*I)^2)⁻¹ := by
    conv_rhs => rw [← Zτ hn,Z,sq,← exp_add,← exp_neg]
    congr 1; ring
  have he : ↑(-(s j*y)) + (-b j*(y*I) + a ρ i*τ (y*I) + 2*τ (y*I)) =
      a ρ i*τ (y*I) + 2*τ (y*I) := by
    unfold b; push_cast; linear_combination -(s j:ℂ)*y*I_sq
  simp only [dataY,Pi.smul_apply,real_smul,G,rescale,F,point,ofReal_zero,zero_add,phase,
      Zτ hn,phaseY,Incoming.wave,T,axis,P,mul,Real.exp_neg,ofReal_inv]
  rw [← mul_assoc (exp _) (exp _),← exp_add,he,exp_add,h2,exp_neg]
  have hne := exp_ne_zero (a ρ i*τ (y*I))
  field_simp

lemma phase_one {y : ℝ} (hy : 0 < y) : phaseY ρ 1 y = D ρ := by
  rw [phaseY,ty hy,boost,wave,← exp_sub,D,Real.log_mul (by norm_num) hy.ne']
  congr 1
  norm_num [a,b,s]
  linear_combination -ρ*Real.pi/4 * I_sq

lemma tl (hi : Asym M c (bd 1)) (j i : J) :
    Tendsto (T M c j i) atTop (𝓝 (bd 1 j i * D ρ)) := by
  have hd := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (ylimit M c hi) j) i
  by_cases e : i = 1
  · subst i
    apply (hd.mul_const (D ρ)).congr'
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [T_eq M c j 1 hy,phase_one hy]
  have ez : bd 1 j i = 0 := by simp [bd,e]
  rw [ez,zero_mul]
  rw [ez] at hd
  apply (hd.zero_mul_isBoundedUnder_le (g:=phaseY ρ i) _).congr'
  · filter_upwards [eventually_gt_atTop 0] with y hy
    rw [T_eq M c j i hy]
  apply isBoundedUnder_of_eventually_le (a:=Real.exp (-(s i *ρ*Real.pi/4)))
  filter_upwards [eventually_gt_atTop 0] with y hy
  simp only [Function.comp_apply]
  rw [phaseY,norm_div,boost_norm,div_one,norm_exp,ty hy]
  apply le_of_eq; congr 1
  simp [a,b];ring

def U (i : J) (y : ℝ) := (T M c 0 i y + T M c 1 i y)/2
def Vt (i : J) (y : ℝ) := -I*(T M c 0 i y - T M c 1 i y)/2

lemma ueq (i : J) {y : ℝ} (hy : 0 < y) :
    U M c i y = P ρ y * w i (axis M c y)/(y*I) := by
  have hn := ofReal_ne_zero.mpr hy.ne'
  unfold U T Incoming.B
  rw [Zτ (mul_ne_zero hn I_ne_zero)]
  norm_num [b,s]
  field_simp;ring

lemma veq (i : J) {y : ℝ} (hy : 0 < y) :
    Vt M c i y = P ρ y * (v i (axis M c y)+(1+a ρ i)*w i (axis M c y))/(y*I)^2 := by
  have hn := ofReal_ne_zero.mpr hy.ne'
  unfold Vt T Incoming.B
  norm_num [b,s]
  field_simp
  ring_nf
  simp [I_sq]

def amp (ρ : ℝ) (i : J) := bd 1 0 i * D ρ / 2

lemma fall {g : ℝ → ℂ} {z : ℂ} (h : Tendsto g atTop (𝓝 z)) :
    Tendsto (fun y => g y / y) atTop (𝓝 (0:ℂ)) := by
  have a := (continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  simpa only [Function.comp_def,ofReal_inv,ofReal_zero,mul_zero,div_eq_mul_inv] using h.mul a

lemma ul (hi : Asym M c (bd 1)) (i : J) :
    Tendsto (U M c i) atTop (𝓝 (amp ρ i)) := by
  have h := ((tl M c hi 0 i).add (tl M c hi 1 i)).div_const 2
  rw [show bd 1 1 i = 0 by simp [bd],zero_mul,add_zero] at h
  exact h

lemma vl (hi : Asym M c (bd 1)) (i : J) :
    Tendsto (fun y => P ρ y * v i (axis M c y) / (y:ℂ)^2) atTop (𝓝 (I*amp ρ i)) := by
  have h := (((tl M c hi 0 i).sub (tl M c hi 1 i)).const_mul (-I)).div_const 2
  rw [show bd 1 1 i = 0 by simp [bd],zero_mul,sub_zero] at h
  have hn := h.neg.sub ((fall (ul M c hi i)).const_mul (I*(1+a ρ i)))
  rw [mul_zero,sub_zero,neg_mul,neg_div,neg_neg,mul_div_assoc] at hn
  apply hn.congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  change -(Vt M c i y) - _ = _
  rw [veq M c i hy,ueq M c i hy,mul_pow,I_sq]
  have n := ofReal_ne_zero.mpr hy.ne'
  field_simp
  ring

lemma xyz (hi : Asym M c (bd 1)) :
    Tendsto (fun y => P ρ y * X ρ y (axis M c y)) atTop (𝓝 (coeff ρ)) ∧
    Tendsto (fun y => P ρ y * Y y (axis M c y)) atTop (𝓝 (-coeff ρ)) ∧
    Tendsto (fun y => P ρ y * Xp ρ y (axis M c y)) atTop (𝓝 (-coeff ρ)) ∧
    Tendsto (fun y => P ρ y * Yp y (axis M c y)) atTop (𝓝 (coeff ρ)) := by
  have u := ul M c hi
  have t := vl M c hi
  have hφ : Tendsto (fun y => P ρ y * axis M c y 0 / y) atTop (𝓝 (coeff ρ)) := by
    have h := (((u 0).add (u 1)).const_mul I).div_const 2
    convert h.congr' _ using 1
    · norm_num [amp,bd,coeff];ring
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [ueq M c _ hy,ueq M c _ hy]
    norm_num [w,b,s]
    have n := ofReal_ne_zero.mpr hy.ne'
    field_simp;ring
  have hσ : Tendsto (fun y => P ρ y * Y y (axis M c y)) atTop (𝓝 (-coeff ρ)) := by
    have h := (((u 1).sub (u 0)).const_mul (-I)).div_const 2
    convert h.congr' _ using 1
    · norm_num [amp,bd,coeff];ring
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [ueq M c _ hy,ueq M c _ hy]
    norm_num [Y,w,b,s]
    have n := ofReal_ne_zero.mpr hy.ne'
    field_simp
    ring_nf
    simp [I_sq]
  have hx : Tendsto (fun y => P ρ y * X ρ y (axis M c y)) atTop (𝓝 (coeff ρ)) := by
    have h := (((t 0).add (t 1)).div_const 2).add ((fall hσ).const_mul (I*ρ))
    convert h.congr' _ using 1
    · norm_num [amp,bd,coeff];ring
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [X_eq]
    norm_num [Y,v,b,s]
    have n := ofReal_ne_zero.mpr hy.ne'
    field_simp
    ring
  refine ⟨hx,hσ,?_,?_⟩
  · have h := (fall hx).sub hφ
    rw [zero_sub] at h
    apply h.congr
    intro y; unfold Xp;ring
  · have h := (((t 1).sub (t 0)).div_const 2).sub (fall hσ)
    convert h.congr' _ using 1
    · norm_num [amp,bd,coeff];ring
    filter_upwards [eventually_gt_atTop 0] with y hy
    norm_num [Yp,v,b,s]
    have n := ofReal_ne_zero.mpr hy.ne'
    field_simp
    ring_nf
    simp [I_sq]
    ring
end Nilpotent.Legendre
