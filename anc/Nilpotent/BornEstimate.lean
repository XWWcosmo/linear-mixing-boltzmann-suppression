import Nilpotent.Born
import Nilpotent.HighAxis
import Nilpotent.UVData

/-! A quadratic remainder for the finite-dimensional, nonresonant,
    zero-potential system on a fixed horizontal line. -/
noncomputable section
namespace Nilpotent.Born
open Complex Matrix Filter MeasureTheory Nilpotent.Normal
open Incoming (point slit pnorm)
open scoped Topology Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ι → ℝ} {B : Matrix ι ι ℂ} {X : ℂ → ι → ℂ}
  {t : ℝ} {p : ι → ℂ}

def gain (d : ι → ℝ) := Real.exp (margin d 0 2)
def cost (d : ι → ℝ) (B : Matrix ι ι ℂ) :=
  2 * gain d ^ 2 * (‖op (K d B)‖ * (1 + ‖op B‖))
def slow (d : ι → ℝ) (B : Matrix ι ι ℂ) (t : ℝ) :=
  |t| ≤ 1 ∧ |t| * ‖op (K d B)‖ ≤ 1/2 ∧ π * (|t| * cost d B) / 2 ≤ 1/2

omit [DecidableEq ι] in
theorem near (d : ι → ℝ) (B : Matrix ι ι ℂ) : ∀ᶠ t in 𝓝 0, slow d B t := by
  have ha : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := by simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).abs
  have hb := ha.mul_const ‖op (K d B)‖
  have hc := ((ha.mul_const (cost d B)).const_mul π).div_const 2
  simp only [zero_mul,mul_zero,zero_div] at hb hc
  filter_upwards [ha.eventually (gt_mem_nhds zero_lt_one),
    hb.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with t h₁ h₂ h₃
  exact ⟨le_of_lt h₁,le_of_lt h₂,le_of_lt h₃⟩

omit [DecidableEq ι] [Fintype ι] in
lemma scaleK (d : ι → ℝ) (B : Matrix ι ι ℂ) (t : ℝ) :
    K d ((t:ℂ) • B) = (t:ℂ) • K d B := by
  ext i j
  simp only [K,of_apply,Matrix.smul_apply,smul_eq_mul]
  split <;> ring

omit [DecidableEq ι] in
lemma scaled_op (B : Matrix ι ι ℂ) (t : ℝ) :
    ‖op ((t:ℂ) • B)‖ = |t| * ‖op B‖ := by
  have h : op ((t:ℂ) • B) = (t:ℂ) • op B := by
    ext v i
    simp only [op_apply,smul_mulVec,_root_.smul_apply]
  rw [h,norm_smul,norm_real,Real.norm_eq_abs]

omit [DecidableEq ι] in
lemma large (hs : slow d B t) (x : ℝ) :
    radius d ((t:ℂ) • B) ≤ ‖axis 2 x‖ := by
  rw [radius,scaleK,scaled_op]
  have he : 2 ≤ ‖axis 2 x‖ := by simpa [axis] using im_le_norm (axis 2 x)
  linarith [hs.2.1]

omit [Fintype ι] in
lemma zero_D : D (0 : ι → ℝ) = 0 := by
  ext i j
  simp [D,diagonal_apply]

lemma rem_eq (d : ι → ℝ) (B : Matrix ι ι ℂ) (t : ℝ) (z : ℂ) (v : ι → ℂ) :
    rem d 0 ((t:ℂ) • B) 0 z v =
      (t:ℂ) • (K d B *ᵥ ((t:ℂ) • (B *ᵥ v) - v)) := by
  unfold rem R₂; rw [scaleK]; simp [zero_D,sub_mulVec,smul_mulVec,mulVec_sub,mulVec_smul,← mulVec_mulVec,smul_sub]

omit [DecidableEq ι] in
lemma cost_nonneg (d : ι → ℝ) (B : Matrix ι ι ℂ) : 0 ≤ cost d B := by
  unfold cost; positivity

lemma cost_bound (hs : slow d B t) :
    control d 0 ((t:ℂ) • B) 0 2 ≤ |t| * cost d B := by
  have hh : ‖op (R₂ d 0 ((t:ℂ) • B) 0)‖ ≤ |t| * (‖op (K d B)‖ * (1 + ‖op B‖)) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [op_apply,show R₂ d 0 ((t:ℂ) • B) 0 *ᵥ v = rem d 0 ((t:ℂ) • B) 0 0 v by simp [rem],
      rem_eq,norm_smul,norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (op_le _ _) (abs_nonneg _)).trans
    calc
      _ ≤ |t| * (‖op (K d B)‖ * (‖op B‖ * ‖v‖ + ‖v‖)) := by
        gcongr
        apply (norm_sub_le _ _).trans
        rw [norm_smul,norm_real,Real.norm_eq_abs]
        exact add_le_add_left ((mul_le_of_le_one_left (norm_nonneg _) hs.1).trans (op_le _ _)) _
      _ = _ := by ring
  have hz : op (0:Matrix ι ι ℂ) = 0 := by ext; simp [op_apply]
  rw [Normal.control,Matrix.mul_zero,hz,norm_zero,add_zero]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*Real.exp (margin d 0 2)^2)).trans_eq
    (by unfold cost gain; ring)

def curve (d : ι → ℝ) (B : Matrix ι ι ℂ) (t : ℝ) (X : ℂ → ι → ℂ) (x : ℝ) :=
  Y d 0 ((t:ℂ) • B) 0 X (axis 2 x)

def change (d : ι → ℝ) (B : Matrix ι ι ℂ) (t : ℝ) (X : ℂ → ι → ℂ) (x : ℝ) :=
  dY d 0 ((t:ℂ) • B) 0 0 X (axis 2 x)

variable (hs : slow d B t) (hb : block d 0 ((t:ℂ) • B)) (hx : Sol d ((t:ℂ) • B) 0 X)
  (hp : Tendsto (curve d B t X) atTop (𝓝 p))

include hb hx in
lemma derivative (x : ℝ) : HasDerivAt (curve d B t X) (change d B t X x) x := by
  have hz : -I*axis 2 x ∈ slitPlane := slit (.inl (by norm_num : (0:ℝ)<2))
  have q : HasDerivAt (axis 2) 1 x :=
    ((hasDerivAt_id' (x:ℂ)).add_const ((↑(2:ℝ))*I)).comp_ofReal
  simpa only [one_smul] using! (Y_deriv hb hx 0 hz).scomp x q

include hs hb hx hp in
lemma close_curve (x : ℝ) :
    ‖curve d B t X x - p‖ ≤ |t| * (π * cost d B * ‖p‖) ∧
    ‖curve d B t X x‖ ≤ 2*‖p‖ := by
  have hk := cost_nonneg d B
  have hq := hs.2.2
  have hd (y : ℝ) :
      ‖change d B t X y‖ ≤ |t| *cost d B / (y^2+2^2) * ‖curve d B t X y‖ := by
    have hz : -I*axis 2 y ∈ slitPlane := slit (.inl (by norm_num : (0:ℝ)<2))
    obtain ⟨v,dv,hv⟩ := estimate hb hx 0 hz (large hs y) (H:=2) (by simp [axis])
    rw [dv.unique (Y_deriv hb hx 0 hz),show ‖axis 2 y‖^2 = _ from pnorm y 2] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (cost_bound hs) (by positivity)) (norm_nonneg _))
  obtain ⟨a,_,ha,_,hu⟩ := Transport.horizontal (by positivity : 0 ≤ |t| *cost d B)
    (by norm_num : (0:ℝ)<2) (derivative hb hx) hd
  rw [tendsto_nhds_unique ha hp] at hu
  have h := (hu (by linarith)).1 x
  have h' : π * (|t| * cost d B) / 2 / (1 - π * (|t| * cost d B) / 2) ≤
      π * (|t| * cost d B) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ π * (|t| * cost d B))]
  have hh := h.trans (mul_le_mul_of_nonneg_right h' (norm_nonneg _))
  refine ⟨hh.trans_eq (by ring),?_⟩
  linarith [norm_le_norm_sub_add (curve d B t X x) p,
    mul_le_mul_of_nonneg_right hq (norm_nonneg p)]

def free (d : ι → ℝ) (p : ι → ℂ) (z : ℂ) := fun i => exp (I*d i*z) * p i

def amp (d : ι → ℝ) (p : ι → ℂ) := 4 * gain d * ‖p‖
def err (d : ι → ℝ) (B : Matrix ι ι ℂ) (p : ι → ℂ) :=
  ‖op (K d B)‖ * amp d p + gain d * (π * cost d B * ‖p‖)

omit [DecidableEq ι] in
lemma gain_pos (d : ι → ℝ) : 0 < gain d := Real.exp_pos _

omit [DecidableEq ι] in
lemma phase_bound (d : ι → ℝ) (x : ℝ) (j : ι) :
    ‖exp (I*d j*axis 2 x)‖ ≤ gain d ∧ ‖exp (-I*d j*axis 2 x)‖ ≤ gain d := by
  have h := abs_le.mp (weight_phase d 0 0 (axis 2 x) (H:=2) (by simp [axis]) j)
  simp [axis] at h
  simp [norm_exp,gain,axis]
  constructor <;> linarith

include hs hb hx hp in
lemma close_X (x : ℝ) :
    ‖X (axis 2 x)‖ ≤ amp d p ∧ ‖X (axis 2 x) - free d p (axis 2 x)‖ ≤ |t| * err d B p := by
  have hgp := gain_pos d
  obtain ⟨ha,hb'⟩ := close_curve hs hb hx hp x
  have hh : ‖X (axis 2 x)‖ ≤ amp d p := by
    refine (recover d 0 ((t:ℂ) • B) 0 X (large hs x) (H:=2) (by simp [axis])).trans ?_
    exact (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ 2*gain d)).trans_eq
      (by unfold amp; ring)
  refine ⟨hh,?_⟩
  let v := T d ((t:ℂ) • B) (axis 2 x) (X (axis 2 x))
  rw [err,mul_add]
  apply (norm_sub_le_norm_sub_add_norm_sub _ v _).trans
  apply add_le_add
  · rw [norm_sub_rev]
    unfold v T
    rw [add_sub_cancel_left,norm_smul,norm_inv,scaleK,smul_mulVec,norm_smul,norm_real,Real.norm_eq_abs]
    have hz := inv_le_one_of_one_le₀ ((radius_ge_one _ _).trans (large hs x))
    exact (mul_le_of_le_one_left (by positivity) hz).trans
      (mul_le_mul_of_nonneg_left ((op_le _ _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))) (abs_nonneg _))
  rw [mul_left_comm]
  have := cost_nonneg d B
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have he : (v - free d p (axis 2 x)) i =
      exp (I*d i*axis 2 x) * (curve d B t X x - p) i := by
    simp only [free,curve,Y,Pi.sub_apply,Pi.zero_apply,ofReal_zero,mul_zero,neg_zero,
      zero_mul,add_zero,exp_zero,one_mul,mul_sub,← mul_assoc,← exp_add]
    rw [show I*d i*axis 2 x + -I*d i*axis 2 x = 0 by ring,exp_zero,one_mul]
  rw [he,norm_mul]
  exact mul_le_mul (phase_bound d x i).1 ((norm_le_pi_norm _ _).trans ha) (norm_nonneg _) hgp.le

def bound (d : ι → ℝ) (B : Matrix ι ι ℂ) (p : ι → ℂ) :=
  gain d * (‖op (K d B)‖ * (‖op B‖ * amp d p + err d B p))

def shape (x : ℝ) := ‖(axis 2 x ^ 2)⁻¹‖

include hs hb hx hp in
lemma close_deriv (x : ℝ) (i : ι) :
    ‖change d B t X x i + (t:ℂ) * exp (-I*d i*axis 2 x) * ((axis 2 x)⁻¹)^2 *
      (K d B *ᵥ free d p (axis 2 x)) i‖ ≤
    t^2 * bound d B p * shape x := by
  obtain ⟨ha,he⟩ := close_X hs hb hx hp x
  let z := axis 2 x
  let v := (t:ℂ) • (B *ᵥ X z) - (X z - free d p z)
  have hv : ‖v‖ ≤ |t| * (‖op B‖ * amp d p + err d B p) := by
    unfold v
    rw [mul_add]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left ((op_le _ _).trans
      (mul_le_mul_of_nonneg_left ha (norm_nonneg _))) (abs_nonneg _)) he
  have hg := (gain_pos d).le
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul (phase_bound d x i).2
      ((norm_le_pi_norm _ i).trans ((op_le (K d B) v).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))) (norm_nonneg _) hg)
      (abs_nonneg t)) (norm_nonneg ((axis 2 x ^ 2)⁻¹))
  calc
    _ = ‖(axis 2 x ^ 2)⁻¹ * ((t:ℂ) * (exp (-I*d i*axis 2 x) * (K d B *ᵥ v) i))‖ := by
      simp only [change,dY,weight,rem_eq,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
        ofReal_zero,mul_zero,neg_zero,zero_mul,add_zero,exp_zero,one_mul,v,z,
        sub_sub_eq_add_sub, mulVec_sub,mulVec_add,Pi.add_apply,Pi.sub_apply,inv_pow]
      congr 1
      ring
    _ ≤ _ := by
      simp only [norm_mul,norm_real,Real.norm_eq_abs]
      exact hm.trans_eq (by unfold bound shape; rw [← sq_abs t]; ring)

lemma plane_entry (i j : ι) (a : ℂ) (x : ℝ) :
    (t:ℂ) * exp (-I*d i*axis 2 x) * ((axis 2 x)⁻¹)^2 *
      (K d B *ᵥ free d (Pi.single j a) (axis 2 x)) i =
    ((t:ℂ) * K d B i j * a) * pole 2 (d i-d j) x := by
  simp [mulVec,dotProduct,free,Pi.single_apply,pole,-neg_mul]
  rw [show -I*((d i:ℂ)-d j)*axis 2 x = -I*d i*axis 2 x + I*d j*axis 2 x by ring,exp_add]
  ring

def constant (d : ι → ℝ) (B : Matrix ι ι ℂ) (p : ι → ℂ) :=
  bound d B p * (∫ x : ℝ, shape x)

include hs hb hx in
theorem quadratic {a m : ℂ} {i j : ι} (hij : d j < d i)
    (h0 : Tendsto (curve d B t X) atTop (𝓝 (Pi.single j a)))
    (h1 : Tendsto (fun x => curve d B t X x i) atBot (𝓝 m)) :
    ‖m - ((t:ℂ) * K d B i j * a) * ↑(-2*π*(d i-d j):ℝ)‖ ≤
    t^2 * constant d B (Pi.single j a) := by
  let g := fun x => curve d B t X x i
  let u := fun x => change d B t X x i
  let v := fun x => ((t:ℂ) * K d B i j * a) * pole 2 (d i-d j) x
  have hd (x : ℝ) : HasDerivAt g (u x) x := hasDerivAt_pi.mp (derivative hb hx x) i
  have hu : AEStronglyMeasurable u volume := by
    rw [show u = deriv g from funext fun x => (hd x).deriv.symm]
    exact aestronglyMeasurable_deriv _ _
  have hv : Integrable v := (pole_integrable (by norm_num : (0:ℝ)<2) _).const_mul _
  let c := t^2 * bound d B (Pi.single j a)
  have he : ∀ᵐ x ∂volume, ‖u x + v x‖ ≤ c * shape x := by
    filter_upwards with x
    have hh := close_deriv hs hb hx h0 x i
    rw [plane_entry] at hh
    exact hh
  have hq : Integrable (fun x => c * shape x) :=
    (axis_integrable (by norm_num : (0:ℝ)<2)).norm.const_mul c
  have huv : Integrable (fun x => u x + v x) := hq.mono' (hu.add hv.aestronglyMeasurable) he
  have hi : Integrable u := by simpa only [show (fun x => u x + v x) - v = u by ext; simp] using huv.sub hv
  have htop : Tendsto g atTop (𝓝 0) := by
    have hne : i ≠ j := ne_of_apply_ne d hij.ne'
    simpa [g,hne,Pi.single_eq_of_ne] using tendsto_pi_nhds.mp h0 i
  have H := (norm_integral_le_integral_norm (fun x => u x + v x)).trans
    (integral_mono_ae huv.norm hq he)
  rw [integral_add hi hv,integral_of_hasDerivAt_of_tendsto hd hi h1 htop,zero_sub,
    ← sub_eq_neg_add,norm_sub_rev,integral_const_mul] at H
  rw [integral_const_mul,double_pole (by norm_num : (0:ℝ)<2),max_eq_left (sub_nonneg.mpr hij.le)] at H
  exact H.trans_eq (by unfold c constant; ring)

include hb hx in
lemma lift_line {l : Filter ℝ} (hl : l = atTop ∨ l = atBot)
    (ha : Tendsto (fun x : ℝ => Y d 0 ((t:ℂ) • B) 0 X x) l (𝓝 p)) :
    Tendsto (curve d B t X) l (𝓝 p) := by
  let M := (t:ℂ) • B
  apply Transport.vertical_eventually (G:=fun x y => Y d 0 M 0 X (point x y))
    (control_nonneg d 0 M 0 2) (by norm_num : (0:ℝ)<2) _ hl
  · simpa [point,M] using ha
  have he : ∀ᶠ x in l, radius d M ≤ |x| := by
    rcases hl with rfl|rfl
    · exact (eventually_ge_atTop _).mono (fun x h => h.trans (le_abs_self _))
    exact (eventually_le_atBot (-(radius d M))).mono fun x h =>
      (neg_le_neg_iff.mp (by simpa using h : - -x ≤ -radius d M)).trans (neg_le_abs _)
  filter_upwards [he] with x hx'
  have nx : x ≠ 0 := abs_pos.mp (lt_of_lt_of_le one_pos ((radius_ge_one _ _).trans hx'))
  intro y hy
  have hr : radius d M ≤ ‖point x y‖ := hx'.trans (by simpa [point] using abs_re_le_norm (point x y))
  obtain ⟨a,ha,da⟩ := estimate hb hx 0 (slit (.inr nx)) hr (H:=2) (by simp [point,abs_of_nonneg hy.1,hy.2])
  have q : HasDerivAt (point x) I y := by
    unfold point; simpa only [one_mul] using ((hasDerivAt_id' (y:ℂ)).mul_const I).comp_ofReal.const_add (x:ℂ)
  refine ⟨_,ha.scomp y q,?_⟩
  rw [norm_smul,norm_I,one_mul]
  rw [pnorm] at da
  exact da.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (control_nonneg _ _ _ _ _)
    (sq_pos_of_ne_zero nx) (le_add_of_nonneg_right (sq_nonneg _))) (norm_nonneg _))

end Nilpotent.Born
