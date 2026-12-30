import Nilpotent.Branches
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! A.1: complex least squares, the scalar chord and the endpoint case.
These lemmas complement the polynomial proof in Overlap. -/
noncomputable section
namespace Nilpotent.AppA
open Complex Reflection
open scoped ComplexConjugate

def g (h x : ℝ) : ℂ := 1 - I*h*x
def w (h x : ℝ) : ℝ := 1 - h^2*x
def cost (h : ℝ) (t : ℂ) (x : ℝ) := ‖1 - t*g h x‖^2 / w h x

private lemma square_re (a : ℂ) : ‖a‖^2 = a.re^2 + a.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply];ring

private lemma square_sub (t a : ℂ) :
    ‖1-t*a‖^2 = 1 - 2*(t*a).re + ‖t‖^2*‖a‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm,←Complex.sq_norm]
  simp [mul_pow]; ring

def curvature (h : ℝ) (t : ℂ) := ‖I * h * t + (h:ℂ)^2 * (1-t)‖^2

private lemma deriv_sq_affine (a b x : ℝ) :
    HasDerivAt (fun y : ℝ => (a+b*y)^2) (2*b*(a+b*x)) x := by
  convert (((hasDerivAt_id' x).const_mul b).const_add a).pow 2 using 1
  norm_num;ring

def slope (a b h x : ℝ) := (2*b*(a+b*x)*w h x + (a+b*x)^2*h^2)/ (w h x)^2

private lemma deriv_aff (a b h x : ℝ) (hx : 0<w h x) :
    HasDerivAt (fun y => (a+b*y)^2 / w h y) (slope a b h x) x ∧
    HasDerivAt (slope a b h) (2*(b+h^2*a)^2 / w h x^3) x := by
  have hw : HasDerivAt (w h) (-(h^2)) x := by
    simpa using! ((hasDerivAt_id' x).const_mul (h^2)).const_sub 1
  have hd := deriv_sq_affine a b x
  constructor
  · apply (hd.div hw hx.ne').congr_deriv
    unfold slope;ring
  · apply ((((((hasDerivAt_id' x).const_mul b).const_add a).const_mul (2*b)).mul hw).add
      (hd.mul_const (h^2)) |>.div (hw.pow 2) (pow_ne_zero _ hx.ne')).congr_deriv
    simp only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply]
    field_simp
    unfold w
    ring

/-- The explicit second derivative in A.1. -/
theorem cost_derivatives (h : ℝ) (t : ℂ) {x : ℝ} (hx : 0<w h x) :
    HasDerivAt (cost h t)
      (slope (1-t.re) (-h*t.im) h x + slope (-t.im) (h*t.re) h x) x ∧
    HasDerivAt (fun y => slope (1-t.re) (-h*t.im) h y + slope (-t.im) (h*t.re) h y)
      (2*curvature h t / w h x^3) x := by
  have hr := deriv_aff (1-t.re) (-h*t.im) h x hx
  have hi := deriv_aff (-t.im) (h*t.re) h x hx
  have eq : cost h t = fun y =>
      ((1-t.re)+(-h*t.im)*y)^2 / w h y + (-t.im+(h*t.re)*y)^2 / w h y := by
    funext y
    simp [cost,g,square_re,Complex.mul_re,Complex.mul_im]
    ring
  rw [eq]
  refine ⟨hr.1.add hi.1, (hr.2.add hi.2).congr_deriv ?_⟩
  simp [curvature, square_re,Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow]
  ring

private lemma complete (p q : ℝ) (a b t : ℂ) :
    let D := p*‖a‖^2 + q*‖b‖^2
    D*(p*‖1-t*a‖^2 + q*‖1-t*b‖^2) =
      p*q*‖a-b‖^2 + ‖(D:ℂ)*t - ↑p*conj a - ↑q*conj b‖^2 := by
  intro D
  rw [square_sub,square_sub]
  simp only [square_re, D, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im,
    conj_re, conj_im]
  ring

theorem least_squares {p q : ℝ} (hp : 0<p) (hq : 0<q) {a b : ℂ} (ha : a≠0) :
    IsLeast (Set.range (fun t : ℂ => p*‖1-t*a‖^2 + q*‖1-t*b‖^2))
      (p*q*‖a-b‖^2/(p*‖a‖^2 + q*‖b‖^2)) := by
  let D := p*‖a‖^2 + q*‖b‖^2
  have hd : 0 < D := by unfold D; positivity
  constructor
  · let t := (↑p*conj a + ↑q*conj b)/(D:ℂ)
    refine ⟨t, (eq_div_iff hd.ne').mpr ?_⟩
    rw [mul_comm,complete, show (D:ℂ)*t - ↑p*conj a - ↑q*conj b = 0 by
      unfold t; have := ofReal_ne_zero.mpr hd.ne'; field_simp;ring]
    simp
  · rintro _ ⟨t,rfl⟩
    rw [div_le_iff₀' hd,complete]
    exact le_add_of_nonneg_right (sq_nonneg _)


private lemma norm_g (h x : ℝ) : ‖g h x‖^2 = 1+h^2*x^2 := by
  simp [g,square_re,Complex.mul_re,Complex.mul_im]
  ring

variable {h L : ℝ}

def chord_cost (h L : ℝ) (t : ℂ) :=
  (1 / (1+L))*cost h t L + (L/(1+L))*cost h t (1/L)

theorem minimum (hh : 0<h) (h1 : h<1) (hl : 1<L) (hw : h^2*L<1) :
    IsLeast (Set.range (chord_cost h L))
      (h^2 * (L-1)^2 / (L*(1-h^4))) := by
  have hl0 : 0<L := by linarith
  have hW : 0 < w h L := sub_pos.mpr hw
  have hV : 0 < w h (1/L) := by
    unfold w;rw [sub_pos,←mul_div_assoc,mul_one,div_lt_iff₀ hl0,one_mul]
    exact (pow_lt_one₀ hh.le h1 (by decide)).trans hl
  have hG : g h L ≠ 0 := by
    intro he;have := norm_g h L;rw [he,norm_zero] at this
    nlinarith [sq_nonneg (h*L)]
  let p := (1 / (1+L))/w h L
  let q := (L/(1+L))/w h (1/L)
  have hp : 0 < p := by unfold p;positivity
  have hq : 0 < q := by unfold q;positivity
  have heq : chord_cost h L = fun t : ℂ =>
      p*‖1-t*g h L‖^2 + q*‖1-t*g h (1/L)‖^2 := by
    funext t;unfold chord_cost cost p q; ring
  rw [heq]
  have hs := least_squares (b:=g h (1/L)) hp hq hG
  have he : ‖g h L - g h (1/L)‖^2 = h^2*(L-1/L)^2 := by
    simp [g,square_re,Complex.mul_re,Complex.mul_im];ring
  rw [he,norm_g,norm_g] at hs
  have hk : 0 < (1-h^4) := sub_pos.mpr (pow_lt_one₀ hh.le h1 (by decide))
  convert hs using 1
  have hd : 0<p*(1+h^2*L^2)+q*(1+h^2*(1/L)^2) := by positivity
  rw [div_eq_div_iff (by positivity) hd.ne']
  unfold p q
  field_simp
  unfold w
  field_simp
  ring

/-- The difference from the chord is exactly a nonnegative quadratic,
proved without invoking an external convexity criterion. -/
theorem chord (h : ℝ) (t : ℂ) {a b x : ℝ} (hax : a≤x) (hxb : x≤b)
    (hab : a<b) (hb : 0 < w h b) :
    cost h t x ≤ ((b-x)*cost h t a + (x-a)*cost h t b) / (b-a) := by
  have hw (s : ℝ) (hs : s≤b) : 0 < w h s :=
    lt_of_lt_of_le hb (sub_le_sub_left (mul_le_mul_of_nonneg_left hs (sq_nonneg h)) 1)
  have h1 := hw a hab.le
  have h2 := hw x hxb
  have h3 : 0<b-a := sub_pos.mpr hab
  have he : ((b-x)*cost h t a + (x-a)*cost h t b) / (b-a) - cost h t x =
      (b-x)*(x-a)*curvature h t / (w h a*w h b*w h x) := by
    unfold cost
    field_simp
    simp [g,w,curvature,square_re,Complex.mul_re,Complex.mul_im,←Complex.ofReal_pow]
    ring
  rw [← sub_nonneg,he]
  have h4 := sub_nonneg.mpr hax
  have h5 := sub_nonneg.mpr hxb
  unfold curvature
  positivity

variable {ι : Type*} [Fintype ι]

theorem chord_average (x p : ι → ℝ) (t : ℂ) (hl : 1 < L) (hw : h^2*L<1)
    (lo : ∀ i, 1/L ≤ x i) (hi : ∀ i, x i ≤ L) (hp : ∀ i, 0 ≤ p i)
    (hn : ∑ i, p i = 1) (hm : ∑ i, x i * p i = 1) :
    ∑ i, p i * cost h t (x i) ≤ chord_cost h L t := by
  have hl0 : 0<L := by linarith
  have he : 1 / L < L := (div_lt_iff₀ hl0).mpr (by nlinarith)
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (chord h t (lo i) (hi i) he (sub_pos.mpr hw)) (hp i)).trans_eq ?_
  rw [←show (∑ i, ((L*p i-x i*p i)*cost h t (1/L) + (x i*p i-p i/L)*cost h t L)/(L-1/L)) =
    ∑ i, p i * (((L-x i)*cost h t (1/L) + (x i-1/L)*cost h t L)/(L-1/L)) from
      Finset.sum_congr rfl (by intros;ring)]
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
    Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,← Finset.sum_div,hm,hn]
  unfold chord_cost
  have hlt := sub_pos.mpr he
  rw [div_eq_iff hlt.ne']
  field_simp
  ring


theorem cauchy_cost (x : ι → ℝ) (n a : ι → ℂ) (t : ℂ)
    (hw : ∀ i, 0 < w h (x i))
    (hn : ∑ i, w h (x i)*‖a i‖^2 = 1)
    (hc : ∑ i, g h (x i) * (n i * conj (a i)) = 0) :
    ‖∑ i, n i * conj (a i)‖^2 ≤ ∑ i, ‖n i‖^2 * cost h t (x i) := by
  let f i := ‖1-t*g h (x i)‖ * ‖n i‖ / Real.sqrt (w h (x i))
  let b i := Real.sqrt (w h (x i))*‖a i‖
  have he : ∑ i, (1-t*g h (x i)) * (n i * conj (a i)) = ∑ i, n i * conj (a i) := by
    simp only [sub_mul,one_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,hc,
      mul_zero,sub_zero]
  have hu : ‖∑ i, n i * conj (a i)‖ ≤ ∑ i, f i * b i := by
    rw [←he]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl ?_)
    intro i _
    have hp := Real.sqrt_pos.mpr (hw i)
    unfold f b
    rw [norm_mul,norm_mul,norm_conj];field_simp
  apply (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f b).trans_eq
  have hb : ∑ i, b i ^ 2 = 1 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) hn
    intro i _
    rw [show b i = _ from rfl,mul_pow,Real.sq_sqrt (hw i).le]
  rw [hb,mul_one]
  apply Finset.sum_congr rfl
  intro i _
  unfold f cost
  rw [div_pow,mul_pow,Real.sq_sqrt (hw i).le]
  ring

/-- A.2 in the open range, by the successive inequalities in the text. -/
theorem chord_proof (x : ι → ℝ) (n a : ι → ℂ)
    (hh : 0<h) (h1 : h<1) (hl : 1<L) (hw : h^2*L<1)
    (lo : ∀ i, 1/L ≤ x i) (hi : ∀ i, x i ≤ L) (hn : ∑ i, ‖n i‖^2 = 1)
    (hm : ∑ i, x i * ‖n i‖^2 = 1) (ha : ∑ i, w h (x i)*‖a i‖^2 = 1)
    (hc : ∑ i, g h (x i) * (n i * conj (a i)) = 0) :
    ‖∑ i, n i * conj (a i)‖^2 ≤ h^2 * (L-1)^2 / (L*(1-h^4)) := by
  obtain ⟨t,ht⟩ := (minimum hh h1 hl hw).1
  have hp i : 0 < w h (x i) :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left (hi i) (sq_nonneg _)).trans_lt hw)
  exact ((cauchy_cost x n a t hp ha hc).trans
    (chord_average x _ t hl hw lo hi (fun _ => sq_nonneg _) hn hm)).trans_eq ht

theorem endpoint_identity (x : ι → ℝ) (n a : ι → ℂ)
    (hc : ∑ i, g h (x i) * (n i * conj (a i)) = 0) :
    (1 + I * h) * ∑ i, n i * conj (a i) =
    ∑ i, (w h (x i) : ℂ) * (n i * conj (a i)) := by
  rw [← sub_zero ((1+I * h)*_), ←mul_zero (I*(h:ℂ)),←hc,Finset.mul_sum, Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold g w
  push_cast
  linear_combination (h^2 * x i * n i * conj (a i)) * I_sq

theorem endpoint_value {y : ℝ} (hh : h = Real.exp (-y)) (hy : 0<y)
    (hw : h^2*L=1) :
    h^2 * (L-1)^2 / (L*(1-h^4)) = (1-h^2)/(1+h^2) ∧
    (1-h^2)/(1+h^2) = Real.tanh y := by
  have hp : 0<h := hh.symm ▸ Real.exp_pos _
  have h1 : h<1 := by rw [hh,Real.exp_lt_one_iff];linarith
  have hL : L=1/h^2 := (eq_div_iff (by positivity)).mpr (by linarith)
  constructor
  · have hh4 : 0 < 1-h^4 := sub_pos.mpr (pow_lt_one₀ hp.le h1 (by decide))
    rw [hL]
    field_simp
    ring
  · rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,hh,Real.exp_neg]
    have h0 := Real.exp_pos y
    field_simp


/-- At the endpoint no division by a norm weight is needed. -/
theorem endpoint_cauchy (x : ι → ℝ) (n a : ι → ℂ)
    (hw : h^2*L=1) (hi : ∀ i, x i ≤ L) (hn : ∑ i, ‖n i‖^2 = 1)
    (hm : ∑ i, x i * ‖n i‖^2 = 1) (ha : ∑ i, w h (x i)*‖a i‖^2 = 1)
    (hc : ∑ i, g h (x i) * (n i * conj (a i)) = 0) :
    ‖∑ i, n i * conj (a i)‖^2 ≤ (1-h^2)/(1+h^2) := by
  have hp i : 0 ≤ w h (x i) :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (hi i) (sq_nonneg h)).trans_eq hw)
  let f (z : ι → ℂ) (i : ι) := Real.sqrt (w h (x i)) * ‖z i‖
  have hs (z : ι → ℂ) : ∑ i, f z i ^ 2 = ∑ i, w h (x i)*‖z i‖^2 := by
    apply Finset.sum_congr rfl; intro i _
    rw [show f z i = _ from rfl,mul_pow,Real.sq_sqrt (hp i)]
  have hb : 1+h^2 = ‖1 + I * (h:ℂ)‖^2 := by
    simp [square_re,Complex.mul_re,Complex.mul_im]
  rw [le_div_iff₀' (by positivity),hb,← mul_pow,←norm_mul,endpoint_identity x n a hc]
  have hu : ‖∑ i, (w h (x i):ℂ)*(n i * conj (a i))‖ ≤ ∑ i, f n i*f a i := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl ?_)
    intro i _
    rw [norm_mul,norm_mul,norm_conj,norm_real,Real.norm_eq_abs,abs_of_nonneg (hp i)]
    unfold f
    conv_lhs => rw [←Real.sq_sqrt (hp i)]
    ring
  apply (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (f n) (f a)).trans_eq
  rw [hs,hs,ha,mul_one]
  simp only [w,sub_mul,one_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,hm,hn,mul_one]

/-- When the curvature is zero the residual is proportional to the norm weight. -/
theorem affine_case (h : ℝ) (t : ℂ) (hz : curvature h t = 0) (x : ℝ) :
    1-t*g h x = (1-t)*(w h x:ℂ) := by
  have he : I * (h:ℂ) * t + (h:ℂ)^2 * (1-t) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  unfold g w;push_cast
  linear_combination (x:ℂ) * he

theorem stationarity {p q : ℝ} (hp : 0<p) (hq : 0<q) {a b : ℂ} (ha : a≠0)
    (t : ℂ) (ht : IsLeast (Set.range (fun s : ℂ => p*‖1-s*a‖^2 + q*‖1-s*b‖^2))
      (p*‖1-t*a‖^2 + q*‖1-t*b‖^2)) :
    ↑p*conj a*(1-t*a) + ↑q*conj b*(1-t*b) = 0 := by
  let D := p * ‖a‖^2 + q * ‖b‖^2
  have hd : 0 < D := by unfold D;positivity
  have he := ht.unique (least_squares hp hq ha)
  rw [eq_div_iff hd.ne',mul_comm,complete] at he
  have hz : (D:ℂ)*t - ↑p*conj a - ↑q*conj b = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  unfold D at hz
  simp only [ofReal_add,ofReal_mul,←normSq_eq_norm_sq,←mul_conj] at hz
  linear_combination -hz

theorem positive_curvature (h0 : h ≠ 0) (hl : 1<L) (hw : h^2*L<1)
    (t : ℂ) (ht : IsLeast (Set.range (chord_cost h L)) (chord_cost h L t)) :
    0 < curvature h t := by
  have hl0 : 0<L := by linarith
  have hW : 0 < w h L := sub_pos.mpr hw
  have hV : 0 < w h (1/L) :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left (show 1/L ≤ L from
      (div_le_iff₀ hl0).mpr (by nlinarith)) (sq_nonneg h)).trans_lt hw)
  have hg : g h L ≠ 0 := by
    intro he;have := norm_g h L;rw [he,norm_zero] at this
    nlinarith [sq_nonneg (h*L)]
  let p := (1 / (1+L))/w h L
  let q := (L/(1+L))/w h (1/L)
  have hp : 0 < p := by unfold p;positivity
  have hq : 0 < q := by unfold q;positivity
  have heq : chord_cost h L = fun t : ℂ =>
      p*‖1-t*g h L‖^2 + q*‖1-t*g h (1/L)‖^2 := by
    funext t;unfold chord_cost cost p q; ring
  rw [heq] at ht
  have hstat := stationarity hp hq hg t ht
  by_contra! hc
  have hz : curvature h t = 0 := le_antisymm hc (sq_nonneg _)
  rw [affine_case h t hz,affine_case h t hz] at hstat
  have hC : (1-t) * (1+I*h) = 0 := by
    unfold p q g at hstat
    simp only [map_sub,map_mul,map_div₀,conj_I,conj_ofReal,map_one,ofReal_div,ofReal_one,
      ofReal_add] at hstat
    have hW' := ofReal_ne_zero.mpr hW.ne'
    have hV' := ofReal_ne_zero.mpr hV.ne'
    have hl' := ofReal_ne_zero.mpr hl0.ne'
    have hL' : (1:ℂ) + L ≠ 0 := by
      rw [←ofReal_one,←ofReal_add];exact ofReal_ne_zero.mpr (by positivity)
    field_simp at hstat
    apply mul_left_cancel₀ hL'
    linear_combination hstat
  have hz' : 1 + I * (h:ℂ) ≠ 0 := by
    intro e;simpa using congrArg Complex.re e
  have ht' := sub_eq_zero.mp ((mul_eq_zero.mp hC).resolve_right hz')
  rw [← ht'] at hz
  simp [curvature] at hz
  contradiction

end Nilpotent.AppA
