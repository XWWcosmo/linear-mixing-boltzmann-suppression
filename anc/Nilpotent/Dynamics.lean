import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Clock and one entropy field, Eqs. (5.5), (5.6) and (5.10)

The model is the unit-speed quadratic action in one real spatial Laplacian
mode of eigenvalue k², with the two real coordinates complexified by polynomial
extension. Time remains real. The two velocities are independent variables
in taking partial derivatives. The parameter m is the signed bare mass **squared**.
H = 0, k = p gives the frozen local problem. In that problem time is measured
with the scale factor held at unity. This gives no error estimate for evolving
the expanding system with frozen coefficients.
-/

noncomputable section
namespace Nilpotent.Dynamics
open Complex
open scoped ComplexConjugate

def lag (m ρ k : ℝ) (a φ σ v w : ℂ) : ℂ :=
  a^3 * ((v^2 + w^2)/2 + ρ*v*σ - m*σ^2/2) - a*k^2*(φ^2 + σ^2)/2

def scale (H t : ℝ) : ℂ := (Real.exp (H*t) : ℂ)

theorem scale_ne (H t : ℝ) : scale H t ≠ 0 :=
  ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem dscale (H t : ℝ) : HasDerivAt (scale H) ((H : ℂ)*scale H t) t := by
  apply (((hasDerivAt_id' t).const_mul H).exp.ofReal_comp).congr_deriv
  simp [scale, mul_comm]

theorem dvolume (H t : ℝ) :
    HasDerivAt (fun s => scale H s ^ 3) (3*(H : ℂ)*scale H t ^ 3) t := by
  apply ((dscale H t).pow 3).congr_deriv
  norm_num
  ring

structure Fields where
  φ : ℝ → ℂ
  σ : ℝ → ℂ
  v : ℝ → ℂ
  w : ℝ → ℂ

def clockMomentum (H m ρ k : ℝ) (q : Fields) (t : ℝ) :=
  deriv (fun v => lag m ρ k (scale H t) (q.φ t) (q.σ t) v (q.w t)) (q.v t)

def entropyMomentum (H m ρ k : ℝ) (q : Fields) (t : ℝ) :=
  deriv (fun w => lag m ρ k (scale H t) (q.φ t) (q.σ t) (q.v t) w) (q.w t)

def clockForce (H m ρ k : ℝ) (q : Fields) (t : ℝ) :=
  deriv (fun x => lag m ρ k (scale H t) x (q.σ t) (q.v t) (q.w t)) (q.φ t)

def entropyForce (H m ρ k : ℝ) (q : Fields) (t : ℝ) :=
  deriv (fun y => lag m ρ k (scale H t) (q.φ t) y (q.v t) (q.w t)) (q.σ t)

/-- Euler–Lagrange principle, without prescribed accelerations. -/
def EL (H m ρ k : ℝ) (q : Fields) : Prop :=
  ∀ t, HasDerivAt q.φ (q.v t) t ∧ HasDerivAt q.σ (q.w t) t ∧
    HasDerivAt (clockMomentum H m ρ k q) (clockForce H m ρ k q t) t ∧
    HasDerivAt (entropyMomentum H m ρ k q) (entropyForce H m ρ k q t) t

variable {H m ρ k : ℝ} {q : Fields}

theorem clockMomentum_eq (H m ρ k : ℝ) (q : Fields) :
    clockMomentum H m ρ k q = fun t => scale H t ^ 3 * (q.v t + ρ * q.σ t) := by
  funext t
  unfold clockMomentum lag
  apply HasDerivAt.deriv
  apply (((((((hasDerivAt_id' (q.v t)).pow 2).add_const _).div_const 2).add
    (((hasDerivAt_id' (q.v t)).const_mul (ρ : ℂ)).mul_const _)).sub_const _).const_mul _
    |>.sub_const _).congr_deriv
  norm_num

theorem entropyMomentum_eq (H m ρ k : ℝ) (q : Fields) :
    entropyMomentum H m ρ k q = fun t => scale H t ^ 3 * q.w t := by
  funext t
  unfold entropyMomentum lag
  apply HasDerivAt.deriv
  apply (((((((hasDerivAt_id' (q.w t)).pow 2).const_add _).div_const 2).add_const _
    |>.sub_const _).const_mul _).sub_const _).congr_deriv
  norm_num

theorem clockForce_eq (H m ρ k : ℝ) (q : Fields) (t : ℝ) :
    clockForce H m ρ k q t = -(scale H t * k^2 * q.φ t) := by
  unfold clockForce lag
  apply HasDerivAt.deriv
  apply ((((((hasDerivAt_id' (q.φ t)).pow 2).add_const _).const_mul _).div_const 2).const_sub _
    ).congr_deriv
  norm_num
  ring

theorem entropyForce_eq (H m ρ k : ℝ) (q : Fields) (t : ℝ) :
    entropyForce H m ρ k q t = scale H t^3 * (ρ * q.v t - m * q.σ t) -
      scale H t * k^2 * q.σ t := by
  unfold entropyForce lag
  apply HasDerivAt.deriv
  have d := hasDerivAt_id' (q.σ t)
  apply ((((d.const_mul _).const_add _).sub (((d.pow 2).const_mul _).div_const 2)
    |>.const_mul _).sub ((((d.pow 2).const_add _).const_mul _).div_const 2)).congr_deriv
  norm_num
  ring

theorem weighted_iff (H t : ℝ) (f : ℝ → ℂ) (b : ℂ) :
    HasDerivAt (fun u => scale H u^3 * f u) b t ↔
    HasDerivAt f (b / scale H t^3 - 3 * H * f t) t := by
  have hn := scale_ne H t
  constructor
  · intro h
    have de := (dvolume (-H) t).mul h
    have hi : ∀ u, scale (-H) u = (scale H u)⁻¹ := by
      intro u
      simp [scale, Real.exp_neg]
    have eq : (fun u => scale (-H) u^3 * (scale H u^3 * f u)) = f := by
      funext u
      rw [hi, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (scale_ne H u))]
    change HasDerivAt (fun u => scale (-H) u^3 * (scale H u^3 * f u)) _ _ at de
    rw [eq, hi, ofReal_neg] at de
    apply de.congr_deriv
    field_simp
    ring
  · intro h
    apply ((dvolume H t).mul h).congr_deriv
    field_simp
    ring

def Motion (H m ρ k : ℝ) (q : Fields) : Prop :=
  ∀ t, HasDerivAt q.φ (q.v t) t ∧ HasDerivAt q.σ (q.w t) t ∧
    HasDerivAt q.v (-3 * H * (q.v t + ρ * q.σ t) - ρ * q.w t -
      ((k : ℂ) / scale H t)^2 * q.φ t) t ∧
    HasDerivAt q.w (-3 * H * q.w t + ρ * q.v t -
      (m + ((k : ℂ) / scale H t)^2) * q.σ t) t

theorem el_iff_motion : EL H m ρ k q ↔ Motion H m ρ k q := by
  unfold EL Motion
  rw [clockMomentum_eq, entropyMomentum_eq]
  apply forall_congr'
  intro t
  have hn := scale_ne H t
  rw [clockForce_eq, entropyForce_eq, weighted_iff, weighted_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hσ
  apply and_congr
  · constructor
    · intro h
      have d := h.sub (hσ.const_mul (ρ : ℂ))
      change HasDerivAt (fun u => q.v u + ρ * q.σ u - ρ * q.σ u) _ _ at d
      simp only [add_sub_cancel_right] at d
      apply d.congr_deriv
      field_simp
      ring
    · intro h
      apply (h.add (hσ.const_mul (ρ : ℂ))).congr_deriv
      field_simp
      ring
  · field_simp
    ring_nf

theorem charge_conserved (sol : EL H m ρ 0 q) (t u : ℝ) :
    clockMomentum H m ρ 0 q t = clockMomentum H m ρ 0 q u := by
  have h : ∀ s, HasDerivAt (clockMomentum H m ρ 0 q) 0 s := by
    intro s
    simpa [clockForce_eq] using (sol s).2.2.1
  exact is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t u

theorem zero_charge (sol : EL H m ρ 0 q) {u : ℝ} (init : clockMomentum H m ρ 0 q u = 0)
    (t : ℝ) :
    q.v t = -ρ * q.σ t ∧ HasDerivAt q.w (-3 * H * q.w t - (m + (ρ:ℂ)^2) * q.σ t) t := by
  have h := (charge_conserved sol t u).trans init
  rw [clockMomentum_eq] at h
  have hv := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (scale_ne H t))
  have e : q.v t = -ρ * q.σ t := by rw [neg_mul, eq_neg_iff_add_eq_zero]; exact hv
  refine ⟨e, ?_⟩
  apply ((el_iff_motion.mp sol t).2.2.2).congr_deriv
  rw [e, ofReal_zero, zero_div]
  ring

/-! ## Exact exponential solutions, including complex frequencies -/

def wave (r x y : ℂ) : Fields where
  φ t := x * exp (r*t)
  σ t := y * exp (r*t)
  v t := r*x * exp (r*t)
  w t := r*y * exp (r*t)

theorem dexp_mode (r x : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x * exp (r*s)) (r*x * exp (r*t)) t := by
  apply ((((hasDerivAt_id' t).ofReal_comp.const_mul r).cexp).const_mul x).congr_deriv
  rw [ofReal_one]
  ring

theorem wave_iff (hk : H = 0 ∨ k = 0) (r x y : ℂ) :
    EL H m ρ k (wave r x y) ↔
      (r^2 + 3*H*r + k^2)*x + ρ*(r + 3*H)*y = 0 ∧
      -(ρ*r)*x + (r^2 + 3*H*r + k^2 + m)*y = 0 := by
  rw [el_iff_motion]
  constructor
  · intro sol
    have e := (sol 0).2.2
    have u := (dexp_mode r (r*x) 0).unique e.1
    have v := (dexp_mode r (r*y) 0).unique e.2
    simp [wave, scale] at u v
    constructor
    · linear_combination u
    · linear_combination v
  · rintro ⟨u,v⟩ t
    have g : ((k : ℂ) / scale H t)^2 = (k : ℂ)^2 := by
      rcases hk with h|h <;> simp [h, scale]
    refine ⟨dexp_mode r x t, dexp_mode r y t, ?_, ?_⟩
    · apply (dexp_mode r (r*x) t).congr_deriv
      rw [g]
      simp only [wave]
      linear_combination exp (r*t) * u
    · apply (dexp_mode r (r*y) t).congr_deriv
      rw [g]
      simp only [wave]
      linear_combination exp (r*t) * v

def mu (H m ρ : ℝ) : ℝ := Real.sqrt ((m+ρ^2)/H^2 - 9/4)

def rate (H u : ℝ) : ℂ := -3*(H:ℂ)/2 - I*u*H

theorem heavy_mu (hH : 0 < H) (hm : 9*H^2/4 < m + ρ^2) :
    0 < mu H m ρ ∧ mu H m ρ ^ 2 = (m+ρ^2)/H^2 - 9/4 ∧
    m/H^2 = mu H m ρ ^ 2 + 9/4 - (ρ/H)^2 := by
  have hu : 0 < (m+ρ^2)/H^2 - 9/4 :=
    sub_pos.mpr ((lt_div_iff₀ (by positivity : 0 < H^2)).mpr (by linarith))
  have he := Real.sq_sqrt hu.le
  refine ⟨Real.sqrt_pos.mpr hu, he, ?_⟩
  unfold mu
  rw [he]
  field_simp
  ring

theorem rate_ne (hH : 0 < H) (u : ℝ) : rate H u ≠ 0 := by
  intro he
  have e := congrArg Complex.re he
  simp [rate, div_ofNat_re] at e
  linarith

theorem char_rate {u : ℝ} (hH : 0 < H) (hu : u^2 = (m+ρ^2)/H^2 - 9/4) :
    rate H u ^ 2 + 3*H*rate H u + m + ρ^2 = 0 := by
  have e : H^2*u^2 = m+ρ^2-9/4*H^2 := by
    rw [hu]
    field_simp
  have hc := congrArg Complex.ofReal e
  push_cast at hc
  unfold rate
  linear_combination -hc + ((H : ℂ)^2*u^2)*I_sq

def heavyWave (H ρ u : ℝ) (y : ℂ) := wave (rate H u) (-ρ*y/rate H u) y

theorem heavyWave_sol {u : ℝ} (hH : 0 < H) (hu : u^2 = (m+ρ^2)/H^2 - 9/4) (y : ℂ) :
    EL H m ρ 0 (heavyWave H ρ u y) ∧ ∀ t, clockMomentum H m ρ 0 (heavyWave H ρ u y) t = 0 := by
  have hn := rate_ne hH u
  have hv : rate H u * (-ρ*y/rate H u) = -ρ*y := by field_simp
  constructor
  · rw [heavyWave, wave_iff (.inr rfl)]
    simp only [ofReal_zero]
    constructor
    · linear_combination (rate H u + 3*H) * hv
    · linear_combination y * char_rate hH hu - (ρ : ℂ) * hv
  · intro t
    rw [clockMomentum_eq]
    simp only [heavyWave, wave, hv]
    ring

/-- Every heavy, zero-charge entropy solution is a linear combination of the two branches. -/
theorem homogeneous_span (hH : 0 < H) (hm : 9*H^2/4 < m + ρ^2)
    (sol : EL H m ρ 0 q) {t₀ : ℝ} (init : clockMomentum H m ρ 0 q t₀ = 0) :
    ∃ y₁ y₂ : ℂ, ∀ t, q.σ t = y₁ * exp (rate H (mu H m ρ) * t) +
      y₂ * exp (rate H (-mu H m ρ) * t) := by
  obtain ⟨hp, hu, _⟩ := heavy_mu hH hm
  let r := rate H (mu H m ρ)
  let s := rate H (-mu H m ρ)
  have rs : r + s = -3*H := by simp only [r,s,rate,ofReal_neg]; ring
  have pr : r*s = m + (ρ : ℂ)^2 := by
    linear_combination r * rs - char_rate hH hu
  have hn : r-s ≠ 0 := by
    rw [show r-s = -2*I*mu H m ρ*H by simp only [r,s,rate,ofReal_neg]; ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
      (ofReal_ne_zero.mpr hp.ne')) (ofReal_ne_zero.mpr hH.ne')
  have const (a b : ℂ) (hs : a+b = -3*H) (hp' : a*b = m + (ρ : ℂ)^2) (t : ℝ) :
      q.w t - b*q.σ t = (q.w 0 - b*q.σ 0) * exp (a*t) := by
    let f (u : ℝ) := (q.w u - b*q.σ u) * exp (-a*u)
    have df (u : ℝ) : HasDerivAt f 0 u := by
      apply ((((zero_charge sol init u).2.sub ((sol u).2.1.const_mul b))).mul
        (((hasDerivAt_id' u).ofReal_comp.const_mul (-a)).cexp)).congr_deriv
      rw [ofReal_one]
      simp only [Pi.sub_apply]
      linear_combination -(q.w u * exp (-a*u)) * hs + (q.σ u * exp (-a*u)) * hp'
    have hc := is_const_of_deriv_eq_zero (fun u => (df u).differentiableAt)
      (fun u => (df u).deriv) t 0
    simp [f, neg_mul, exp_neg, ← div_eq_mul_inv] at hc
    exact (div_eq_iff (exp_ne_zero _)).mp hc
  refine ⟨(q.w 0-s*q.σ 0)/(r-s), -(q.w 0-r*q.σ 0)/(r-s), fun t => ?_⟩
  change q.σ t = _ * exp (r*t) + _ * exp (s*t)
  field_simp
  linear_combination const r s rs pr t - const s r (by rw [add_comm, rs]) (by rw [mul_comm,pr]) t

/-! ## Canonical pairing and probe response in the homogeneous problem -/

def canonical (H m ρ k : ℝ) (q : Fields) (t : ℝ) : ℂ :=
  I * (conj (q.φ t) * clockMomentum H m ρ k q t -
       conj (clockMomentum H m ρ k q t) * q.φ t +
       conj (q.σ t) * entropyMomentum H m ρ k q t -
       conj (entropyMomentum H m ρ k q t) * q.σ t)

theorem canonical_conserved (sol : EL H m ρ k q) (t u : ℝ) :
    canonical H m ρ k q t = canonical H m ρ k q u := by
  have d (s : ℝ) : HasDerivAt (canonical H m ρ k q) 0 s := by
    obtain ⟨hφ,hσ,hv,hw⟩ := sol s
    apply (((((hφ.star.mul hv).sub (hv.star.mul hφ)).add (hσ.star.mul hw)).sub
      (hw.star.mul hσ)).const_mul I).congr_deriv
    simp [clockForce_eq, entropyForce_eq, clockMomentum_eq, entropyMomentum_eq, scale, -ofReal_exp]
    ring
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t u

theorem heavy_canonical {u : ℝ} (hH : 0 < H) (hu : u^2 = (m+ρ^2)/H^2 - 9/4)
    (y : ℂ) (t : ℝ) :
    canonical H m ρ 0 (heavyWave H ρ u y) t = ↑(2*u*H*normSq y) := by
  obtain ⟨sol, hv⟩ := heavyWave_sol hH hu y
  rw [canonical_conserved sol t 0, canonical, hv, entropyMomentum_eq]
  simp [heavyWave, wave, scale, rate, ← mul_conj]
  simp only [map_ofNat]
  linear_combination -(2*(u:ℂ)*H*y*conj y)*I_sq

/-- The branch coefficient at t = 0, with z₀ = k/H and arbitrary constant phase.
    Here k is the positive label used in the normalization H/√(2k³), not a
    claim that the homogeneous trajectory solves the finite-k equations. -/
def branch (H ρ k u θ : ℝ) (d : ℂ) :=
  heavyWave H ρ u (d * exp (I * θ) *
    ↑(H * Real.sqrt ((k/H)^3) / Real.sqrt (2*k^3)))

theorem branch_canonical (hH : 0 < H) (hk : 0 < k) (hm : 9*H^2/4 < m+ρ^2)
    (d : ℂ) (θ t : ℝ) :
    EL H m ρ 0 (branch H ρ k (mu H m ρ) θ d) ∧
    canonical H m ρ 0 (branch H ρ k (mu H m ρ) θ d) t = ↑(mu H m ρ * ‖d‖^2) := by
  obtain ⟨_,hu,_⟩ := heavy_mu hH hm
  unfold branch
  refine ⟨(heavyWave_sol hH hu _).1, ?_⟩
  rw [heavy_canonical hH hu, ofReal_inj, normSq_eq_norm_sq, norm_mul, norm_mul, norm_exp]
  simp only [I_mul_re, ofReal_im, neg_zero, Real.exp_zero, mul_one, norm_real,
    Real.norm_eq_abs, mul_pow, div_pow, sq_abs]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

theorem unit_response (hH : 0 < H) (hk : 0 < k) (hm : 9*H^2/4 < m+ρ^2)
    (d : ℂ) (θ t : ℝ) :
    canonical H m ρ 0 (branch H ρ k (mu H m ρ) θ d) t = 1 ↔
      ‖d‖^2 = 1 / mu H m ρ := by
  have hp := (heavy_mu hH hm).1
  rw [(branch_canonical hH hk hm d θ t).2, ofReal_eq_one, eq_div_iff hp.ne', mul_comm]

theorem normalized_exists (hH : 0 < H) (hk : 0 < k) (hm : 9*H^2/4 < m+ρ^2) (θ : ℝ) :
    ∃ d : ℂ, EL H m ρ 0 (branch H ρ k (mu H m ρ) θ d) ∧
      ∀ t, canonical H m ρ 0 (branch H ρ k (mu H m ρ) θ d) t = 1 := by
  have hp := (heavy_mu hH hm).1
  refine ⟨↑(Real.sqrt (1/mu H m ρ)), (branch_canonical hH hk hm _ θ 0).1, fun t => ?_⟩
  rw [unit_response hH hk hm, norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]

/-! ## Exact spectrum for a locally frozen scale factor -/

theorem kernel_iff (a b c d : ℂ) :
    (∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ a*x+b*y = 0 ∧ c*x+d*y = 0) ↔ a*d-b*c = 0 := by
  constructor
  · rintro ⟨x,y,h,e₁,e₂⟩
    rcases h with hx|hy
    · apply (mul_eq_zero.mp (show (a*d-b*c)*x = 0 by
        linear_combination d * e₁ - b * e₂)).resolve_right hx
    · apply (mul_eq_zero.mp (show (a*d-b*c)*y = 0 by
        linear_combination a * e₂ - c * e₁)).resolve_right hy
  · intro h
    by_cases h₁ : a ≠ 0 ∨ b ≠ 0
    · exact ⟨-b,a,h₁.elim Or.inr (fun e => .inl (neg_ne_zero.mpr e)), by ring,
        by linear_combination h⟩
    push Not at h₁
    by_cases h₂ : c ≠ 0 ∨ d ≠ 0
    · exact ⟨-d,c,h₂.elim Or.inr (fun e => .inl (neg_ne_zero.mpr e)), by linear_combination -h,
        by ring⟩
    push Not at h₂
    exact ⟨1,0,.inl one_ne_zero, by simp [h₁.1], by simp [h₂.1]⟩

def planeExists (m ρ p : ℝ) (ω : ℂ) : Prop :=
  ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ EL 0 m ρ p (wave (-I*ω) x y)

/-- The dispersion relation is necessary and sufficient, including ω = 0. -/
theorem dispersion (m ρ p : ℝ) (ω : ℂ) :
    planeExists m ρ p ω ↔ (ω^2-p^2)*(ω^2-p^2-m) - ρ^2*ω^2 = 0 := by
  unfold planeExists
  simp_rw [wave_iff (.inl rfl)]
  rw [kernel_iff, mul_pow (-I) ω, neg_sq, I_sq, ofReal_zero]
  ring_nf
  rw [I_sq]
  ring_nf

def gap (m ρ p : ℝ) := Real.sqrt ((m+ρ^2)^2 + 4*ρ^2*p^2)
def upper (m ρ p : ℝ) := (2*p^2 + m+ρ^2 + gap m ρ p)/2
def lower (m ρ p : ℝ) := (2*p^2 + m+ρ^2 - gap m ρ p)/2

theorem spectrum_sum (m ρ p : ℝ) : upper m ρ p + lower m ρ p = 2*p^2 + (m+ρ^2) := by
  unfold upper lower
  ring

theorem spectrum_product (m ρ p : ℝ) : upper m ρ p * lower m ρ p = p^2*(p^2+m) := by
  have hg : gap m ρ p ^ 2 = (m+ρ^2)^2 + 4*ρ^2*p^2 := Real.sq_sqrt (by positivity)
  unfold upper lower
  linear_combination -hg/4

theorem spectrum (m ρ p : ℝ) (ω : ℂ) :
    planeExists m ρ p ω ↔ ω^2 = ↑(upper m ρ p) ∨ ω^2 = ↑(lower m ρ p) := by
  have hs := congrArg Complex.ofReal (spectrum_sum m ρ p)
  have hp := congrArg Complex.ofReal (spectrum_product m ρ p)
  push_cast at hs hp
  rw [dispersion, ← sub_eq_zero (a := ω^2) (b := ↑(upper m ρ p)), ← sub_eq_zero (a := ω^2) (b := ↑(lower m ρ p)),
    ← mul_eq_zero]
  apply iff_of_eq; congr 1
  linear_combination ω^2 * hs - hp

theorem upper_pos {p : ℝ} (hm : 0 < m+ρ^2) : 0 < upper m ρ p := by
  unfold upper
  have hd : 0 ≤ gap m ρ p := Real.sqrt_nonneg _
  nlinarith [sq_nonneg p]

theorem zero_momentum (hm : 0 < m+ρ^2) :
    upper m ρ 0 = m+ρ^2 ∧ lower m ρ 0 = 0 := by
  simp [upper, lower, gap, Real.sqrt_sq hm.le]

theorem lower_sign {p : ℝ} (hm : 0 < m+ρ^2) (hp : 0 < p) :
    (0 < lower m ρ p ↔ 0 < p^2 + m) ∧ (lower m ρ p < 0 ↔ p^2 + m < 0) ∧
      (lower m ρ p = 0 ↔ p^2 + m = 0) := by
  have e : lower m ρ p = p^2 / upper m ρ p * (p^2+m) := by
    rw [div_mul_eq_mul_div, eq_div_iff (upper_pos hm).ne', mul_comm, spectrum_product]
  have hq := div_pos (pow_pos hp 2) (upper_pos (p:=p) hm)
  rw [e, mul_pos_iff_of_pos_left hq, mul_eq_zero, or_iff_right hq.ne']
  exact ⟨Iff.rfl, by simpa using (mul_lt_mul_iff_right₀ hq (b := p^2+m) (c := 0)), Iff.rfl⟩

theorem negative_band {p : ℝ} (hm : 0 < m+ρ^2) (hp : 0 < p) :
    lower m ρ p < 0 ↔ m < 0 ∧ p < Real.sqrt (-m) := by
  rw [(lower_sign hm hp).2.1, Real.lt_sqrt hp.le]
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨_,h⟩
    linarith

theorem positive_band {p : ℝ} (hm : 0 < m+ρ^2) (hp : 0 < p) (hb : 0 ≤ m) :
    0 < upper m ρ p ∧ 0 < lower m ρ p :=
  ⟨upper_pos hm, (lower_sign hm hp).1.mpr (by positivity)⟩
