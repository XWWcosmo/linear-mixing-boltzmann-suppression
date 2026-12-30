import Nilpotent.Fock

/-!
# The dimensionful and unit systems for the closed clock–entropy pair

The transformation combines a time translation and a dilation. The field
scale is fixed independently of the choice of state. We check the original
Euler–Lagrange equations in both directions and the conserved bilinear form.
-/
noncomputable section
namespace Nilpotent.Units
open Nilpotent.Dynamics Nilpotent.Frobenius Nilpotent.Reflection Complex Filter Topology
open scoped ComplexConjugate

def time (H k t : ℝ) := H*t - Real.log (k/H)
def back (H k s : ℝ) := (s + Real.log (k/H)) / H
def amp (H k : ℝ) := H / Real.sqrt (k^3)
variable {H k m ρ : ℝ}

theorem time_back (hH : 0 < H) (k s : ℝ) : time H k (back H k s) = s := by
  rw [time, back, mul_div_cancel₀ _ hH.ne', add_sub_cancel_right]

theorem back_time (hH : 0 < H) (k t : ℝ) : back H k (time H k t) = t := by
  rw [time, back, sub_add_cancel, mul_div_cancel_left₀ _ hH.ne']

theorem time_limit (hH : 0 < H) (k : ℝ) : Tendsto (time H k) atTop atTop :=
  by
    have ht : Tendsto (fun t : ℝ => H*t) atTop atTop := tendsto_id.const_mul_atTop hH
    exact tendsto_atTop.2 fun x => (ht.eventually (eventually_ge_atTop (x + Real.log (k/H)))).mono
      fun t h => le_sub_iff_add_le.mpr h

theorem scale_time (hH : 0 < H) (hk : 0 < k) (t : ℝ) :
    scale 1 (time H k t) = scale H t * (H:ℂ) / k := by
  unfold time scale
  rw [one_mul, Real.exp_sub, Real.exp_log (div_pos hk hH)]
  push_cast
  field_simp

theorem amp_pos (hH : 0 < H) (hk : 0 < k) : 0 < amp H k := by unfold amp; positivity

def pull (H k : ℝ) (a : ℂ) (f : ℝ → ℂ) := fun t => a * f (time H k t)

theorem deriv_iff (hH : 0 < H) (k : ℝ) {a : ℂ} (ha : a ≠ 0)
    (f : ℝ → ℂ) (b : ℂ) (t : ℝ) :
    HasDerivAt (pull H k a f) (a * H * b) t ↔ HasDerivAt f b (time H k t) := by
  have ht : HasDerivAt (time H k) H t := by
    apply (((hasDerivAt_id' t).const_mul H).sub_const (Real.log (k/H))).congr_deriv; ring
  have hr : HasDerivAt (back H k) (1/H) (time H k t) :=
    ((hasDerivAt_id' _).add_const _).div_const _
  constructor
  · intro h
    have hd := (h.scomp_of_eq _ hr (back_time hH k t).symm).const_mul a⁻¹
    have he : (fun y => a⁻¹ * (pull H k a f ∘ back H k) y) = f := by
      funext y
      rw [Function.comp_apply, pull, time_back hH, inv_mul_cancel_left₀ ha]
    rw [he] at hd
    apply hd.congr_deriv
    rw [Complex.real_smul, ofReal_div, ofReal_one]
    have := ofReal_ne_zero.mpr hH.ne'
    field_simp
  intro h
  apply ((h.scomp t ht).const_mul a).congr_deriv
  rw [Complex.real_smul, mul_assoc]

def lift (H k : ℝ) (a : ℂ) (f : Fields) : Fields :=
  ⟨pull H k a f.φ, pull H k a f.σ, pull H k (a*H) f.v, pull H k (a*H) f.w⟩

def lower (H k : ℝ) (a : ℂ) (f : Fields) : Fields :=
  ⟨fun s => f.φ (back H k s) / a, fun s => f.σ (back H k s) / a,
   fun s => f.v (back H k s) / (a*H), fun s => f.w (back H k s) / (a*H)⟩

theorem inverse (hH : 0 < H) (k : ℝ) {a : ℂ} (ha : a ≠ 0) (f : Fields) :
    lift H k a (lower H k a f) = f ∧ lower H k a (lift H k a f) = f := by
  have hn := mul_ne_zero ha (ofReal_ne_zero.mpr hH.ne')
  cases f
  simp [lift, pull, lower, funext_iff, back_time hH, time_back hH, ha, hn,
    mul_div_cancel₀ _ ha, mul_div_cancel₀ _ hn]

set_option maxHeartbeats 600000 in
theorem units (hH : 0 < H) (hk : 0 < k) {a : ℂ} (ha : a ≠ 0) (f : Fields) :
    EL H m ρ k (lift H k a f) ↔ EL 1 (m/H^2) (ρ/H) 1 f := by
  have hn := ofReal_ne_zero.mpr hH.ne'
  have hk' := ofReal_ne_zero.mpr hk.ne'
  have hs : Function.Surjective (time H k) := fun s => ⟨_, time_back hH k s⟩
  rw [el_iff_motion, el_iff_motion, Motion, Motion]
  conv_rhs => rw [hs.forall]
  apply forall_congr'
  intro t
  simp only [lift]
  rw [← deriv_iff hH k ha f.φ, ← deriv_iff hH k ha f.σ,
    ← deriv_iff hH k (mul_ne_zero ha hn) f.v, ← deriv_iff hH k (mul_ne_zero ha hn) f.w]
  simp only [pull, scale_time hH hk]
  push_cast
  have hz := scale_ne H t
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr
  · apply iff_of_eq
    apply congrArg (fun z => HasDerivAt (pull H k (a*H) f.v) z t)
    field_simp
  · apply iff_of_eq
    apply congrArg (fun z => HasDerivAt (pull H k (a*H) f.w) z t)
    field_simp

def state (H : ℝ) (a : ℂ) (X : V) : V := ![a*X 0, a*X 1, a*H*X 2, a*H*X 3]

theorem pack_lift (H k : ℝ) (a : ℂ) (X : ℝ → V) :
    pack (fun t => state H a (X (time H k t))) = lift H k a (pack X) := rfl

theorem W_state (hH : 0 < H) (hk : 0 < k) (ρ t : ℝ) (a b : ℂ) (X Y : V) :
    W H ρ t (state H (amp H k * a) X) (state H (amp H k * b) Y) =
      a*b * W 1 (ρ/H) (time H k t) X Y := by
  have hn := ofReal_ne_zero.mpr hH.ne'
  have hk' := ofReal_ne_zero.mpr hk.ne'
  have hp : (amp H k : ℂ)^2 = (H:ℂ)^2 / (k:ℂ)^3 := by
    rw [← ofReal_pow, amp, div_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hw : ∀ c d : ℂ, ω ρ (state H c X) (state H d Y) =
      c*d*H * ω (ρ/H) X Y := by
    intro c d
    simp [state, ω]
    field_simp
  rw [W, W, hw, scale_time hH hk,
    show (amp H k : ℂ) * a * (amp H k * b) = (amp H k : ℂ)^2 * a*b by ring, hp]
  field_simp

theorem pairing (hH : 0 < H) (hk : 0 < k) (ρ t : ℝ) (X Y : V) :
    W H ρ t (state H (amp H k) X) (state H (amp H k) Y) =
      W 1 (ρ/H) (time H k t) X Y := by
  simpa using W_state hH hk ρ t 1 1 X Y

theorem unit_mu (hH : 0 < H) (m ρ : ℝ) :
    mu 1 (m/H^2) (ρ/H) = mu H m ρ := by
  unfold mu
  congr 2
  field_simp

theorem heavy (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) :
    9*(1:ℝ)^2/4 < m/H^2 + (ρ/H)^2 := by
  field_simp
  linarith


open Nilpotent.Frobenius.Modes Nilpotent.Incoming

theorem conjugate (H a : ℝ) (X : V) : star (state H a X) = state H a (star X) := by
  funext i
  fin_cases i <;> simp [state]

theorem physical_pair (hH : 0 < H) (hk : 0 < k) (ρ t : ℝ) (X Y : V) :
    W H ρ t (star (state H (↑(amp H k / Real.sqrt 2)) X))
      (state H (↑(amp H k / Real.sqrt 2)) Y) =
      W 1 (ρ/H) (time H k t) (star X) Y / 2 := by
  rw [conjugate, ofReal_div, div_eq_mul_inv (↑(amp H k):ℂ), W_state hH hk,
    ← sq, inv_pow, ← ofReal_pow, Real.sq_sqrt (by norm_num), ofReal_ofNat]
  ring

theorem amp_sq (_hH : 0 < H) (hk : 0 < k) : (amp H k)^2 = H^2/k^3 := by
  rw [amp, div_pow, Real.sq_sqrt (by positivity)]

variable (M : Modes 1 (m/H^2) (ρ/H) 1) (c : J → V)

/-- Physical columns in the same norm-two convention as Fock.field. -/
def column (i : J) (t : ℝ) := state H (amp H k) (M.combo (time H k t) (c i))

theorem column_el (hH : 0 < H) (hk : 0 < k) (i : J) :
    EL H m ρ k (pack (column (k:=k) M c i)) := by
  apply (units hH hk (ofReal_ne_zero.mpr (amp_pos hH hk).ne')
    (pack (fun t => M.combo t (c i)))).mpr
  exact M.combo_sol one_pos _

def measured (k : ℝ) (s t : ℝ) (j : Fin 4) :=
  Fock.field (fun i => column (k:=k) M c i s 0)
    (Fock.field (fun i => column (k:=k) M c i t j) Fock.vac) 0 0

theorem two_point (hH : 0 < H) (hk : 0 < k) (s t : ℝ) (j : Fin 4) (hj : j=0 ∨ j=1) :
    measured M c k s t j =
      (↑(H^2/k^3:ℝ) : ℂ) * Fock.Wightman M c (time H k s) (time H k t) j := by
  rw [measured, Fock.Wightman, Fock.two_point, Fock.two_point, ← amp_sq hH hk, ofReal_pow]
  rcases hj with rfl | rfl <;>
    simp [innerRow_sum, Fin.sum_univ_two, column, state, Fock.mode] <;> ring

theorem frozen_power (hH : 0 < H) (hk : 0 < k) :
    Tendsto (fun s => measured M c k s s 0) atTop
      (𝓝 (↑(H^2/(2*k^3) * mass (row c 0) : ℝ) : ℂ)) := by
  simp_rw [two_point M c hH hk _ _ _ (Or.inl rfl)]
  have h := ((Fock.power M c).comp (time_limit hH k)).const_mul (↑(H^2/k^3:ℝ) : ℂ)
  convert h using 2
  · rfl
  push_cast
  ring

theorem physical_signal (hH : 0 < H) (hk : 0 < k) (hm : 9*H^2/4 < m+ρ^2)
    (hi : ∀ i, Asym M (c i) (bd i)) (t : ℝ) :
    Tendsto (fun s => measured M c k s t 1 / measured M c k s s 0) atTop
      (𝓝 (M.mixedSignal c (time H k t))) := by
  have hp : (↑(H^2/k^3:ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  simp_rw [two_point M c hH hk _ _ _ (Or.inl rfl), two_point M c hH hk _ _ _ (Or.inr rfl),
    mul_div_mul_left _ _ hp]
  exact (Fock.normalized M c (heavy hH hm) hi (time H k t)).comp (time_limit hH k)

end Nilpotent.Units
