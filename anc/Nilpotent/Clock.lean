import Nilpotent.Frobenius

/-! # Completeness, frozen projection and the clock commutator for (5.5) -/
noncomputable section
namespace Nilpotent.Frobenius
open Nilpotent.Dynamics Complex Filter Topology
open scoped ComplexConjugate

variable {H m ρ k : ℝ} {r : ℂ} {x y : ℂ} {v w : ℕ → V}

theorem rec_conj (hv : ModeRec H m ρ k r x y v) :
    ModeRec H m ρ k (conj r) (conj x) (conj y) (star v) := by
  refine ⟨?_,?_,fun n => ?_⟩
  · funext i
    fin_cases i <;> simp [hv.1]
  · funext i
    have h := congrArg (conj : ℂ → ℂ) (congrFun hv.2.1 i)
    fin_cases i <;> simpa [dynamics, map_ofNat] using h
  · funext i
    have h := congrArg (conj : ℂ → ℂ) (congrFun (hv.2.2 n) i)
    fin_cases i <;> simpa [dynamics, gradient, freq, map_ofNat] using h

theorem rec_unique (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2)
    (hr : r.re = 0 ∨ r.re = -3*H ∨ r.re = -3*H/2)
    (hv : ModeRec H m ρ k r x y v) (hw : ModeRec H m ρ k r x y w) : v = w := by
  funext n
  induction n with
  | zero => rw [hv.1, hw.1]
  | succ n ih =>
    apply sub_eq_zero.mp
    apply nr hH hm hr n
    rw [smul_sub, map_sub, hv.2.2, hw.2.2, ih, add_sub_add_right_eq_sub]

theorem series_conj (H : ℝ) (r : ℂ) (v : ℕ → V) (t : ℝ) :
    star (series H r v t) = series H (conj r) (star v) t := by
  unfold series
  rw [tsum_star]
  apply tsum_congr
  intro n
  funext i
  simp [term, freq, ← Complex.exp_conj, map_ofNat]

structure Modes (H m ρ k : ℝ) where
  frozen : ℕ → V
  partner : ℕ → V
  heavy : ℕ → V
  f : ModeRec H m ρ k 0 1 0 frozen
  p : ModeRec H m ρ k (-3*H) m (-3*H*ρ) partner
  h : ModeRec H m ρ k (rate H (mu H m ρ)) (-ρ*1/rate H (mu H m ρ)) 1 heavy

theorem modes_exist (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) (k : ℝ) :
    Nonempty (Modes H m ρ k) := by
  obtain ⟨v,hv⟩ := frozen_exists hH hm k
  obtain ⟨w,hw⟩ := partner_exists hH hm k
  obtain ⟨u,hu⟩ := heavy_exists hH hm k (heavy_mu hH hm).2.1 (one_ne_zero (α:=ℂ))
  exact ⟨⟨v,w,u,hv,hw,hu⟩⟩

namespace Modes

variable (M : Modes H m ρ k)
def F := series H 0 M.frozen
def P := series H (-3*H) M.partner
def U := series H (rate H (mu H m ρ)) M.heavy
def D := series H (rate H (-mu H m ρ)) (star M.heavy)

theorem rate_star (u : ℝ) : conj (rate H u) = rate H (-u) := by
  simp [rate, map_ofNat]

theorem d : ModeRec H m ρ k (rate H (-mu H m ρ))
    (-ρ*1/rate H (-mu H m ρ)) 1 (star M.heavy) := by
  simpa [rate_star] using rec_conj M.h

theorem realF (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) (t : ℝ) :
    star (M.F t) = M.F t := by
  have hw : ModeRec H m ρ k 0 1 0 (star M.frozen) := by simpa using rec_conj M.f
  rw [F, series_conj, map_zero, rec_unique hH hm (.inl rfl) hw M.f]

theorem realP (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) (t : ℝ) :
    star (M.P t) = M.P t := by
  have hw : ModeRec H m ρ k (-3*H) m (-3*H*ρ) (star M.partner) := by
    simpa [map_ofNat] using rec_conj M.p
  rw [P, series_conj, show conj (-3*(H:ℂ)) = -3*H by simp [map_ofNat],
    rec_unique hH hm (.inr (.inl (by simp))) hw M.p]

theorem starU (t : ℝ) : star (M.U t) = M.D t := by
  rw [U, D, series_conj, rate_star]

theorem solF (hH : 0 < H) : EL H m ρ k (pack M.F) :=
  finite_solution hH (by simp) M.f.2
theorem solP (hH : 0 < H) : EL H m ρ k (pack M.P) :=
  finite_solution hH (by simp; linarith) M.p.2
theorem solU (hH : 0 < H) : EL H m ρ k (pack M.U) :=
  finite_solution hH (by simp [rate,div_ofNat_re]; linarith) M.h.2
theorem solD (hH : 0 < H) : EL H m ρ k (pack M.D) :=
  finite_solution hH (by simp [rate,div_ofNat_re]; linarith) M.d.2

def charge (H m ρ : ℝ) : ℂ := 3*H*(m+(ρ:ℂ)^2)
theorem charge_ne (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) : charge H m ρ ≠ 0 := by
  have hp : 0 < 3*H*(m+ρ^2) := mul_pos (by positivity) (by nlinarith)
  simpa [charge] using ofReal_ne_zero.mpr hp.ne'

theorem PF (hH : 0 < H) (t : ℝ) :
    W H ρ t (M.P t) (M.F t) = charge H m ρ := partner_pair hH M.p M.f t
theorem PU (hH : 0 < H) (t : ℝ) : W H ρ t (M.P t) (M.U t) = 0 :=
  partner_heavy hH M.p M.h t
theorem PD (hH : 0 < H) (t : ℝ) : W H ρ t (M.P t) (M.D t) = 0 :=
  partner_heavy hH M.p M.d t
theorem UD (hH : 0 < H) (t : ℝ) :
    W H ρ t (M.U t) (M.D t) = 2*I*mu H m ρ*H := by
  simpa only [U,D,mul_one] using heavy_pair hH M.h M.d t

theorem UD_ne (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) (t : ℝ) :
    W H ρ t (M.U t) (M.D t) ≠ 0 := by
  rw [M.UD hH]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
    (ofReal_ne_zero.mpr (heavy_mu hH hm).1.ne')) (ofReal_ne_zero.mpr hH.ne')

def combo (t : ℝ) : V →ₗ[ℂ] V where
  toFun c := c 0 • M.F t + c 1 • M.P t + c 2 • M.U t + c 3 • M.D t
  map_add' := by intro c d; simp only [Pi.add_apply, add_smul]; abel
  map_smul' := by intro c d; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add,
    RingHom.id_apply]

theorem W_combo (t : ℝ) (c z : V) :
    W H ρ t z (M.combo t c) =
      c 0 * W H ρ t z (M.F t) + c 1 * W H ρ t z (M.P t) +
      c 2 * W H ρ t z (M.U t) + c 3 * W H ρ t z (M.D t) := by
  simp [combo, W, ω]
  ring

theorem W_zero (H ρ t : ℝ) (z : V) : W H ρ t z 0 = 0 := by simp [W,ω]

theorem independent (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) (t : ℝ) :
    Function.Injective (M.combo t) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have p (z : V) := (M.W_combo t c z).symm.trans
    (show W H ρ t z (M.combo t c) = 0 by rw [hc,W_zero])
  have h₀ : c 0 = 0 := by
    have e := p (M.P t)
    rw [M.PF hH, W_same, M.PU hH, M.PD hH] at e
    simpa [charge_ne hH hm] using e
  have h₃ : c 3 = 0 := by
    have e := p (M.U t)
    rw [h₀, W_same, W_swap H ρ t (M.U t) (M.P t), M.PU hH] at e
    simpa [M.UD_ne hH hm t] using e
  have h₂ : c 2 = 0 := by
    have e := p (M.D t)
    rw [h₀, h₃, W_swap H ρ t (M.D t) (M.P t), M.PD hH, W_swap H ρ t (M.D t) (M.U t)] at e
    simpa [M.UD_ne hH hm t] using e
  have h₁ : c 1 = 0 := by
    have e := p (M.F t)
    rw [h₀,h₂,h₃,W_swap H ρ t (M.F t) (M.P t), M.PF hH] at e
    simpa [charge_ne hH hm] using e
  funext i
  fin_cases i <;> simp [h₀,h₁,h₂,h₃]

theorem spanning (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) (t : ℝ) :
    Function.Surjective (M.combo t) :=
  LinearMap.injective_iff_surjective.mp (M.independent hH hm t)

theorem linear_sol {X Y : ℝ → V} (a b : ℂ) (hx : EL H m ρ k (pack X))
    (hy : EL H m ρ k (pack Y)) :
    EL H m ρ k (pack (fun t => a • X t + b • Y t)) := by
  rw [el_iff_motion] at *
  intro t
  obtain ⟨e,f,g,h⟩ := hx t
  obtain ⟨i,j,l,o⟩ := hy t
  refine ⟨(e.const_mul a).add (i.const_mul b), (f.const_mul a).add (j.const_mul b),
    ((g.const_mul a).add (l.const_mul b)).congr_deriv ?_,
    ((h.const_mul a).add (o.const_mul b)).congr_deriv ?_⟩ <;> simp [pack] <;> ring

theorem combo_sol (hH : 0 < H) (c : V) :
    EL H m ρ k (pack (fun t => M.combo t c)) := by
  have p := linear_sol (c 0) (c 1) (M.solF hH) (M.solP hH)
  have q := linear_sol (c 2) (c 3) (M.solU hH) (M.solD hH)
  simpa [combo, add_assoc] using linear_sol 1 1 p q

theorem W_nondeg (H ρ t : ℝ) {x y : V} (e : ∀ z : V, W H ρ t z x = W H ρ t z y) :
    x = y := by
  have a (z : V) := mul_left_cancel₀ (pow_ne_zero 3 (scale_ne H t)) (e z)
  have p := a ![0,0,1,0]
  have q := a ![0,0,0,1]
  have u := a ![1,0,0,0]
  have v' := a ![0,1,0,0]
  simp [ω] at p q u v'
  rw [p] at v'
  rw [q] at u
  funext i
  fin_cases i <;> simp_all

include M in
theorem ivp (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) {X Y : ℝ → V}
    (hx : EL H m ρ k (pack X)) (hy : EL H m ρ k (pack Y))
    (s : ℝ) (e : X s = Y s) (t : ℝ) : X t = Y t := by
  apply W_nondeg H ρ t
  intro z
  obtain ⟨c,rfl⟩ := M.spanning hH hm t z
  rw [W_const (M.combo_sol hH c) hx t s, W_const (M.combo_sol hH c) hy t s, e]

theorem complete (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) {X : ℝ → V}
    (hx : EL H m ρ k (pack X)) :
    ∃! c : V, ∀ t, M.combo t c = X t := by
  obtain ⟨c,hc⟩ := M.spanning hH hm 0 (X 0)
  exact ⟨c, M.ivp hH hm (M.combo_sol hH c) hx 0 hc, fun a ha =>
    M.independent hH hm 0 ((ha 0).trans hc.symm)⟩

theorem decays (hH : 0 < H) (hr : r.re < 0) (hv : ModeRec H m ρ k r x y v) :
    Tendsto (series H r v) atTop (𝓝 0) := by
  have h := (exp_zero hr).smul (leading hH hv.2)
  rw [zero_smul] at h
  exact h.congr (fun t => (factor hH hv.2 t).symm)

theorem combo_limit (hH : 0 < H) (c : V) :
    Tendsto (fun t => M.combo t c) atTop (𝓝 ![c 0,0,0,0]) := by
  have f : Tendsto M.F atTop (𝓝 (M.frozen 0)) := leading hH M.f.2
  have p : Tendsto M.P atTop (𝓝 0) := decays hH (by simp; linarith) M.p
  have u : Tendsto M.U atTop (𝓝 0) := decays hH (by simp [rate,div_ofNat_re]; linarith) M.h
  have d : Tendsto M.D atTop (𝓝 0) := decays hH (by simp [rate,div_ofNat_re]; linarith) M.d
  have h := (((f.const_smul (c 0)).add (p.const_smul (c 1))).add (u.const_smul (c 2))).add
    (d.const_smul (c 3))
  simp only [smul_zero, add_zero, M.f.1] at h
  rw [show c 0 • ![(1:ℂ),0,0*1,0*0] = ![c 0,0,0,0] by
    funext i; fin_cases i <;> simp] at h
  exact h

theorem projection (hH : 0 < H) (hm : 9*H^2/4 < m+ρ^2) {X : ℝ → V}
    (hx : EL H m ρ k (pack X)) (t : ℝ) :
    Tendsto X atTop (𝓝 ![W H ρ t (M.P t) (X t) / charge H m ρ,0,0,0]) := by
  obtain ⟨c,hc,_⟩ := M.complete hH hm hx
  have e : W H ρ t (M.P t) (X t) / charge H m ρ = c 0 := by
    rw [← hc, M.W_combo, W_same, M.PF hH, M.PU hH, M.PD hH]
    simp [charge_ne hH hm]
  rw [e]
  exact (M.combo_limit hH c).congr hc

theorem canonical_eq (X : ℝ → V) (H m ρ k t : ℝ) :
    canonical H m ρ k (pack X) t = I * W H ρ t (star (X t)) (X t) := by
  simp [canonical, clockMomentum_eq, entropyMomentum_eq, pack, W, ω, scale, -ofReal_exp]
  ring

theorem canonical_heavy (hH : 0 < H) (a : ℂ) (t : ℝ) :
    canonical H m ρ k (pack (fun s => a • M.U s)) t = ↑(2*mu H m ρ*H*‖a‖^2 : ℝ) := by
  rw [canonical_eq, star_smul, M.starU, W_smul] 
  have e := (W_swap H ρ t (M.D t) (M.U t)).trans (congrArg Neg.neg (M.UD hH t))
  unfold W at e
  rw [← normSq_eq_norm_sq]
  push_cast
  simp only [star_def, ← mul_conj]
  linear_combination I*a*conj a * e - 2*mu H m ρ*H*a*conj a*I_sq

def ampl (H k θ : ℝ) (d : ℂ) :=
  d * exp (I * θ) * ↑(H * Real.sqrt ((k/H)^3) / Real.sqrt (2*k^3))

theorem response (hH : 0 < H) (hk : 0 < k) (hm : 9*H^2/4 < m+ρ^2)
    (d : ℂ) (θ t : ℝ) :
    canonical H m ρ k (pack (fun s => ampl H k θ d • M.U s)) t = 1 ↔
      ‖d‖^2 = 1 / mu H m ρ := by
  rw [M.canonical_heavy hH, ← unit_response hH hk hm d θ t, branch,
    heavy_canonical hH (heavy_mu hH hm).2.1, normSq_eq_norm_sq]
  rfl
