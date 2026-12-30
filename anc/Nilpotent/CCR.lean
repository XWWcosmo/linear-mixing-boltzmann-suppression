import Nilpotent.Clock
import Nilpotent.Branches

/-! # Canonical columns, the frozen commutator and (5.8)
Use the two incident columns with canonical normalization 2 at H=k=1.
A separate real-time matching theorem must supply the columns and reflection data.
-/
noncomputable section
namespace Nilpotent.Frobenius
open Nilpotent.Dynamics Nilpotent.Reflection Complex
open scoped ComplexConjugate Real

variable {ρ t m : ℝ}

theorem W_star (ρ t : ℝ) (x y : V) :
    W 1 ρ t (star x) (star y) = conj (W 1 ρ t x y) := by
  simp [W,ω,scale,-ofReal_exp]

def synth (e : Fin 2 → V) : V →ₗ[ℂ] V where
  toFun c := c 0 • e 0 + c 1 • e 1 + c 2 • star (e 0) + c 3 • star (e 1)
  map_add' := by intro c d; simp only [Pi.add_apply, add_smul]; abel
  map_smul' := by intro c d; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add,
    RingHom.id_apply]

theorem W_synth (ρ t : ℝ) (e : Fin 2 → V) (c z : V) :
    W 1 ρ t z (synth e c) = c 0 * W 1 ρ t z (e 0) + c 1 * W 1 ρ t z (e 1) +
      c 2 * W 1 ρ t z (star (e 0)) + c 3 * W 1 ρ t z (star (e 1)) := by
  simp [synth,W,ω]
  ring

theorem synth_coeff {e : Fin 2 → V}
    (hx : ∀ i j, W 1 ρ t (star (e i)) (e j) = if i = j then -2*I else 0)
    (hy : ∀ i j, W 1 ρ t (e i) (e j) = 0) (c : V) :
    W 1 ρ t (star (e 0)) (synth e c) = -2*I*c 0 ∧
    W 1 ρ t (star (e 1)) (synth e c) = -2*I*c 1 ∧
    W 1 ρ t (e 0) (synth e c) = 2*I*c 2 ∧ W 1 ρ t (e 1) (synth e c) = 2*I*c 3 := by
  have hz (i j : Fin 2) : W 1 ρ t (e i) (star (e j)) = if j=i then 2*I else 0 := by
    rw [W_swap,hx]
    split <;> ring
  simp [W_synth,W_star,hx,hy,hz,mul_comm]

theorem reconstruct {e : Fin 2 → V}
    (hx : ∀ i j, W 1 ρ t (star (e i)) (e j) = if i=j then -2*I else 0)
    (hy : ∀ i j, W 1 ρ t (e i) (e j) = 0) (x : V) :
    (-2*I) • x = W 1 ρ t (star (e 0)) x • e 0 + W 1 ρ t (star (e 1)) x • e 1 -
      W 1 ρ t (e 0) x • star (e 0) - W 1 ρ t (e 1) x • star (e 1) := by
  have hin : Function.Injective (synth e) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have h := synth_coeff hx hy c
    simp [hc, Modes.W_zero, eq_comm, I_ne_zero] at h
    funext i
    fin_cases i <;> simp [← h.1, ← h.2.1, ← h.2.2.1, ← h.2.2.2]
  obtain ⟨c,rfl⟩ := LinearMap.injective_iff_surjective.mp hin x
  obtain ⟨a,b,d,f⟩ := synth_coeff hx hy c
  rw [a,b,d,f]
  simp only [synth,LinearMap.coe_mk,AddHom.coe_mk]
  module

namespace Modes

def mirror (c : V) : V := ![conj (c 0), conj (c 1), conj (c 3), conj (c 2)]

variable (M : Modes 1 m ρ 1) (c : Fin 2 → V)

theorem combo_star (hm : 9*(1:ℝ)^2/4 < m+ρ^2) (t : ℝ) (a : V) :
    star (M.combo t a) = M.combo t (mirror a) := by
  have hd : star (M.D t) = M.U t := by rw [← M.starU,star_star]
  simp [combo,mirror,star_smul,hd,M.realF one_pos hm,M.realP one_pos hm,M.starU,
    add_assoc,add_comm]

theorem coeff_identity (hm : 9*(1:ℝ)^2/4 < m+ρ^2)
    (hx : ∀ i j, W 1 ρ t (star (M.combo t (c i))) (M.combo t (c j)) =
      if i=j then -2*I else 0)
    (hy : ∀ i j, W 1 ρ t (M.combo t (c i)) (M.combo t (c j)) = 0) (a : V) (i : Fin 4) :
    -2*I*a i = W 1 ρ t (M.combo t (mirror (c 0))) (M.combo t a) * c 0 i +
      W 1 ρ t (M.combo t (mirror (c 1))) (M.combo t a) * c 1 i -
      W 1 ρ t (M.combo t (c 0)) (M.combo t a) * mirror (c 0) i -
      W 1 ρ t (M.combo t (c 1)) (M.combo t a) * mirror (c 1) i := by
  have e := reconstruct (e:=fun j => M.combo t (c j)) hx hy (M.combo t a)
  simp only [M.combo_star hm, ← map_smul, ← map_add, ← map_sub] at e
  exact congrFun (M.independent one_pos hm t e) i

def row (c : Fin 2 → V) (a : Fin 4) (i : Fin 2) : ℂ := c i a

variable (hm : 9*(1:ℝ)^2/4 < m+ρ^2)
    (hx : ∀ i j, W 1 ρ t (star (M.combo t (c i))) (M.combo t (c j)) =
      if i=j then -2*I else 0)
    (hy : ∀ i j, W 1 ρ t (M.combo t (c i)) (M.combo t (c j)) = 0)

theorem projP (t : ℝ) (a : V) :
    W 1 ρ t (M.combo t a) (M.P t) = -charge 1 m ρ * a 0 := by
  rw [W_swap, M.W_combo, W_same, M.PF one_pos, M.PU one_pos, M.PD one_pos]; ring

theorem projU (t : ℝ) (a : V) :
    W 1 ρ t (M.combo t a) (M.U t) = W 1 ρ t (M.F t) (M.U t) * a 0 - 2*I*mu 1 m ρ * a 3 := by
  rw [W_swap, M.W_combo, W_same, W_swap 1 ρ t (M.U t) (M.F t),
    W_swap 1 ρ t (M.U t) (M.P t), M.PU one_pos, M.UD one_pos,ofReal_one]
  ring

include hm hx hy

theorem clock_relation (i : Fin 4) :
    -2*I*(![(0:ℂ),1,0,0] i) =
      (-charge 1 m ρ) * (conj (c 0 0)*c 0 i + conj (c 1 0)*c 1 i -
        c 0 0*mirror (c 0) i - c 1 0*mirror (c 1) i) := by
  have h := M.coeff_identity c hm hx hy ![0,1,0,0] i
  rw [show M.combo t ![0,1,0,0] = M.P t by simp [combo], M.projP,M.projP,
    M.projP,M.projP] at h
  rw [h]
  simp only [show ∀ a, mirror a 0 = conj (a 0) from fun _ => rfl]
  ring

theorem mixed : innerRow (row c 0) (row c 2) = star (innerRow (row c 0) (row c 3)) := by
  have h := M.clock_relation c hm hx hy 2
  simp only [mirror, Matrix.cons_val, mul_zero] at h
  have e := (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (charge_ne one_pos hm))
  have f := congrArg (conj : ℂ → ℂ) e
  simp only [map_add,map_sub,map_mul,map_zero,starRingEnd_self_apply] at f
  simp only [innerRow_sum, Fin.sum_univ_two, row, star_def, map_add,map_mul,
    starRingEnd_self_apply]
  linear_combination f

theorem power_pos : 0 < mass (row c 0) := by
  have h := M.clock_relation c hm hx hy 1
  simp only [mass, Fin.sum_univ_two, row]
  by_cases h₀ : c 0 0 = 0
  · by_cases h₁ : c 1 0 = 0
    · simp [h₀,h₁,I_ne_zero] at h
    · positivity
  · positivity

theorem row_norm : mu 1 m ρ * (mass (row c 2) - mass (row c 3)) = 1 := by
  have h := M.clock_relation c hm hx hy 2
  simp only [mirror, Matrix.cons_val, mul_zero] at h
  have e := (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (charge_ne one_pos hm))
  have a := M.coeff_identity c hm hx hy ![0,0,1,0] 2
  rw [show M.combo t ![0,0,1,0] = M.U t by simp [combo], M.projU,M.projU,
    M.projU,M.projU] at a
  simp [mirror] at a
  apply ofReal_injective
  apply mul_left_cancel₀ (show (2:ℂ)*I ≠ 0 by exact mul_ne_zero (by norm_num) I_ne_zero)
  simp only [mass,Fin.sum_univ_two,row,← normSq_eq_norm_sq,ofReal_mul,ofReal_add,ofReal_sub,
    ofReal_one,← mul_conj]
  linear_combination a + W 1 ρ t (M.F t) (M.U t) * e

def correlator (M : Modes 1 m ρ 1) (c : Fin 2 → V) (s : ℝ) :=
  (1/2:ℂ) • (c 0 0 • star (M.combo s (c 0)) + c 1 0 • star (M.combo s (c 1)))

theorem commutator :
    M.correlator c t - star (M.correlator c t) =
      (-I / charge 1 m ρ) • M.P t := by
  have h := reconstruct (e:=fun j => M.combo t (c j)) hx hy (M.P t)
  simp only [M.combo_star hm, M.projP, show ∀ a, mirror a 0 = conj (a 0) from fun _ => rfl] at h
  unfold correlator
  rw [star_smul,star_add,star_smul,star_smul,star_star,star_star,M.combo_star hm,
    M.combo_star hm]
  have hn := charge_ne one_pos hm
  funext i
  have h' := congrFun h i
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,star_def,map_div₀,
    map_one,map_ofNat] at h' ⊢
  field_simp
  linear_combination -h'

omit hm hx hy in
theorem scaledMass (a : ℝ) (x : Fin 2 → ℂ) :
    mass (fun i => (a:ℂ) * x i) = a^2 * mass x := by
  simp only [mass,Fin.sum_univ_two,norm_mul,mul_pow,norm_real,Real.norm_eq_abs,sq_abs]
  ring

omit hm hx hy in
theorem scaledRow (a b : ℝ) (x y : Fin 2 → ℂ) :
    innerRow (fun i => (a:ℂ) * x i) (fun i => (b:ℂ) * y i) =
      a*b*innerRow x y := by
  simp only [innerRow_sum,Fin.sum_univ_two,map_mul,conj_ofReal]
  ring

def rms (c : Fin 2 → V) := Real.sqrt (mass (row c 0))
def clockRow (c : Fin 2 → V) (i : Fin 2) := ↑((rms c)⁻¹) * c i 0

theorem residue (hρ : 0 ≤ ρ)
    (hf : c 0 0 = -conj (c 1 0) * Real.exp (-(π*ρ/2)))
    (hb₀ : c 0 3 = -I * (Real.exp (-(π*mu 1 m ρ)) : ℝ) * conj (c 1 2) * Real.exp (-(π*ρ/2)))
    (hb₁ : c 1 3 = -I * (Real.exp (-(π*mu 1 m ρ)) : ℝ) * conj (c 0 2) * Real.exp (π*ρ/2)) :
    ‖innerRow (clockRow c) (row c 2)‖^2 = Signals.C (mu 1 m ρ) ρ := by
  have hp := M.power_pos c hm hx hy
  have hu := (heavy_mu one_pos hm).1
  let u := Real.sqrt (mu 1 m ρ)
  have pu : 0 < u := Real.sqrt_pos.mpr hu
  have su : u^2 = mu 1 m ρ := Real.sq_sqrt hu.le
  let z := fun j i => (u:ℂ) * row c j i
  have dd : ‖((u:ℂ)⁻¹)‖^2 = 1 / mu 1 m ρ := by
    rw [norm_inv, norm_real, Real.norm_eq_abs, inv_pow, sq_abs, su,one_div]
  have nn : mass (clockRow c) = 1 := by
    change mass (fun i => ↑((rms c)⁻¹) * row c 0 i) = 1
    rw [scaledMass,inv_pow,rms,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have fn : clockRow c 0 = -conj (clockRow c 1) * Real.exp (-(π*ρ/2)) := by
    unfold clockRow
    rw [map_mul,conj_ofReal,hf]
    ring
  have ab : mass (z 2) - mass (z 3) = 1 := by
    unfold z
    rw [scaledMass,scaledMass,su,← mul_sub]
    exact M.row_norm c hm hx hy
  have mix : innerRow (clockRow c) (z 2) = star (innerRow (clockRow c) (z 3)) := by
    change innerRow (fun i => ↑((rms c)⁻¹) * row c 0 i) _ =
      star (innerRow (fun i => ↑((rms c)⁻¹) * row c 0 i) _)
    unfold z
    rw [scaledRow,scaledRow,M.mixed c hm hx hy,star_def,map_mul,map_mul,conj_ofReal,conj_ofReal]
  have eq : (u:ℂ)⁻¹ * innerRow (clockRow c) (z 2) = innerRow (clockRow c) (row c 2) := by
    simp only [z,innerRow_sum,Fin.sum_univ_two,map_mul,conj_ofReal]
    have hn := ofReal_ne_zero.mpr pu.ne'
    field_simp
  rw [← eq]
  apply Branches.closed hu hρ (clockRow c) (z 2) (z 3) _ dd nn fn _ _ ab mix
  · simp only [z,row,hb₀,map_mul,conj_ofReal]
    ring
  · simp only [z,row,hb₁,map_mul,conj_ofReal]
    ring
