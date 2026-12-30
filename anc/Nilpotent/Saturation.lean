import Nilpotent.PairFamily
import Nilpotent.ToyLimit

/-! Exact unequal-speed entropy residue, p. 27, after (5.8). -/
noncomputable section
namespace Nilpotent.Toy
open Complex Matrix General Channels Reflection General.Even
open scoped ComplexConjugate Real
local notation "J" => Fin 2

theorem equal_overlap {μ κ : ℝ} {n a b : J → ℂ} (hμ : 0 < μ)
    (hn : mass n = 1) (hf : n = -T (S κ) n)
    (hb : b = (-I*↑(Real.exp (-(π*μ)))) • T (S κ) a)
    (hd : mass a - mass b = 1) (hc : innerRow n a = star (innerRow n b)) :
    ‖innerRow n a‖^2 = κ^2 / (2 * Real.sinh (2*π*μ)) := by
  let h := Real.exp (-(π*μ))
  let L := hi κ ^ 2
  have hh : 0 < h := Real.exp_pos _
  have h1 : h < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hl : 1 ≤ L := one_le_pow₀ (hi_one κ)
  have hs : L + 1/L = 2+κ^2 := by
    have he := poly κ 1
    rw [lo_inv,inv_pow] at he
    have hp := hi_pos κ
    rw [one_div]
    unfold L
    linear_combination he + (mul_inv_cancel₀ (show hi κ ^ 2 ≠ 0 by positivity))
  have em := (frozen_mass hf).trans hn
  rw [T_mass] at em
  rw [mass_coord (S κ)] at hn
  have ea := (norm_difference hb).trans hd
  have es := Reflection.selection hf hb hc
  rw [innerRow_coord (S κ)]
  simp only [Fin.sum_univ_two] at hn em ea es ⊢
  have eq : h^2 * (L-1)^2 / (L*(1-h^4)) = κ^2 / (2 * Real.sinh (2*π*μ)) := by
    have hn' := sub_pos.mpr (pow_lt_one₀ hh.le h1 (by decide : (4:ℕ) ≠ 0))
    have hl' : 0 < L := by linarith
    have hp : (L-1)^2 = κ^2*L := by
      field_simp at hs
      linarith
    have e : 2*Real.sinh (2*π*μ) = (1-h^4)/h^2 := by
      rw [Real.sinh_eq,show 2*π*μ = π*μ + π*μ by ring,Real.exp_neg,Real.exp_add]
      unfold h
      rw [Real.exp_neg]
      field_simp
    rw [e,hp]; field_simp
  rw [← eq]
  have u := sum_squares κ
  rw [Fin.sum_univ_two,← hs] at u
  rcases (max_sq κ).1 with ⟨i,hi⟩
  change x (S κ) i = L at hi
  fin_cases i
  · change x (S κ) 0 = L at hi
    have h' : x (S κ) 1 = 1/L := by linarith
    rw [hi,h'] at em ea es
    exact Overlap.pair _ _ _ _ hh h1 hl hn em ea es
  change x (S κ) 1 = L at hi
  have h' : x (S κ) 0 = 1/L := by linarith
  rw [hi,h'] at em ea es
  rw [add_comm] at hn em ea es
  rw [add_comm]
  exact Overlap.pair _ _ _ _ hh h1 hl hn em ea es

open PairFamily
theorem unequal (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) (d : J → ℝ)
    (hd : ∀ i, 0 < d i) (hlt : d 0 < d 1) :
    ∃ (v : Vacuum (connection ρ) (M ρ μ) (gradient d))
      (r : Result v μ (mode ρ μ 0) (mode ρ μ 2)) (κ : ℝ),
      v.d = d ∧ v.ν = 0 ∧ v.L = 1 ∧ r.S = S κ ∧
      let n := readout (cseries (-3/2) r.p 0) v.u
      let a := proj (cseries (I*μ) r.w 0) v.u r.ε
      2 * ‖(r.w 0).1 1 * innerRow n a‖^2 = κ^2 / (2*μ*Real.sinh (2*π*μ)) := by
  obtain ⟨v,_,hv,hν,hL,_⟩ := ordered ρ (herm ρ μ) d hd hlt
  have hs (j : Fin 4) (hj : j ≠ 0) : (roots μ j).re < 3/2 := by
    fin_cases j <;> norm_num [roots,div_ofNat_re] at *
  have e := vacuum_bound (Toy.skew ρ) (herm ρ μ) (symmetric d) v
    (basis ρ hμ) (spectral ρ hμ) (gap (basis ρ hμ) (spectral ρ hμ) (separation μ))
    0 rfl hs 2 hμ rfl (fun _ _ e e' => injective hμ (e.trans e'.symm))
  simp only [basis,Module.Basis.mk_apply] at e
  obtain ⟨r⟩ := e
  have diag (i : J) : r.S i i = 1 := by
    rw [((r.triangular i i).2 rfl).1,hν,hL]
    simp
  have z : r.S 0 1 = 0 := (r.triangular 1 0).1 (by rwa [hv])
  have E : r.S = lower (r.S 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lower,z,diag]
  have hi := r.involutive
  rw [E] at hi
  obtain ⟨κ,hκ⟩ := (imaginary _).mp hi
  have hS : r.S = S κ := E.trans (congrArg lower hκ)
  obtain ⟨ep,hp⟩ := normalized hμ r
  have h := equal_overlap (κ:=κ) hμ r.unit (hS ▸ r.freeze)
    (hS ▸ r.reflected) (r.difference.trans ep) r.conjugate
  refine ⟨v,r,κ,hv,hν,hL,hS,?_⟩
  have he : (r.w 0).1 1 = ofReal (r.a*(4*μ^2+9)) := by simp [r.start,mode]
  intro n a
  unfold n a
  rw [norm_mul,mul_pow,he,norm_real,Real.norm_eq_abs,sq_abs,h]
  rw [show (r.a*(4*μ^2+9))^2 = 1/(2*μ) from (eq_div_iff (by positivity)).mpr
    (by linarith)]
  ring
end Nilpotent.Toy
