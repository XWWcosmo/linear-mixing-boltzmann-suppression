import Nilpotent.AppAPair
import Nilpotent.PairFamily

/-! Exact saturation by the two physical fields of Appendix A.2.  The
canonical sign follows from the oscillator, even below the singular shift.
The algebra does not divide by a channel amplitude or by a norm weight. -/
noncomputable section
namespace Nilpotent.Check
open Complex Matrix General General.Even Reflection Channels
open scoped Real

private theorem pair_rows {μ : ℝ} (hμ : 0 < μ) {S : Matrix (Fin 2) (Fin 2) ℂ}
    {n a b : Fin 2 → ℂ} (hinv : S.map star * S = 1)
    (hn : mass n = 1) (hf : n = -T S n)
    (hb : b = (-I * ↑(Real.exp (-(π*μ)))) • T S a)
    (hd : mass a - mass b = 1) (hc : innerRow n a = star (innerRow n b)) :
    ‖innerRow n a‖^2 = 2 * Real.sinh (π * singularShift S)^2 / Real.sinh (2*π*μ) := by
  let h := Real.exp (-(π*μ))
  let L := upper S
  have hh : 0 < h := Real.exp_pos _
  have h1 : h < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hl : 1 ≤ L := by
    have hu := T_upper (S:=S) (L:=L)
      (fun i => Finset.le_sup' _ (Finset.mem_univ i)) n
    rwa [frozen_mass hf, hn, mul_one] at hu
  have hp := zero_lt_one.trans_le hl
  have hL : Real.exp (π * (2 * singularShift S)) = L := by
    rw [singularShift, show π * (2 * (Real.log (upper S)/(2*π))) = Real.log L by
      unfold L
      have := Real.pi_pos
      field_simp]
    exact Real.exp_log hp
  have eq := Signals.C_from_pair μ (2 * singularShift S)
  rw [hL, Signals.C, show π * (2 * singularShift S) / 2 = π * singularShift S by ring,
    mul_comm μ, ← div_div _ (Real.sinh _) μ] at eq
  rw [← (div_left_inj₀ hμ.ne').mp eq, innerRow_coord S]
  have hm := (T_mass S n).symm.trans ((frozen_mass hf).trans hn)
  have ha := (norm_difference hb).trans hd
  have hs := Reflection.selection hf hb hc
  rw [mass_coord S] at hn
  simp only [Fin.sum_univ_two] at hn hm ha hs ⊢
  have hprod := AppA.two_product S hinv
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (x S)
  change L = x S i at hi
  fin_cases i
  · change L = x S 0 at hi
    rw [← hi] at hprod
    have hx : x S 1 = 1/L := (eq_div_iff hp.ne').mpr (by rw [mul_comm, hprod])
    rw [← hi, hx] at hm ha hs
    exact Overlap.pair _ _ _ _ hh h1 hl hn hm ha hs
  · change L = x S 1 at hi
    rw [← hi] at hprod
    have hx : x S 0 = 1/L := (eq_div_iff hp.ne').mpr hprod
    rw [← hi, hx] at hm ha hs
    rw [add_comm] at hn hm ha hs
    rw [add_comm]
    exact Overlap.pair _ _ _ _ hh h1 hl hn hm ha hs

open PairFamily

theorem pair_exact_general {ρ μ : ℝ} (hμ : 0 < μ) {G : PairFamily.Mat}
    {v : Vacuum (A ρ) (M ρ μ) G}
    (r : Result v μ (mode ρ μ 0) (mode ρ μ 2)) :
    ‖innerRow (readout (cseries (-3/2) r.p 0) v.u)
      (proj (cseries (I*μ) r.w 0) v.u r.ε)‖^2 =
      2 * Real.sinh (π * singularShift r.S)^2 / Real.sinh (2*π*μ) :=
  pair_rows hμ r.involutive r.unit r.freeze r.reflected
    (r.difference.trans (PairFamily.normalized hμ r).1) r.conjugate

theorem pair_exact {ρ μ : ℝ} (hμ : 0 < μ) {v : Vacuum (A ρ) (M ρ μ) 1}
    (r : Result v μ (mode ρ μ 0) (mode ρ μ 2)) :
    ‖innerRow (readout (cseries (-3/2) r.p 0) v.u)
      (proj (cseries (I*μ) r.w 0) v.u r.ε)‖^2 =
      2 * Real.sinh (π * singularShift r.S)^2 / Real.sinh (2*π*μ) :=
  pair_exact_general hμ r

end Nilpotent.Check
