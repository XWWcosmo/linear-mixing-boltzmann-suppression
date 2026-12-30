import Nilpotent.Observable
import Nilpotent.Vacuum

/-! # Extracting (5.8) directly from two samples of the full mixed correlator
The time coordinate is t = -log z. No smooth or decaying component is removed
from the two samples. Their separation is one quarter of the heavy period.
-/
noncomputable section
namespace Nilpotent.Frobenius.Modes
open Nilpotent.Dynamics Nilpotent.Reflection Complex Filter Topology
open scoped ComplexConjugate Real

variable {ρ m : ℝ} (M : Modes 1 m ρ 1) (c : Fin 2 → V)

def boost (s : ℝ) : ℂ := ↑(Real.exp (3*s/2))
def phase (u s : ℝ) := exp (↑(u*s)*I)
def quarter (u : ℝ) := π/(2*u)
def sample (u : ℝ) (g : ℝ → ℂ) (s : ℝ) :=
  conj (phase u s) * (boost s * g s - I * (boost (s + quarter u) * g (s + quarter u))) / 2

theorem phase_norm (u s : ℝ) : ‖phase u s‖ = 1 := norm_exp_ofReal_mul_I _
theorem phase_shift {u : ℝ} (hu : 0 < u) (s : ℝ) :
    phase u (s + quarter u) = phase u s * I := by
  have e : u*(s+quarter u) = u*s+π/2 := by unfold quarter; field_simp
  rw [phase,phase,e,ofReal_add,add_mul,exp_add,ofReal_div,ofReal_ofNat,exp_pi_div_two_mul_I]

theorem rotated_limit {f : ℝ → ℂ} (hf : Tendsto f atTop (𝓝 0))
    {p : ℝ → ℂ} (hp : ∀ s, ‖p s‖ = 1) :
    Tendsto (fun s => p s * f s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at *
  simpa only [norm_mul,hp,one_mul] using hf

theorem frozen_vanish :
    Tendsto (fun s => boost s * M.F s 1) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun s : ℝ => Real.exp ((-1/2)*s) * tail M.frozen 1) atTop (𝓝 0) := by
    simpa only [zero_mul,Function.comp_def,id_eq] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (show (-1/2:ℝ) < 0 by norm_num) tendsto_id)).mul_const
        (tail M.frozen 1)
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [eventually_ge_atTop 0] with s hs
  have b := (norm_le_pi_norm (M.F s - M.frozen 0) 1).trans (error_bound one_pos M.f.2 hs)
  rw [Pi.sub_apply,M.f.1] at b
  simp only [Matrix.cons_val,sub_zero] at b
  rw [norm_mul,boost,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans_eq
  rw [← mul_assoc, ← Real.exp_add, show 3*s/2 + -2*1*s = -1/2*s by ring]
  rfl

theorem partner_vanish :
    Tendsto (fun s => boost s * M.P s 1) atTop (𝓝 0) := by
  have h := exp_zero (z := -3/2) (by norm_num [div_ofNat_re])
  have p := tendsto_pi_nhds.mp (leading one_pos M.p.2) 1
  have he := h.mul p
  rw [zero_mul] at he
  apply he.congr
  intro s
  rw [P,factor one_pos M.p.2,Pi.smul_apply,smul_eq_mul,boost,ofReal_exp,← mul_assoc,← exp_add]
  push_cast
  ring_nf

theorem scaled_heavy :
    Tendsto (fun s => boost s * M.U s 1 - conj (phase (mu 1 m ρ) s)) atTop (𝓝 0) := by
  have p := tendsto_pi_nhds.mp (leading one_pos M.h.2) 1
  rw [M.h.1] at p
  simp only [Matrix.cons_val] at p
  have h := p.sub_const 1
  rw [sub_self] at h
  have he := rotated_limit h (p:=fun s => conj (phase (mu 1 m ρ) s))
    (fun _ => by rw [norm_conj, phase_norm])
  apply he.congr
  intro s
  rw [U,factor one_pos M.h.2,Pi.smul_apply,smul_eq_mul,boost,ofReal_exp,← mul_assoc,← exp_add,
    mul_sub,mul_one,phase,← exp_conj]
  congr 2
  simp [rate]
  ring_nf

def lead (u : ℝ) (a : ℂ) (s : ℝ) := a*phase u s + conj a*conj (phase u s)

theorem scaled_osc :
    Tendsto (fun s => boost s * M.oscillatory c s - lead (mu 1 m ρ) (coef c 2) s)
      atTop (𝓝 0) := by
  have h := M.scaled_heavy
  have he := (h.star.const_mul (coef c 2)).add (h.const_mul (conj (coef c 2)))
  simp only [star_zero,mul_zero,add_zero] at he
  apply he.congr
  intro s
  simp only [star_def,map_mul,map_sub,starRingEnd_self_apply,oscillatory,lead,
    show conj (boost s) = boost s by rw [boost,conj_ofReal]]
  ring

theorem sample_limit {g : ℝ → ℂ} {a : ℂ} {u : ℝ} (hu : 0 < u)
    (h : Tendsto (fun s => boost s * g s - lead u a s) atTop (𝓝 0)) :
    Tendsto (sample u g) atTop (𝓝 a) := by
  have h' := h.comp (tendsto_atTop_add_const_right _ (quarter u) tendsto_id)
  have e := (h.sub (h'.const_mul I)).div_const 2
  simp only [Function.comp_def,id_eq,mul_zero,sub_zero,zero_div] at e
  have he := (rotated_limit e (p:=fun s => conj (phase u s))
    (fun _ => by rw [norm_conj,phase_norm])).add_const a
  rw [zero_add] at he
  apply he.congr
  intro s
  simp only [sample,lead,phase_shift hu,map_mul,conj_I]
  have hp : phase u s * conj (phase u s) = 1 := by
    rw [mul_conj,normSq_eq_norm_sq,phase_norm]; norm_num
  linear_combination -a * hp +
    (a * phase u s * conj (phase u s) - conj a * conj (phase u s)^2)/2 * I_sq

open Nilpotent.Incoming

theorem readout (hm : 9*(1:ℝ)^2/4 < m+ρ^2) (hρ : 0 ≤ ρ)
    (hi : ∀ i, Asym M (c i) (bd i)) :
    Tendsto (sample (mu 1 m ρ) (M.mixedSignal c)) atTop (𝓝 (coef c 2)) ∧
    0 < mass (row c 0) ∧ ‖coef c 2‖^2 * mass (row c 0) = Signals.C (mu 1 m ρ) ρ := by
  obtain ⟨hx,hy⟩ := incoming_pair M c hi 0
  have hp := M.power_pos c hm hx hy
  refine ⟨sample_limit (heavy_mu one_pos hm).1 ?_,hp,?_⟩
  · have h := (M.frozen_vanish.add (M.partner_vanish.const_mul (coef c 1))).add (M.scaled_osc c)
    rw [mul_zero,add_zero,add_zero] at h
    apply h.congr
    intro s
    rw [M.decomposition c hm hx hy]
    ring
  · rw [M.amplitude_sq c hm hx hy,div_mul_cancel₀ _ hp.ne',bd_residue M hm hρ hi]
