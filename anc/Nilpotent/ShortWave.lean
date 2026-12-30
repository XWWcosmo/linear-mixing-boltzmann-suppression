import Nilpotent.Hamiltonian
import Nilpotent.Strip
import Mathlib.Tactic.Module

/-! # Canonical short-wavelength variables in the complex momentum plane -/
noncomputable section
namespace Nilpotent.General.Flow
open Matrix Complex Filter
open Incoming (τ τder Zτ)
open scoped Topology
variable {ι : Type*} [Fintype ι] {A M G : Matrix ι ι ℝ} (f : Flow A M G)
    (x : V ι) {z : ℂ}

def q (z : ℂ) := exp (-τ z/2) • (f.Y (τ z) x).1

def r (z : ℂ) := exp (τ z/2) • ((1/2:ℂ) • (f.Y (τ z) x).1 - (f.Y (τ z) x).2)

private theorem scalars (hn : z ≠ 0) :
    exp (τ z/2) = z⁻¹ * exp (-τ z/2) ∧ exp (-2*τ z) = z^2 ∧
    z * exp (τ z/2) = exp (-τ z/2) := by
  have hz : exp (-τ z) = z := Zτ hn
  have h : z * exp (τ z/2) = exp (-τ z/2) := by rw [show -τ z/2 = -τ z + τ z/2 by ring,exp_add,hz]
  refine ⟨by rw [← h, inv_mul_cancel_left₀ hn],?_,h⟩
  rw [show -2*τ z = -τ z + -τ z by ring,exp_add,hz,sq]

private theorem dY (hz : -I*z ∈ slitPlane) :
    HasDerivAt (fun w => (f.Y (τ w) x).1)
      (-z⁻¹ • (rhs A M G (τ z) (f.Y (τ z) x)).1) z ∧
    HasDerivAt (fun w => (f.Y (τ w) x).2)
      (-z⁻¹ • (rhs A M G (τ z) (f.Y (τ z) x)).2) z := by
  have d := (f.ode (τ z) x).scomp z (τder hz)
  exact ⟨(ContinuousLinearMap.fst ℂ (ι → ℂ) (ι → ℂ)).hasFDerivAt.comp_hasDerivAt z d,
    (ContinuousLinearMap.snd ℂ (ι → ℂ) (ι → ℂ)).hasFDerivAt.comp_hasDerivAt z d⟩

theorem dq (hz : -I*z ∈ slitPlane) :
    HasDerivAt (f.q x) (f.r x z + z⁻¹ • (A.map ofReal *ᵥ f.q x z)) z := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  apply ((((τder hz).neg.div_const 2).cexp).smul (f.dY x hz).1).congr_deriv
  simp only [rhs,q,r,mulVec_smul,(scalars hn).1]
  module

theorem dr (hz : -I*z ∈ slitPlane) :
    HasDerivAt (f.r x) (-(G.map ofReal *ᵥ f.q x z) + z⁻¹ • (A.map ofReal *ᵥ f.r x z) -
      (z⁻¹)^2 • (M.map ofReal *ᵥ f.q x z + (1/4:ℂ) • f.q x z)) z := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  obtain ⟨da,db⟩ := f.dY x hz
  apply (((τder hz).div_const 2).cexp.smul ((da.const_smul (1/2:ℂ)).sub db)).congr_deriv
  simp only [rhs,q,r,mulVec_smul,mulVec_sub,add_mulVec,smul_mulVec,(scalars hn).1,
    (scalars hn).2.1]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
  field_simp
  ring

variable (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)

include ha hm hg in
theorem qr_pair (x y : V ι) (z : ℂ) :
    W (f.q x z, f.r x z) (f.q y z, f.r y z) = -W x y := by
  rw [← f.preserve ha hm hg (τ z) x y]
  have h : exp (-τ z/2)*exp (τ z/2) = 1 := by
    rw [← exp_add,show -τ z/2+τ z/2 = 0 by ring,Complex.exp_zero]
  simp only [q,r,W,smul_dotProduct,dotProduct_smul,sub_dotProduct,dotProduct_sub,
    smul_eq_mul]
  linear_combination ((f.Y (τ z) x).2 ⬝ᵥ (f.Y (τ z) y).1 -
    (f.Y (τ z) x).1 ⬝ᵥ (f.Y (τ z) y).2) * h

theorem τ_imag {y : ℝ} (hy : 0 < y) : τ (y*I) = shift (-Real.log y) := by
  rw [τ,show -I*(y*I) = (y:ℂ) by linear_combination -(y:ℂ)*I_sq,shift,
    ← ofReal_log hy.le,ofReal_neg]
  ring

theorem reconstruct (hz : z ≠ 0) :
    f.Y (τ z) x =
      (exp (τ z/2) • f.q x z, exp (τ z/2) • ((1/2:ℂ) • f.q x z - z • f.r x z)) := by
  have h : exp (τ z/2)*exp (-τ z/2) = 1 := by
    rw [← exp_add,show τ z/2 + -τ z/2 = 0 by ring,Complex.exp_zero]
  apply Prod.ext
  · simp [q,smul_smul,h]
  simp only [q,r,smul_sub,smul_smul,(scalars hz).2.2]
  funext i
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  linear_combination -((f.Y (τ z) x).2 i)*h + exp (τ z/2) * ((f.Y (τ z) x).1 i) / 2 * (scalars hz).2.2

include ha hm hg in
theorem E_decay (x : V ι)
    (hq : Tendsto (fun y : ℝ => f.q x (y*I)) atTop (𝓝 0))
    (hr : Tendsto (fun y : ℝ => y • f.r x (y*I)) atTop (𝓝 0)) :
    Tendsto (fun y : ℝ => f.E ha hm hg (-Real.log y) x) atTop (𝓝 0) := by
  have hb : Tendsto (fun y : ℝ => exp (τ (y*I)/2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hl := (Real.tendsto_log_atTop.const_mul_atTop_of_neg (by norm_num : (-1/2:ℝ) < 0))
    apply (Real.tendsto_exp_atBot.comp hl).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    simp [τ_imag hy,norm_exp,shift,div_ofNat_re]
    ring
  have h2 : Tendsto (fun y : ℝ => (y*I) • f.r x (y*I)) atTop (𝓝 0) := by
    simpa [← Complex.coe_smul,smul_smul,mul_comm I] using hr.const_smul I
  have h := ((hb.smul hq).prodMk_nhds
    (hb.smul ((hq.const_smul (1/2:ℂ)).sub h2))).const_smul phase
  simp only [smul_zero,sub_zero,Prod.mk_zero_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  rw [E_apply,← τ_imag hy,f.reconstruct x (mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero)]

end Nilpotent.General.Flow
