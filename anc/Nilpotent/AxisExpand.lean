import Nilpotent.HighAxis
import Nilpotent.PlaneLimit
import Nilpotent.Frame

/-! Imaginary-axis leading coefficient of a normalized incident channel.
All errors below tend to zero after removal of the leading exponential. -/
noncomputable section
namespace Nilpotent.Normal
open Complex Matrix Filter General
open Incoming (point τ)
open scoped Topology

variable {ι : Type*} [Fintype ι] {d ν : ι → ℝ} {B : Matrix ι ι ℂ}
    {X : ℂ → ι → ℂ} {p : ι → ℂ} {c : ℝ}

def oscillation (a y : ℝ) := exp (I*a*↑(Real.log y)) * ↑(Real.exp (-a*Real.pi/2))

lemma osc_norm (a y : ℝ) : ‖oscillation a y‖ = Real.exp (-a*Real.pi/2) := by
  generalize h : Real.log y = u
  unfold oscillation
  rw [h,norm_mul,norm_exp,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  simp

lemma invert_phase (d ν : ι → ℝ) (B : Matrix ι ι ℂ) (X : ℂ → ι → ℂ)
    {y : ℝ} (hy : 0 < y) (j : ι) :
    oscillation (ν j) y * Y d ν B y X (y*I) j = T d B (y*I) (X (y*I)) j := by
  rw [Y,oscillation,← mul_assoc,← mul_assoc,ofReal_exp, ← exp_add, ← exp_add, ← exp_add,
    Flow.τ_imag hy,shift]
  have e : I*ν j*↑(Real.log y) + ↑(-ν j*Real.pi/2:ℝ) + ↑(-(d j*y):ℝ) +
      (-I*d j*(y*I)+I*ν j*(↑(-Real.log y:ℝ)-I*Real.pi/2)) = 0 := by
    push_cast
    linear_combination (-d j*y-ν j*Real.pi/2)*I_sq
  rw [e,exp_zero,one_mul]

private def VY (d ν : ι → ℝ) (B : Matrix ι ι ℂ) (X : ℂ → ι → ℂ) (c y : ℝ) :=
  Real.exp (c*y) • Y d ν B y X (y*I)

theorem axis_component
    (h : Tendsto (fun y : ℝ => Real.exp (c*y) • Y d ν B y X (point 0 y)) atTop (𝓝 p))
    (j : ι) : Tendsto (fun y : ℝ => (Real.exp (c*y) • X (y*I)) j - oscillation (ν j) y * p j)
      atTop (𝓝 0) := by
  have u : Tendsto (VY d ν B X c) atTop (𝓝 p) := by simpa [VY,point] using! h
  have hu := ((tendsto_pi_nhds.mp u j).sub_const (p j)).norm.const_mul
    (Real.exp (-ν j*Real.pi/2))
  rw [sub_self, norm_zero, mul_zero] at hu
  have hw := tendsto_inv_atTop_zero.mul
    ((u.norm.const_mul (2*Real.exp (margin d ν 0))).const_mul ‖op (K d B)‖)
  rw [zero_mul] at hw
  have hb := hu.add hw
  rw [zero_add] at hb
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hb
  filter_upwards [eventually_ge_atTop (radius d B)] with y hy
  have hp : 0 < y := lt_of_lt_of_le zero_lt_one ((radius_ge_one d B).trans hy)
  have hn : ‖(y:ℂ)*I‖ = y := by simp [abs_of_pos hp]
  have hr : radius d B ≤ ‖(y:ℂ)*I‖ := hn.symm ▸ hy
  have e : (Real.exp (c*y) • X (y*I)) j - oscillation (ν j) y * p j =
      oscillation (ν j) y * (VY d ν B X c y j - p j) -
      Real.exp (c*y) • (((y:ℂ)*I)⁻¹ * (K d B *ᵥ X (y*I)) j) := by
    simp only [VY,Pi.smul_apply, Complex.real_smul]
    rw [mul_sub, mul_left_comm (oscillation _ _),invert_phase d ν B X hp,T,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,osc_norm,norm_smul,norm_mul,norm_inv,hn]
  apply add_le_add le_rfl
  have hr' := recover d ν B y X hr (H:=0) (by simp)
  have hd := ((norm_le_pi_norm _ j).trans (op_le (K d B) _)).trans
    (mul_le_mul_of_nonneg_left hr' (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ y⁻¹)) (norm_nonneg _)).trans_eq ?_
  rw [VY,norm_smul]
  ring

end Nilpotent.Normal

namespace Nilpotent.Channels
open Complex Matrix Filter General
open Incoming (point)
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A M G : Matrix ι ι ℝ}
    {f : Flow A M G} {d ν : ι → ℝ} {x : V ι} {i : ι} {L U : Matrix ι ι ℂ}

def leading (d ν : ι → ℝ) (i : ι) (y : ℝ) :=
  exp (I*ν i*↑(Real.log y)) * ↑(Real.exp (-ν i*Real.pi/2)) / ↑(Real.sqrt (2*d i))

theorem axis_expand
    (h : Tendsto (fun y : ℝ => Real.exp (d i*y) •
      Normal.Y (signed d) (ν ∘ idx) (B d U) y (fun z => X f d L z x) (point 0 y))
      atTop (𝓝 (input d i))) :
    Tendsto (fun y : ℝ => Real.exp (d i*y) • (L *ᵥ f.q x (y*I)) - Pi.single i (leading d ν i y))
      atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro j
  have u := (Normal.axis_component h (.inl j)).add (Normal.axis_component h (.inr j))
  rw [zero_add] at u
  apply u.congr
  intro y
  change Real.exp (d i*y) • component d _ _ (.inl j) - _ +
    (Real.exp (d i*y) • component d _ _ (.inr j) - _) = _
  rw [sub_add_sub_comm,← smul_add,Plane.split_q]
  by_cases hji : j=i
  · subst j
    simp [input,idx,leading,Normal.oscillation,div_eq_mul_inv]
  simp [input,hji]

end Nilpotent.Channels
