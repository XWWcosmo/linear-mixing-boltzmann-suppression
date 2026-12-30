import Nilpotent.PlaneFlux
import Nilpotent.Channels

/-! # Reconstruction of canonical phase-space data from the signed channels -/
noncomputable section
namespace Nilpotent.Plane
open Matrix Complex Filter Topology General Channels
open scoped Matrix Real

variable {ι : Type*} [DecidableEq ι] {d : ι → ℝ} {a : ℝ → ℂ}
    {q r : ℝ → ι → ℂ} {i : ι}

omit [DecidableEq ι] in theorem split_q (d : ι → ℝ) (p v : ι → ℂ) (k : ι) :
    component d p v (.inl k) + component d p v (.inr k) = p k := by
  simp [component,signed,idx]
  ring

omit [DecidableEq ι] in theorem split_r (hd : ∀ j, 0 < d j) (p v : ι → ℂ) (k : ι) :
    I*d k*(component d p v (.inl k) - component d p v (.inr k)) = v k := by
  have hn := ofReal_ne_zero.mpr (hd k).ne'
  simp [component,signed,idx]
  field_simp [I_ne_zero]
  ring_nf

theorem recover (hd : ∀ j, 0 < d j)
    (h : ∀ j : ι ⊕ ι, Tendsto (fun t => component d (q t) (r t) j -
      (Pi.single (.inl i) (a t) : ι ⊕ ι → ℂ) j) atTop (𝓝 0)) :
    Tendsto (fun t => q t - Pi.single i (a t)) atTop (𝓝 0) ∧
    Tendsto (fun t => r t - Pi.single i (I*d i*a t)) atTop (𝓝 0) := by
  constructor <;> apply tendsto_pi_nhds.mpr <;> intro k
  · have e := (h (.inl k)).add (h (.inr k))
    rw [add_zero] at e
    apply e.congr
    intro t
    simp [Pi.single_apply,sub_add_eq_add_sub,split_q]
  · have e := ((h (.inl k)).sub (h (.inr k))).const_mul (I*d k)
    rw [sub_zero,mul_zero] at e
    apply e.congr
    intro t
    simp [Pi.single_apply]
    split
    · subst k
      rw [sub_right_comm,mul_sub,split_r hd]
    · simp only [sub_zero,split_r hd]

variable [Fintype ι] {L : Matrix ι ι ℂ}

private theorem unrotate (hL : Lᴴ * L = 1)
    (h : Tendsto (fun y => L *ᵥ q y) atTop (𝓝 0)) : Tendsto q atTop (𝓝 0) := by
  have hc : Continuous (fun x : ι → ℂ => Lᴴ *ᵥ x) :=
    (continuous_const (y:=Lᴴ)).matrix_mulVec continuous_id
  simpa only [Function.comp_def,mulVec_zero,mulVec_mulVec,hL,one_mulVec] using
    (hc.tendsto 0).comp h

theorem recover_zero (hd : ∀ j, 0 < d j) (hL : Lᴴ * L = 1)
    (h : ∀ j, Tendsto (fun y => component d (L *ᵥ q y) (L *ᵥ r y) j) atTop (𝓝 0))
    (hy : ∀ j, Tendsto (fun y : ℝ => (y:ℂ)*component d (L *ᵥ q y) (L *ᵥ r y) j) atTop (𝓝 0)) :
    Tendsto q atTop (𝓝 0) ∧ Tendsto (fun y : ℝ => (y:ℂ) • r y) atTop (𝓝 0) := by
  constructor <;> apply unrotate hL <;> apply tendsto_pi_nhds.mpr <;> intro k
  · simpa only [split_q,add_zero,Pi.zero_apply] using (h (.inl k)).add (h (.inr k))
  · have e := ((hy (.inl k)).sub (hy (.inr k))).const_mul (I*d k)
    rw [sub_zero,mul_zero] at e
    apply e.congr
    intro y
    rw [← mul_sub,mul_left_comm,split_r hd,mulVec_smul,Pi.smul_apply,smul_eq_mul]

end Nilpotent.Plane
