import Nilpotent.Paired
import Nilpotent.Collision
import Nilpotent.BornPhysical

/-! Appendix B. Exact reflection of the field and its derivative.
The global fundamental solution in logarithmic time is built by Picard
iteration (Entire), and its BD basis is constructed before reflection.
The chart τ = -log z is regular on both boundary rays. -/
noncomputable section
namespace Nilpotent.AppB
open Matrix Complex General Channels Incoming
open scoped ComplexConjugate

lemma turn {z : ℂ} (h : -I*z ∈ slitPlane) :
    τ (-conj z) = conj (τ z) - I*Real.pi := by
  rw [τ,show -I * -conj z = conj (-I*z) by simp,log_conj _ (slitPlane_arg_ne_pi h),τ]
  simp only [map_sub,map_neg,map_mul,map_div₀,map_ofNat,conj_I,conj_ofReal]
  ring

lemma turn_mem {z : ℂ} (h : -I*z ∈ slitPlane) : -I * -conj z ∈ slitPlane := by
  simpa [mem_slitPlane_iff] using h

variable {ι : Type*} [Fintype ι] {A M G : Matrix ι ι ℝ}
  (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)
  {u : ι → V ι} {S : Matrix ι ι ℂ} {z : ℂ}

def state (z : ℂ) : V ι →ₗ[ℂ] V ι := exp (-3*τ z/2) • f.Y (τ z)
def wave (x : V ι) (z : ℂ) := (state f z x).1
def speed (A : Matrix ι ι ℝ) : V ι →ₗ[ℂ] (ι → ℂ) :=
  let P := LinearMap.fst ℂ (ι → ℂ) (ι → ℂ)
  let Q := LinearMap.snd ℂ (ι → ℂ) (ι → ℂ)
  (3/2:ℂ) • P + (A.map ofReal).mulVecLin.comp P - Q

lemma state_eq (x : V ι) (z : ℂ) :
    state f z x = exp (-3*τ z/2) • f.Y (τ z) x := rfl
lemma speed_eq (A : Matrix ι ι ℝ) (x : V ι) :
    speed A x = (3/2:ℂ) • x.1 + A.map ofReal *ᵥ x.1 - x.2 := rfl
lemma star_speed (A : Matrix ι ι ℝ) (x : V ι) :
    speed A (star x) = star (speed A x) := by
  ext i; simp [speed_eq,mulVec,dotProduct]

lemma rescale (x : V ι) (hz : z ≠ 0) : wave f x z = z • f.q x z := by
  rw [wave,state_eq,Prod.smul_fst,Flow.q,←mul_smul,
      show -3*τ z/2 = -τ z + -τ z/2 by ring,exp_add]
  have H : exp (-τ z) = z := Zτ hz
  rw [H]

lemma derivative (x : V ι) (hz : -I*z ∈ slitPlane) :
    HasDerivAt (wave f x) (z⁻¹ • speed A (state f z x)) z := by
  have d := (f.ode (τ z) x).scomp z (τder hz)
  have d' := (ContinuousLinearMap.fst ℂ (ι → ℂ) (ι → ℂ)).hasFDerivAt.comp_hasDerivAt z d
  change HasDerivAt (fun w => (f.Y (τ w) x).1)
    (-z⁻¹ • (rhs A M G (τ z) (f.Y (τ z) x)).1) z at d'
  apply (((((τder hz).const_mul (-3:ℂ)).div_const 2).cexp).fun_smul d').congr_deriv
  simp only [speed_eq,state_eq,Prod.smul_fst,Prod.smul_snd,mulVec_smul,rhs]
  module

include ha hm hg in
theorem reflected_state (h : reflects (fun i => f.E ha hm hg 0 (u i)) S)
    (hz : -I*z ∈ slitPlane) (i : ι) :
    state f (-conj z) (u i) = -∑ j, S j i • star (state f z (u j)) := by
  simp only [state_eq,turn hz,f.boundary ha hm hg h]
  simp only [f.reality ha hm hg,star_smul, star_def,←exp_conj,map_div₀,map_mul,map_neg,
    map_ofNat,conj_conj]

include ha hm hg in
theorem reflected (h : reflects (fun i => f.E ha hm hg 0 (u i)) S)
    (hz : -I*z ∈ slitPlane) (i : ι) :
    wave f (u i) (-conj z) = -∑ j, S j i • star (wave f (u j) z) ∧
    deriv (wave f (u i)) (-conj z) = ∑ j, S j i • star (deriv (wave f (u j)) z) := by
  have e := reflected_state f ha hm hg h hz i
  constructor
  · let P := LinearMap.fst ℂ (ι → ℂ) (ι → ℂ)
    have a := congrArg P e
    rw [map_neg,map_sum] at a
    simp only [map_smul] at a
    exact a
  rw [(derivative f _ (turn_mem hz)).deriv,e,map_neg,map_sum,inv_neg,neg_smul,
    smul_neg,neg_neg,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [(derivative f _ hz).deriv,map_smul,star_speed,star_smul,star_inv₀,star_def,smul_comm]

end Nilpotent.AppB
