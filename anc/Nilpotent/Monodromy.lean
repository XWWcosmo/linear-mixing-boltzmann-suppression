import Nilpotent.Hamiltonian
import Nilpotent.Bridge
import Nilpotent.Even
noncomputable section
namespace Nilpotent.General
open Complex Matrix Filter Nilpotent.General.Even
open scoped ComplexConjugate Topology
variable {ι : Type*} [Fintype ι] {A M G : Matrix ι ι ℝ}
def mainOp (A M : Matrix ι ι ℝ) : V ι →L[ℂ] V ι := LinearMap.toContinuousLinearMap {
  toFun := fun x => (x.2 - A.map ofReal *ᵥ x.1, -(A.map ofReal *ᵥ x.2) - M.map ofReal *ᵥ x.1)
  map_add' := by intros; apply Prod.ext <;> simp [mulVec_add] <;> abel
  map_smul' := by intros; apply Prod.ext <;> simp [mulVec_smul,smul_sub] }
def smallOp (G : Matrix ι ι ℝ) : V ι →L[ℂ] V ι := LinearMap.toContinuousLinearMap {
  toFun := fun x => (0,-(G.map ofReal *ᵥ x.1))
  map_add' := by intros; apply Prod.ext <;> simp [mulVec_add,add_comm]
  map_smul' := by intros; apply Prod.ext <;> simp [mulVec_smul] }

namespace Flow
variable (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ=M) (hg : Gᵀ=G)
include ha hm hg
theorem evolve {X : ℂ → V ι} (hx : ∀ t, HasDerivAt X (rhs A M G t (X t)) t) (t : ℂ) :
    f.Y t (X 0) = X t := by
  apply sub_eq_zero.mp
  apply W_nondegenerate
  intro y
  obtain ⟨x,rfl⟩ := (f.bijective ha hm hg t).2 y
  have h (z : ℂ) : HasDerivAt (fun s => W (X s) (f.Y s x)) 0 z :=
    (dW (hx z) (f.ode z x)).congr_deriv (symplectic_rhs ha hm hg _ _ _)
  have e := is_const_of_deriv_eq_zero (fun z => (h z).differentiableAt)
    (fun z => (h z).deriv) t 0
  rw [f.initial,LinearMap.id_apply] at e

  have q := f.preserve ha hm hg t (X 0) x
  simp only [W,Prod.fst_sub,Prod.snd_sub,sub_dotProduct] at q e ⊢
  linear_combination q - e

theorem reality (x : V ι) (t : ℂ) : f.Y t (star x) = star (f.Y (conj t) x) := by
  have h (z : ℂ) : HasDerivAt (fun t => star (f.Y (conj t) x))
      (rhs A M G z (star (f.Y (conj z) x))) z := by
    have d := (f.ode (conj z) x).star_conj
    rw [starRingEnd_self_apply] at d
    apply d.congr_deriv
    ext i <;> simp [rhs,mulVec,dotProduct,← exp_conj,map_ofNat]
  simpa [f.initial] using f.evolve ha hm hg h t

variable {r : ℂ} {v : ℕ → V ι}
theorem mode (hv : Rec 1 r (mainOp A M) (smallOp G) v) (t : ℂ) :
    f.Y t (cseries r v 0) = cseries r v t := by
  apply f.evolve ha hm hg
  intro z
  apply (cseries_deriv hv z).congr_deriv
  let x := cseries r v z
  change (x.2 - A.map ofReal *ᵥ x.1, -(A.map ofReal *ᵥ x.2) - M.map ofReal *ᵥ x.1) +
    exp (-2*z) • ((0,-(G.map ofReal *ᵥ x.1)) : V ι) = rhs A M G z x
  apply Prod.ext <;> simp [rhs,add_mulVec,smul_mulVec]; abel

theorem turning (hv : Rec 1 r (mainOp A M) (smallOp G) v) :
    f.Y (shift 0) (cseries r v 0) =
      exp (r * (-I * Real.pi)) • f.Y (conj (shift 0)) (cseries r v 0) := by
  rw [f.mode ha hm hg hv,f.mode ha hm hg hv,← cseries_shift hv]
  congr 1
  simp [shift,map_ofNat];ring

theorem heavy_phase {μ : ℝ} (hv : Rec 1 (I*μ) (mainOp A M) (smallOp G) v) :
    f.E ha hm hg 0 (star (cseries (I*μ) v 0)) =
    (-I * ↑(Real.exp (-(Real.pi*μ)))) • star (f.E ha hm hg 0 (cseries (I*μ) v 0)) := by
  rw [E_apply,E_apply,f.reality ha hm hg,f.turning ha hm hg hv,star_smul,star_smul,← mul_smul,
    ← mul_smul,show I*μ*(-I*Real.pi) = ↑(Real.pi*μ) by push_cast;linear_combination -μ*Real.pi*I_sq,← ofReal_exp,star_def,conj_ofReal,Real.exp_neg,ofReal_inv]
  congr 1
  have hn := ofReal_ne_zero.mpr (Real.exp_pos (Real.pi*μ)).ne'
  rw [← phase_sq]
  have hp : phase * conj phase = 1 := by
    rw [phase,← exp_conj,← exp_add]; simp [map_ofNat,neg_div]
  field_simp
  linear_combination -phase*hp

theorem partner_phase (hv : Rec 1 (-3/2) (mainOp A M) (smallOp G) v)
    (hp : star (cseries (-3/2) v 0) = cseries (-3/2) v 0) :
    star (f.E ha hm hg 0 (cseries (-3/2) v 0)) = -f.E ha hm hg 0 (cseries (-3/2) v 0) := by
  have a := f.reality ha hm hg (cseries (-3/2) v 0) (conj (shift 0))
  rw [hp,starRingEnd_self_apply] at a
  have b : exp (-3/2*(-I*Real.pi)) = -I := by
    nth_rw 2 [← phase_sq];rw [phase,sq,← exp_add];congr 1;ring
  rw [E_apply,star_smul,← a]
  conv_rhs => rw [f.turning ha hm hg hv,b,← mul_smul,← neg_smul]
  congr 1
  rw [star_def,← phase_sq]
  have h : phase * conj phase = 1 := by
    rw [phase,← exp_conj,← exp_add]; simp [map_ofNat,neg_div]
  apply mul_left_cancel₀ (exp_ne_zero (I*3*Real.pi/4))
  change phase * conj phase = phase * _
  rw [h,mul_neg,← mul_assoc,← sq,phase_sq]
  simp

include f in
theorem normalization {μ : ℝ} (hv : Rec 1 (I*μ) (mainOp A M) (smallOp G) v) :
    W (cseries (I*μ) v 0) (star (cseries (I*μ) v 0)) = W (v 0) (star (v 0)) := by
  have hc : Continuous (fun x : V ι => W x (star x)) := by
    simp only [W,dotProduct];fun_prop
  have ht := (hc.tendsto _).comp (leading one_pos hv)
  have h (t : ℝ) : W (cseries (I*μ) v 0) (star (cseries (I*μ) v 0)) =
      W (series 1 0 v t) (star (series 1 0 v t)) := by
    rw [← f.preserve ha hm hg t, f.reality ha hm hg,conj_ofReal,f.mode ha hm hg hv,
      cseries_real,factor one_pos hv,star_smul,W_smul,star_def,← exp_conj,← exp_add]
    simp
  simp only [Function.comp_def,← h] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

open Reflection
variable [DecidableEq ι] [Nonempty ι]

/-- Local-to-global implication for arbitrary multiplicity. The remaining UV
hypotheses are the incoming Wronskians and decay in imaginary time. -/
theorem from_modes (u : ι → V ι) (hu : ∀ i j, W (u i) (u j) = 0)
    (hu' : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    (hd : ∀ i, Tendsto (fun y => f.E ha hm hg (-Real.log y) (u i)) atTop (𝓝 0))
    {μ ε : ℝ} (hμ : 0 < μ) (he : ε = 1 ∨ ε = -1)
    (hv : Rec 1 (I*μ) (mainOp A M) (smallOp G) v) (hn : W (v 0) (star (v 0)) = -I*ε)
    {p : ℕ → V ι} (hp : Rec 1 (-3/2) (mainOp A M) (smallOp G) p)
    (hpr : star (cseries (-3/2) p 0) = cseries (-3/2) p 0)
    (hr : mass (readout (cseries (-3/2) p 0) u) = 1) :
    let P := cseries (-3/2) p 0
    let F := cseries (I*μ) v 0
    ∃ S : Matrix ι ι ℂ, reflects (fun i => f.E ha hm hg 0 (u i)) S ∧ S.map star * S = 1 ∧
      readout P u = -T S (readout P u) ∧
      dual F u ε = (-I*↑(Real.exp (-(Real.pi*μ)))) • T S (proj F u ε) ∧
      mass (proj F u ε) - mass (dual F u ε) = ε ∧
      innerRow (readout P u) (proj F u ε) = star (innerRow (readout P u) (dual F u ε)) ∧
      (singularShift S ≤ μ → ∀ d : ℂ, ‖d * innerRow (readout P u) (proj F u ε)‖^2 ≤ ‖d‖^2 *
        (2 * Real.sinh (Real.pi * singularShift S)^2 / Real.sinh (2*Real.pi*μ))) := by
  exact bound_from_axis _ u (f.E_pair ha hm hg 0) hu hu'
    (cross_zero _ _ (fun y _ i j => f.E_star ha hm hg (-Real.log y) (u i) (u j)) hd)
    _ _ ε μ hpr hμ he ((f.normalization ha hm hg hv).trans hn)
    (f.partner_phase ha hm hg hp hpr) (f.heavy_phase ha hm hg hv) hr

end Flow
end Nilpotent.General
