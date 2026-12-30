import Nilpotent.Hamiltonian
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.HasPrimitives

/-! Entire linear evolution from Picard iteration of holomorphic primitives.
The bounds are local on closed discs; no global bound on the generator is needed. -/
noncomputable section
namespace Nilpotent.General
open Complex Set Filter Metric
open scoped Topology

namespace Entire
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (B : ℂ → E →L[ℂ] E) (x : E) (hb : Differentiable ℂ B)

private def term : ℕ → ℂ → E
  | 0 => fun _ => x
  | n+1 => fun z => wedgeIntegral 0 z (fun s => B s (term n s))

private def dterm : ℕ → ℂ → E
  | 0 => fun _ => 0
  | n+1 => fun z => B z (term B x n z)

omit [CompleteSpace E] in
private theorem at_zero (n : ℕ) : term B x (n+1) 0 = 0 := by simp [term, wedgeIntegral]

include hb

private theorem term_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (term B x n) (dterm B x n z) z := by
  induction n generalizing z with
  | zero => exact hasDerivAt_const _ _
  | succ n ih =>
    have h := hb.clm_apply (show Differentiable ℂ (term B x n) from
      fun t => (ih t).differentiableAt)
    have hd := h.differentiableOn (s:=ball 0 (‖z‖+1))
    exact hd.isConservativeOn.hasDerivAt_wedgeIntegral hd.continuousOn
      (show z ∈ ball (0:ℂ) (‖z‖+1) by simp)

private theorem bound {C R : ℝ} (hc : 0 < C) (h : ∀ z : ℂ, ‖z‖ ≤ R → ‖B z‖ ≤ C)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖term B x n z‖ ≤ (1/2:ℝ)^n * (‖x‖ * Real.exp (2*C*‖z‖)) := by
  induction n generalizing z with
  | zero =>
    simp only [term,pow_zero,one_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))
  | succ n ih =>
    let f (r : ℝ) := term B x (n+1) (↑r*z)
    let f' (r : ℝ) := z • B (↑r*z) (term B x n (↑r*z))
    have hf (r : ℝ) : HasDerivAt f (f' r) r := by
      have d : HasDerivAt ofReal 1 r := by simpa using! ofRealCLM.hasDerivAt (x:=r)
      simpa only [one_mul] using! (term_deriv B x hb (n+1) (↑r*z)).scomp_of_eq r
        (d.mul_const z) rfl
    have hm (r : ℝ) : HasDerivAt
        (fun t => (1/2:ℝ)^(n+1) * (‖x‖ * Real.exp (2*C*‖z‖*t)))
        (‖z‖ * (C * ((1/2:ℝ)^n * (‖x‖ * Real.exp (2*C*‖z‖*r))))) r := by
      apply (((((hasDerivAt_id' r).const_mul (2*C*‖z‖)).exp).const_mul ‖x‖).const_mul _).congr_deriv
      ring
    have h1 : ‖f 1‖ ≤ (1/2:ℝ)^(n+1) * (‖x‖ * Real.exp (2*C*‖z‖*1)) := by
      apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := f) (f' := f') (a:=0) (b:=1) (fun r _ => (hf r).continuousAt.continuousWithinAt)
        (fun r _ => (hf r).hasDerivWithinAt) _ hm _ (right_mem_Icc.mpr zero_le_one)
      · simp only [f,ofReal_zero,zero_mul,at_zero,norm_zero]; positivity
      intro r hr
      have e : ‖(↑r:ℂ)*z‖ = r*‖z‖ := by
        rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
      have ht : ‖(↑r:ℂ)*z‖ ≤ R := by
        rw [e]
        exact (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans hz
      unfold f'
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine ((B _).le_opNorm _).trans (mul_le_mul (h _ ht) ?_ (norm_nonneg _) hc.le)
      simpa only [e,← mul_assoc,mul_comm r ‖z‖] using ih _ ht
    simpa [f] using h1

omit [CompleteSpace E] in
private theorem disk_bound (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖B z‖ ≤ C := by
  obtain ⟨C,h⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hb.continuous.continuousOn
  refine ⟨|C| + 1,by positivity,fun z hz => ?_⟩
  exact (h z (by simpa using hz)).trans (by linarith [le_abs_self C])

omit hb [CompleteSpace E] in
private theorem geometric : Summable (fun n : ℕ => (1/2:ℝ)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem summ (t : ℂ) : Summable (fun n => term B x n t) := by
  obtain ⟨C,hc,h⟩ := disk_bound B hb ‖t‖
  exact .of_norm_bounded (geometric.mul_right (‖x‖ * Real.exp (2*C*‖t‖)))
    (fun n => bound B x hb hc h n t le_rfl)

theorem solve : ∃ y : ℂ → E, y 0 = x ∧ ∀ z, HasDerivAt y (B z (y z)) z := by
  refine ⟨fun z => ∑' n, term B x n z,?_,?_⟩
  · change (∑' n, term B x n 0) = x
    rw [(summ B x hb 0).tsum_eq_zero_add]
    simp [term,wedgeIntegral]
  intro t
  let R := ‖t‖+1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨C,hc,h⟩ := disk_bound B hb R
  let m := fun n : ℕ => (1/2:ℝ)^n * (2*C * (‖x‖ * Real.exp (2*C*R)))
  have hu : Summable m := geometric.mul_right _
  have hd : ∀ n : ℕ, ∀ z ∈ ball (0:ℂ) R, ‖dterm B x n z‖ ≤ m n := by
    intro n z hz
    have hk : ‖z‖ ≤ R := le_of_lt (by simpa using hz)
    cases n with
    | zero => simp only [dterm, norm_zero,m]; positivity
    | succ n =>
      refine ((B z).le_opNorm _).trans ?_
      unfold m
      rw [show (1/2:ℝ)^(n+1)*(2*C * (‖x‖ * Real.exp (2*C*R))) =
          C * ((1/2:ℝ)^n * (‖x‖ * Real.exp (2*C*R))) by ring]
      apply mul_le_mul (h z hk) _ (norm_nonneg _) hc.le
      refine (bound B x hb hc h n z hk).trans ?_
      gcongr
  have ht : t ∈ ball (0:ℂ) R := by simp [R]
  apply (hasDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball _ _).isPreconnected
    (fun n z _ => term_deriv B x hb n z) hd ht (summ B x hb t) ht).congr_deriv
  have hs : Summable (fun n => dterm B x n t) :=
    .of_norm_bounded hu (fun n => hd n t ht)
  rw [hs.tsum_eq_zero_add]
  simp only [dterm,zero_add]
  exact ((B t).map_tsum (summ B x hb t)).symm

omit hb in
theorem fundamental (h : Differentiable ℂ B) :
    ∃ y : ℂ → E →L[ℂ] E, y 0 = ContinuousLinearMap.id ℂ E ∧
      ∀ z v, HasDerivAt (fun s => y s v) (B z (y z v)) z := by
  let A := fun z => ContinuousLinearMap.compL ℂ E E E (B z)
  have ha : Differentiable ℂ A := (ContinuousLinearMap.compL ℂ E E E).differentiable.comp h
  obtain ⟨y,hy,hd⟩ := solve A (ContinuousLinearMap.id ℂ E) ha
  exact ⟨y,hy,fun z v => (ContinuousLinearMap.apply ℂ E v).hasFDerivAt.comp_hasDerivAt z (hd z)⟩

end Entire

open Matrix
variable {ι : Type*} [Fintype ι] (A M G : Matrix ι ι ℝ)

private def base : V ι →ₗ[ℂ] V ι where
  toFun x := rhs A M 0 0 x
  map_smul' a x := rhs_smul _ _ _ _ _ _
  map_add' x y := by
    apply Prod.ext <;> simp only [rhs,Prod.fst_add,Prod.snd_add,mulVec_add] <;> abel

private def grad : V ι →ₗ[ℂ] V ι where
  toFun x := (0,-(G.map ofReal *ᵥ x.1))
  map_smul' a x := by apply Prod.ext <;> simp [mulVec_smul]
  map_add' x y := by apply Prod.ext <;> simp [mulVec_add, add_comm]

def generator (z : ℂ) : V ι →L[ℂ] V ι :=
  (base A M).toContinuousLinearMap + exp (-2*z) • (grad G).toContinuousLinearMap

lemma generator_eval (z : ℂ) (x : V ι) : generator A M G z x = rhs A M G z x := by
  have hz : (0 : Matrix ι ι ℝ).map ofReal = 0 := by ext; simp
  change rhs A M 0 0 x + exp (-2*z) • ((0,-(G.map ofReal *ᵥ x.1)) : V ι) = _
  apply Prod.ext <;> simp [rhs,hz,add_mulVec,smul_mulVec]; abel

theorem exists_flow : Nonempty (Flow A M G) := by
  have h : Differentiable ℂ (generator A M G) := by unfold generator; fun_prop
  obtain ⟨y,hy,hd⟩ := Entire.fundamental _ h
  refine ⟨⟨fun z => (y z).toLinearMap, by rw [hy]; rfl, fun z v => ?_⟩⟩
  rw [← generator_eval]
  exact hd z v

end Nilpotent.General
