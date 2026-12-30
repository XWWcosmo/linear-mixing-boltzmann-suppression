import Nilpotent.Canonical
import Nilpotent.Branches

/-! Linking canonical coordinates on the real ray to a decaying subspace
on the imaginary ray. These lemmas are conditional on the axis transfer. -/
noncomputable section
namespace Nilpotent.General
open Complex Matrix Reflection Filter
open scoped ComplexConjugate Topology
variable {ι : Type*} [Fintype ι]

def reflects (v : ι → V ι) (S : Matrix ι ι ℂ) :=
  ∀ j, v j = -∑ i, S i j • star (v i)

lemma pair_star (x y : V ι) : W (star x) (star y) = conj (W x y) := by
  simp [W,dotProduct]

lemma combine (x : V ι) (z : ι → ℂ) (v : ι → V ι) :
    W x (-∑ i, z i • v i) = -∑ i, z i * W x (v i) := by
  let L : V ι →ₗ[ℂ] ℂ := {
    toFun := W x
    map_add' := by intros; simp [W,dotProduct_add];ring
    map_smul' := by intros; simp [W,dotProduct_smul]; ring }
  change L _ = _
  rw [map_neg,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

theorem cross_zero (v : ι → V ι) (a : ℝ → ι → V ι)
    (h : ∀ y : ℝ, 0 < y → ∀ i j, W (a y i) (star (a y j)) = W (v i) (star (v j)))
    (hd : ∀ i, Tendsto (fun y => a y i) atTop (𝓝 0)) :
    ∀ i j, W (v i) (star (v j)) = 0 := by
  intro i j
  have hc : Continuous (fun x : V ι × V ι => W x.1 (star x.2)) := by
    simp only [W,dotProduct]; fun_prop
  have ht := (hc.tendsto _).comp ((hd i).prodMk_nhds (hd j))
  simp only [Function.comp_def,star_zero,show W (0:V ι) 0 = 0 by simp [W]] at ht
  apply tendsto_nhds_unique (f:=fun _ : ℝ => W (v i) (star (v j))) (l:=atTop) tendsto_const_nhds
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  exact h y hy i j

variable {v : ι → V ι} {S : Matrix ι ι ℂ}

theorem paired (h : reflects v S) (x : V ι) (j : ι) :
    W x (v j) = -∑ i, S i j * W x (star (v i)) :=
  (congrArg (W x) (h j)).trans (combine _ _ _)

variable [DecidableEq ι]
theorem involution (h : reflects v S) (w : ι → V ι)
    (hw : ∀ i j, W (w i) (v j) = if i=j then -1 else 0) :
    S.map star * S = 1 := by
  have a (i j : ι) : W (star (w i)) (v j) = S i j := by
    rw [paired h]
    simp [pair_star,hw,apply_ite (starRingEnd ℂ),mul_ite]
  ext i j
  have b (k : ι) : W (w i) (star (v k)) = star (S i k) := by
    rw [← a i k,star_def,← pair_star,star_star]
  have e := paired h (w i) j
  simp_rw [b] at e
  rw [hw] at e
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [Matrix.map_apply,mul_comm (star _)]
  rw [← neg_inj,← e]; split <;> simp

variable (E : V ι ≃ₗ[ℂ] V ι) (u : ι → V ι)
variable (hw : ∀ x z, W (E x) (E z) = -I * W x z)
variable (hs : reflects (fun i => E (u i)) S)

omit [DecidableEq ι] in
include hw hs in
theorem frozen_reflect (P : V ι) (hp : star (E P) = -(E P)) :
    readout P u = -T S (readout P u) := by
  funext j
  have h := paired hs (E P) j
  have a (i : ι) : W (E P) (star (E (u i))) = -conj (-I * W P (u i)) := by
    rw [← hw,← pair_star,hp]
    simp [W,neg_dotProduct]
    ring
  simp only [hw,a,map_mul,map_neg,conj_I,neg_neg] at h
  simp only [readout,Pi.neg_apply,T,vecMul,dotProduct,Pi.star_apply,star_def]
  apply mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero)
  rw [h,mul_neg,Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl
  intros;ring

omit [DecidableEq ι] in
include hw hs in
theorem heavy_reflect (F : V ι) (ε h : ℝ)
    (hf : E (star F) = (-I*h) • star (E F)) :
    dual F u ε = (-I*h) • T S (proj F u ε) := by
  funext j
  have e := paired hs (E (star F)) j
  have a (i : ι) : W (E (star F)) (star (E (u i))) = (-I*h)*conj (-I * W F (u i)) := by
    rw [← hw,← pair_star,hf]
    simp [W,smul_dotProduct,mul_sub]
  simp only [hw,a,map_mul,map_neg,conj_I,neg_neg] at e
  simp only [dual,proj,T,vecMul,dotProduct,Pi.star_apply,star_def,Pi.smul_apply,smul_eq_mul,
    map_div₀,map_mul,map_neg,conj_I,neg_neg,conj_ofReal]
  apply mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero)
  rw [← mul_div_assoc,e,neg_div,Finset.sum_div,Finset.mul_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring_nf

include hw in
theorem reflected_space
    (hu : ∀ i j, W (u i) (u j) = 0)
    (hu' : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    (ho : ∀ i j, W (E (u i)) (star (E (u j))) = 0) :
    ∃ S : Matrix ι ι ℂ, reflects (fun i => E (u i)) S ∧ S.map star * S = 1 := by
  have hv (j i : ι) : W (u i) (E.symm (star (E (u j)))) = 0 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero)
    rw [← hw,E.apply_symm_apply,ho,mul_zero]
  choose c hc using fun j => lagrangian u hu hu' _ (hv j)
  let A : Matrix ι ι ℂ := Matrix.of fun i j => -conj (c j i)
  have ha : reflects (fun i => E (u i)) A := by
    intro j
    have h := congrArg (fun x => star (E x)) (hc j)
    simpa [A,map_sum,star_sum,star_smul] using h
  refine ⟨A,ha,involution ha (fun i => E (star (u i))) ?_⟩
  intro i j
  rw [hw,W_swap,hu']
  by_cases e : i=j
  · subst i; simp
  · simp [e,Ne.symm e]

omit [DecidableEq ι] in
include hw in
theorem isolated {μ : ℝ} (hμ : 0 < μ) {P F : V ι} (hp : star P = P)
    (hP : star (E P) = -E P)
    (hF : E (star F) = (-I*↑(Real.exp (-(Real.pi*μ)))) • star (E F)) :
    W P F = 0 := by
  have a := hw P (star F)
  have b : W P (star F) = conj (W P F) := by rw [← pair_star,hp]
  rw [b,hF,show W (E P) ((-I*↑(Real.exp (-(Real.pi*μ)))) • star (E F)) =
        (-I*↑(Real.exp (-(Real.pi*μ)))) * W (E P) (star (E F)) by
          simp [W,dotProduct_smul,mul_sub],
      show W (E P) (star (E F)) = -conj (-I * W P F) by
        rw [← hw,← pair_star,hP]; simp [W,neg_dotProduct]; ring] at a
  have e := congrArg norm a
  simp only [norm_mul,norm_neg,norm_I,one_mul,norm_conj,norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at e
  have he : Real.exp (-(Real.pi*μ)) < 1 := Real.exp_lt_one_iff.mpr (by
    have := Real.pi_pos; nlinarith)
  by_contra h
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr h) he).ne e

/-- Pick the actual maximal singular exponent, including repeated singular values. -/
def upper [Nonempty ι] (S : Matrix ι ι ℂ) :=
  Finset.univ.sup' Finset.univ_nonempty (x S)
def singularShift [Nonempty ι] (S : Matrix ι ι ℂ) := Real.log (upper S)/(2*Real.pi)

theorem upper_spec [Nonempty ι] (A : Matrix ι ι ℂ) :
    ∀ i, x A i ≤ Real.exp (Real.pi * (2 * singularShift A)) := by
  intro i
  have h : x A i ≤ upper A := Finset.le_sup' _ (Finset.mem_univ _)
  unfold singularShift
  rw [show Real.pi * (2*(Real.log (upper A)/(2*Real.pi))) = Real.log (upper A) by
        have := Real.pi_pos;field_simp]
  by_cases hu : 0 < upper A
  · rwa [Real.exp_log hu]
  exact h.trans ((not_lt.mp hu).trans (Real.exp_pos _).le)

include hw in
theorem bound_from_axis [Nonempty ι]
    (hu : ∀ i j, W (u i) (u j) = 0)
    (hu' : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    (ho : ∀ i j, W (E (u i)) (star (E (u j))) = 0)
    (P F : V ι) (ε μ : ℝ) (hp : star P = P) (hμ : 0 < μ)
    (he : ε = 1 ∨ ε = -1) (hn : W F (star F) = -I*ε)
    (hP : star (E P) = -E P)
    (hF : E (star F) = (-I*↑(Real.exp (-(Real.pi*μ)))) • star (E F))
    (hm : mass (readout P u) = 1) :
    ∃ A : Matrix ι ι ℂ, reflects (fun i => E (u i)) A ∧ A.map star * A = 1 ∧
      readout P u = -T A (readout P u) ∧
      dual F u ε = (-I*↑(Real.exp (-(Real.pi*μ)))) • T A (proj F u ε) ∧
      mass (proj F u ε) - mass (dual F u ε) = ε ∧
      innerRow (readout P u) (proj F u ε) = star (innerRow (readout P u) (dual F u ε)) ∧
      (singularShift A ≤ μ → ∀ d : ℂ, ‖d * innerRow (readout P u) (proj F u ε)‖^2 ≤ ‖d‖^2 *
        (2 * Real.sinh (Real.pi * singularShift A)^2 / Real.sinh (2*Real.pi*μ))) := by
  obtain ⟨A,hA,ha⟩ := reflected_space E u hw hu hu' ho
  have p := frozen_reflect E u hw hA P hP
  have b := heavy_reflect E u hw hA F ε _ hF
  obtain ⟨e,z⟩ := canonical u hu hu' P F ε hp (isolated E hw hμ hp hP hF) he hn
  refine ⟨A,hA,ha,p,b,e,z,fun h d =>
    Branches.bound d hμ h ha (upper_spec A) hm p b (e.symm ▸ he) ?_⟩
  rw [star_mul,star_star,← z,mul_comm]
end Nilpotent.General
