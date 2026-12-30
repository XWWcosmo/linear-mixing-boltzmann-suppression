import Nilpotent.AppB

/-! Imaginary-axis matching of the physical field and its y derivative.
No invertibility condition is placed on the field values alone. -/
noncomputable section
namespace Nilpotent.AppB
open Matrix Complex General Channels
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι] {A M G : Matrix ι ι ℝ}
  (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)
  {u : ι → V ι} {S : Matrix ι ι ℂ} {y : ℝ}

lemma axis_mem (hy : 0 < y) : -I * (y * I) ∈ slitPlane := by
  rw [show -I * (y * I) = (y:ℂ) by linear_combination -(y:ℂ)*I_sq]
  exact mem_slitPlane_iff.mpr (.inl hy)

def jet (y : ℝ) : V ι →ₗ[ℂ] V ι :=
  let z := (y:ℂ) * I
  let p := LinearMap.fst ℂ (ι → ℂ) (ι → ℂ)
  (p.prod ((I * z⁻¹) • speed A)).comp (state f z)

theorem jet_data (hy : 0 < y) (x : V ι) :
    jet f y x = (wave f x (y*I), I • deriv (wave f x) (y*I)) ∧
    HasDerivAt (fun t : ℝ => wave f x (t*I)) (jet f y x).2 y := by
  have h := derivative f x (axis_mem hy)
  have h' : HasDerivAt (fun t : ℝ => (t:ℂ)*I) I y := by
    simpa using (hasDerivAt_id' (y:ℂ)).mul_const I |>.comp_ofReal
  constructor
  · rw [h.deriv,← mul_smul]; rfl
  have a := h.scomp y h'
  rw [← mul_smul] at a
  exact a

include ha hm hg in
theorem stack (h : reflects (fun i => f.E ha hm hg 0 (u i)) S) (hy : 0 < y) :
    reflects (fun i => jet f y (u i)) S := by
  intro i
  have e := reflected f ha hm hg h (axis_mem hy) i
  rw [show -conj (y*I) = (y:ℂ)*I by simp] at e
  let P := LinearMap.fst ℂ (ι → ℂ) (ι → ℂ)
  let Q := LinearMap.snd ℂ (ι → ℂ) (ι → ℂ)
  apply Prod.ext
  · change P (jet f y (u i)) = P (-∑ j, S j i • star (jet f y (u j)))
    simp only [map_neg,map_sum,map_smul,(jet_data f hy _).1]
    exact e.1
  · change Q (jet f y (u i)) = Q (-∑ j, S j i • star (jet f y (u j)))
    simp only [map_neg,map_sum,map_smul,(jet_data f hy _).1]
    change I • deriv (wave f (u i)) _ = -∑ j, S j i • star (I • deriv (wave f (u j)) _)
    rw [e.2, Finset.smul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_smul,star_def,conj_I,neg_smul,smul_neg,neg_neg,smul_comm]

include ha hm hg in
theorem jet_inj (hy : 0 < y) : Function.Injective (jet f y) := by
  intro x w h
  let z := (y:ℂ)*I
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hy.ne') I_ne_zero
  have hp : (state f z x).1 = (state f z w).1 := by exact (congrArg Prod.fst h : (jet f y x).1 = (jet f y w).1)
  have hv : (I*z⁻¹) • speed A (state f z x) = (I*z⁻¹) • speed A (state f z w) :=
    congrArg Prod.snd h
  have ht := smul_right_injective _ (mul_ne_zero I_ne_zero (inv_ne_zero hz)) hv
  rw [speed_eq,speed_eq,hp] at ht
  have he : state f z x = state f z w := Prod.ext hp (sub_right_inj.mp ht)
  exact (f.bijective ha hm hg _).1 (smul_right_injective _ (exp_ne_zero _) he)

variable [DecidableEq ι]
include ha hm hg in
theorem full_rank (hy : 0 < y)
    (hu : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    {c : ι → ℂ} (hz : ∑ i, c i • jet f y (u i) = 0) : c = 0 := by
  have hh : ∑ i, c i • u i = 0 :=
    jet_inj f ha hm hg hy (by simpa only [map_zero,map_sum,map_smul] using hz)
  funext j
  have a := congrArg (form (star (u j))) hh
  have e (i) : form (star (u j)) (u i) = -(if i=j then I else 0) :=
    (W_swap _ _).trans (congrArg Neg.neg (hu i j))
  simp only [map_sum,map_smul,map_zero,e,smul_eq_mul,mul_neg,mul_ite,
    mul_zero,Finset.sum_neg_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    neg_eq_zero] at a
  exact (mul_eq_zero.mp a).resolve_right I_ne_zero

def fields (u : ι → V ι) (y : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun a b => wave f (u b) (y*I) a

include ha hm hg in
theorem inverse_formula (h : reflects (fun i => f.E ha hm hg 0 (u i)) S)
    (hy : 0 < y) (hinv : IsUnit ((fields f u y).map star).det) :
    S = -((fields f u y).map star)⁻¹ * fields f u y := by
  have e : fields f u y = -((fields f u y).map star * S) := by
    ext a i
    have t := (reflected f ha hm hg h (axis_mem hy) i).1
    rw [show -conj (y*I) = (y:ℂ)*I by simp] at t
    simpa [fields,Matrix.mul_apply,Finset.sum_apply,mul_comm] using congrFun t a
  rw [Matrix.neg_mul,← mul_neg,show -fields f u y = (fields f u y).map star * S from
    neg_eq_iff_eq_neg.mpr e,← Matrix.mul_assoc,nonsing_inv_mul _ hinv,Matrix.one_mul]
end Nilpotent.AppB
