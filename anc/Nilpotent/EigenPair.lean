import Nilpotent.Freeze

/-! # Existence of the negative clock root and the signed unit heavy mode -/
noncomputable section
namespace Nilpotent.General
open Complex Matrix Filter Nilpotent.General.Even Reflection Topology
open scoped ComplexConjugate Real
variable {ι κ : Type*} [Fintype ι] {A M : Matrix ι ι ℝ}

theorem skew_main (ha : Aᵀ = -A) (hm : Mᵀ=M) (x y : V ι) :
    W (mainOp A M x) y + W x (mainOp A M y) = 0 := by
  have h := symplectic_rhs ha hm (G:=0) (by simp) 0 x y
  simp only [rhs,Matrix.map_zero _ ofReal_zero,smul_zero,add_zero] at h; exact h

variable [Fintype κ] (ha : Aᵀ = -A) (hm : Mᵀ=M)
    (b : Module.Basis κ ℂ (V ι)) {s : κ → ℂ}
    (he : ∀ j, s j • b j = mainOp A M (b j))

include he in
omit [Fintype κ] in theorem coord_main (j : κ) (x : V ι) :
    b.repr (mainOp A M x) j = s j * b.repr x j := by
  classical
  have h : (b.coord j).comp (mainOp A M).toLinearMap = s j • b.coord j := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,← he,map_smul,LinearMap.smul_apply]
    by_cases h : i = j
    · subst i;rfl
    simp [Module.Basis.coord_apply,b.repr_self,h]
  exact DFunLike.congr_fun h x

include he in
theorem eigen_single {x : V ι} {z : ℂ} (hx : z • x = mainOp A M x)
    (k : κ) (h : ∀ i, s i = z → i = k) : x = b.repr x k • b k := by
  classical
  refine (b.sum_repr x).symm.trans ?_
  apply Finset.sum_eq_single k _ (by simp)
  intro i _ hi
  have e := coord_main b he i x
  rw [← hx,map_smul,Finsupp.smul_apply,smul_eq_mul] at e
  have h0 : b.repr x i = 0 := by
    by_contra hn
    exact hi (h i (mul_right_cancel₀ hn e.symm))
  rw [h0,zero_smul]

include ha hm he in
theorem opposite (j : κ) : ∃ k, s k = -(s j) ∧ W (b j) (b k) ≠ 0 := by
  have h : ∃ k, W (b j) (b k) ≠ 0 := by
    by_contra! e
    apply b.ne_zero j
    apply W_nondegenerate
    intro y
    change form (b j) y = 0
    rw [← b.sum_repr y,map_sum]
    simp only [map_smul,show ∀ i, form (b j) (b i) = 0 from e,smul_zero,Finset.sum_const_zero]
  obtain ⟨k,hk⟩ := h
  have u := skew_main ha hm (b j) (b k)
  rw [← he,← he] at u
  have v : W (s j • b j) (b k) = s j * W (b j) (b k) := by
    simpa using W_smul (b j) (b k) (s j) 1
  have w : W (b j) (s k • b k) = s k * W (b j) (b k) := by
    simpa using W_smul (b j) (b k) 1 (s k)
  rw [v,w,← add_mul] at u
  exact ⟨k,eq_neg_of_add_eq_zero_left (by rw [add_comm];exact (mul_eq_zero.mp u).resolve_right hk),hk⟩

include ha hm he in
theorem clock_dual (j : κ) (hj : s j = 3/2) :
    ∃ p₀ : V ι, p₀ ≠ 0 ∧ star p₀ = p₀ ∧ (-3/2:ℂ) • p₀ = mainOp A M p₀ := by
  obtain ⟨k,hk,_⟩ := opposite ha hm b he j
  rw [hj,← neg_div] at hk
  have h := he k
  rw [hk] at h
  have e := congrArg star h
  rw [star_smul,real_main] at e
  have eq : star (-3/2:ℂ) = -3/2 := by simp
  rw [eq] at e
  by_cases hn : b k + star (b k) = 0
  · refine ⟨I • b k,smul_ne_zero I_ne_zero (b.ne_zero k),?_,?_⟩
    · rw [star_smul,star_def,conj_I,eq_neg_of_add_eq_zero_right hn,neg_smul,smul_neg,neg_neg]
    rw [smul_comm (-3/2:ℂ),h,map_smul]
  refine ⟨_,hn,by rw [star_add,star_star,add_comm],?_⟩
  rw [smul_add,map_add,h,e]

include ha hm he in
theorem heavy_nonzero (j : κ) {μ : ℝ} (hj : s j = I*μ)
    (hs : ∀ k l, s k = -I*μ → s l = -I*μ → k=l) :
    W (b j) (star (b j)) ≠ 0 := by
  obtain ⟨k,hk,hn⟩ := opposite ha hm b he j
  rw [hj,← neg_mul] at hk
  have h := congrArg star (he j)
  rw [star_smul,real_main,hj,star_def,map_mul,conj_I,conj_ofReal] at h
  have e := eigen_single b he h k (fun i hi => hs i k hi hk)
  have h0 : b.repr (star (b j)) k ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at e
    exact b.ne_zero j (star_eq_zero.mp e)
  rw [e]
  simpa only [one_smul,one_mul] using
    (W_smul (b j) (b k) 1 (b.repr (star (b j)) k)).trans_ne (by
      rw [one_mul];exact mul_ne_zero h0 hn)

theorem unit_heavy {x : V ι} (hn : W x (star x) ≠ 0) :
    ∃ a ε : ℝ, 0 < a ∧ (ε = 1 ∨ ε = -1) ∧ W ((a:ℂ) • x) (star ((a:ℂ) • x)) = -I*ε := by
  let z := W x (star x)
  have he : conj z = -z := by
    unfold z
    rw [← W_star,star_star,W_swap]
  have hz : z.re = 0 := by
    have e := congrArg Complex.re he
    simp at e
    linarith
  have e := re_add_im z
  rw [hz,ofReal_zero,zero_add] at e
  have h : z.im ≠ 0 := by
    intro h
    rw [h,ofReal_zero,zero_mul] at e
    exact hn e.symm
  let a := (√|z.im|)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hb : a^2 = |z.im|⁻¹ := by unfold a; rw [inv_pow,Real.sq_sqrt (abs_nonneg _)]
  refine ⟨a, -z.im / |z.im|,ha,?_,?_⟩
  · rcases h.lt_or_gt with hl | hg
    · left;rw [abs_of_neg hl,div_self (neg_ne_zero.mpr h)]
    right;rw [abs_of_pos hg,neg_div,div_self h]
  rw [star_smul,star_def,conj_ofReal,W_smul,← sq,← ofReal_pow,hb]
  change (↑(|z.im|⁻¹) : ℂ) * z = _
  conv => lhs; rhs; rw [← e]
  push_cast
  ring

include ha hm he in
theorem heavy_basis (j : κ) {μ : ℝ} (hj : s j = I*μ)
    (hs : ∀ k l, s k = -I*μ → s l = -I*μ → k=l) :
    ∃ a ε : ℝ, 0 < a ∧ (ε = 1 ∨ ε = -1) ∧
      W ((a:ℂ) • b j) (star ((a:ℂ) • b j)) = -I*ε :=
  unit_heavy (heavy_nonzero ha hm b he j hj hs)
end Nilpotent.General
