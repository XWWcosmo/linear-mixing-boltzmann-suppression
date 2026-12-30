import Nilpotent.ManyFock
import Nilpotent.Monodromy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The rotating degenerate spectator in (3.5), H=k=1.
The mass parameter m below is the common completed mass squared minus 9/4. -/
noncomputable section
namespace Nilpotent.Spectator
open General Matrix Complex
open scoped ComplexConjugate
local notation "J" => Fin 2

def A (ν : ℝ) : Matrix J J ℝ := !![0,ν;-ν,0]

def R (ν : ℝ) (z : ℂ) : Matrix J J ℂ :=
  !![cos (ν*z),-sin (ν*z);sin (ν*z),cos (ν*z)]

def lift (ν : ℝ) (u v : ℂ → ℂ) (j : J) (z : ℂ) : V J :=
  (fun i => u z * R ν z i j, fun i => v z * R ν z i j)

variable {m : ℝ} {u v : ℂ → ℂ}

theorem rotate (ν : ℝ) (j : J) (z : ℂ)
    (hu : HasDerivAt u (v z) z)
    (hv : HasDerivAt v (-(m + exp (-2*z))*u z) z) :
    HasDerivAt (lift ν u v j) (rhs (A ν) (m • 1) 1 z (lift ν u v j z)) z := by
  have h := (hasDerivAt_id' z).const_mul (ν:ℂ)
  have dr (i : J) : HasDerivAt (fun t => R ν t i j)
      (-((A ν).map ofReal *ᵥ (fun k => R ν z k j)) i) z := by
    fin_cases i <;> fin_cases j <;> simp [R,A,mulVec,dotProduct,Fin.sum_univ_two]
    · exact h.ccos.congr_deriv (by ring)
    · exact h.csin.neg.congr_deriv (by ring)
    · exact h.csin.congr_deriv (by ring)
    · exact h.ccos.congr_deriv (by ring)
  refine HasDerivAt.prodMk (hasDerivAt_pi.mpr fun i => ?_) (hasDerivAt_pi.mpr fun i => ?_)
  · apply (hu.mul (dr i)).congr_deriv
    simp [lift,mulVec,dotProduct,Fin.sum_univ_two]
    ring
  · apply (hv.mul (dr i)).congr_deriv
    fin_cases i <;> simp [lift,mulVec,dotProduct,Fin.sum_univ_two] <;> ring

theorem evolution (ν : ℝ) (f : Flow (A ν) (m • 1) 1)
    (hu : ∀ z, HasDerivAt u (v z) z)
    (hv : ∀ z, HasDerivAt v (-(m + exp (-2*z))*u z) z) (j : J) (z : ℂ) :
    f.Y z (lift ν u v j 0) = lift ν u v j z := by
  have ha : (A ν)ᵀ = - A ν := by ext i k; fin_cases i <;> fin_cases k <;> simp [A]
  exact f.evolve ha (by simp) (by simp) (fun t => rotate ν j t (hu t) (hv t)) z

abbrev Scalar (m : ℝ) := Flow (0 : Matrix (Fin 1) (Fin 1) ℝ) (m • 1) 1

def init (x : V (Fin 1)) (j : J) : V J := (Pi.single j (x.1 0),Pi.single j (x.2 0))

variable (ν : ℝ) (f : Flow (A ν) (m • 1) 1) (g : Scalar m) (x : V (Fin 1))
include g in
theorem reduce_pair (j : J) (z : ℂ) :
    f.Y z (init x j) = lift ν (fun z => (g.Y z x).1 0) (fun z => (g.Y z x).2 0) j z := by
  let a (t : ℂ) := (g.Y t x).1 0
  let b (t : ℂ) := (g.Y t x).2 0
  have hu (t : ℂ) : HasDerivAt a (b t) t := by
    have d := (ContinuousLinearMap.fst ℂ _ _).hasFDerivAt.comp_hasDerivAt t (g.ode t x)
    simpa [a,b,rhs,mulVec,dotProduct,Function.comp_def] using (hasDerivAt_pi.mp d 0)
  have hv (t : ℂ) : HasDerivAt b (-(m + exp (-2*t))*a t) t := by
    have d := (ContinuousLinearMap.snd ℂ _ _).hasFDerivAt.comp_hasDerivAt t (g.ode t x)
    apply (hasDerivAt_pi.mp d 0).congr_deriv
    simp [a,rhs,mulVec,dotProduct];ring
  have he : init x j = lift ν a b j 0 := by
    ext k <;> fin_cases k <;> fin_cases j <;> simp [init,lift,R,a,b,g.initial]
  rw [he,evolution ν f hu hv]

def field (t : ℝ) (j : J) := exp (-3*t/2) * (f.Y t (init x j)).1 0
def scalar (t : ℝ) := exp (-3*t/2) * (g.Y t x).1 0

theorem covariance (s t : ℝ) :
    ∑ j, field ν f x s j * conj (field ν f x t j) =
      scalar g x s * conj (scalar g x t) * (Real.cos (ν*(s-t)):ℂ) := by
  simp only [field,scalar,Fin.sum_univ_two,reduce_pair ν f g,lift,R]
  simp [mul_sub,Real.cos_sub,← ofReal_mul,← ofReal_cos,← ofReal_sin]
  push_cast
  ring

theorem envelope (s t : ℝ) :
    ‖∑ j, field ν f x s j * conj (field ν f x t j)‖ ≤
      ‖scalar g x s * conj (scalar g x t)‖ := by
  rw [covariance ν f g, norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

theorem singlet (z : ℂ) (x : J → ℂ) :
    (R ν z *ᵥ x) ⬝ᵥ (R ν z *ᵥ x) = x ⬝ᵥ x := by
  simp [R,dotProduct,mulVec,Fin.sum_univ_two]
  linear_combination ((x 0)^2+(x 1)^2)*Complex.sin_sq_add_cos_sq ((ν:ℂ)*z)


theorem wightman (s t : ℝ) {L : Matrix J J ℂ} (h : L * Lᴴ = 1) :
    Many.field (field ν f x s ᵥ* L) (Many.field (field ν f x t ᵥ* L) Many.vac) 0 =
      Many.field (fun _ : Fin 1 => scalar g x s)
        (Many.field (fun _ : Fin 1 => scalar g x t) Many.vac) 0 *
          (Real.cos (ν*(s-t)):ℂ) := by
  rw [Many.two_point, Many.two_point, Reflection.innerRow_sum (ι:=Fin 1),
    Fintype.sum_unique, ← covariance ν f g, ← Reflection.innerRow_sum]
  unfold Reflection.innerRow
  rw [star_vecMul,dotProduct_comm,← dotProduct_mulVec,mulVec_mulVec,h,one_mulVec,dotProduct_comm]

open Filter Topology Channels
private theorem damp {a : ℝ → ℂ} (h : Tendsto a atTop (𝓝 0)) (i j : J) :
    Tendsto (fun y => a y * R ν (shift (-Real.log y)) i j) atTop (𝓝 0) := by
  let z (y : ℝ) := ν * shift (-Real.log y)
  have h₁ : Tendsto (fun y => a y * exp (z y * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp [norm_exp,z,shift]
    simpa using h.norm.mul_const (Real.exp (ν * (Real.pi/2)))
  have h₂ : Tendsto (fun y => a y * exp (-z y * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp [norm_exp,z,shift]
    simpa using h.norm.mul_const (Real.exp (ν * -(Real.pi/2)))
  have s : Tendsto (fun y => a y * sin (z y)) atTop (𝓝 0) := by
    simpa only [sin,← mul_div_assoc,← mul_assoc,mul_sub,sub_zero,zero_mul,zero_div]
      using ((h₂.sub h₁).mul_const I).div_const 2
  have c : Tendsto (fun y => a y * cos (z y)) atTop (𝓝 0) := by
    simpa only [cos,← mul_div_assoc,mul_add,zero_add,zero_div] using (h₁.add h₂).div_const 2
  fin_cases i <;> fin_cases j
  · exact c
  · simpa [R,z] using s.neg
  · exact s
  · exact c

abbrev One (m : ℝ) := Vacuum (0 : Matrix (Fin 1) (Fin 1) ℝ) (m • 1) 1
abbrev Two (ν m : ℝ) := Vacuum (A ν) (m • 1) 1
variable (w : One m) (v₀ : Two ν m)
lemma skew (ν : ℝ) : (A ν)ᵀ = -A ν := by ext i k; fin_cases i <;> fin_cases k <;> simp [A]

theorem rotated_decay (j : J) :
    Tendsto (fun y => v₀.f.E (skew ν) (by simp) (by simp) (-Real.log y)
      (init (w.u 0) j)) atTop (𝓝 0) := by
  have h := w.decays (by simp) (by simp) (by simp) 0
  change Tendsto (fun y => phase • w.f.Y (shift (-Real.log y)) (w.u 0)) atTop (𝓝 0) at h
  have h₁ := tendsto_pi_nhds.mp h.fst_nhds (0 : Fin 1)
  have h₂ := tendsto_pi_nhds.mp h.snd_nhds (0 : Fin 1)
  apply Filter.Tendsto.prodMk_nhds <;> apply tendsto_pi_nhds.mpr <;> intro i
  · simpa only [Flow.E_apply,reduce_pair ν v₀.f w.f,lift,Prod.smul_fst,Pi.smul_apply,
      smul_eq_mul,mul_assoc,Pi.zero_apply] using damp ν h₁ i j
  · simpa only [Flow.E_apply,reduce_pair ν v₀.f w.f,lift,Prod.smul_snd,Pi.smul_apply,
      smul_eq_mul,mul_assoc,Pi.zero_apply] using damp ν h₂ i j

theorem alignment :
    ∃ L : Matrix J J ℂ, L * Lᴴ = 1 ∧ ∀ i, v₀.u i = ∑ j, L j i • init (w.u 0) j := by
  have hw := (w.symplectic (by simp) (by simp) (by simp)).2 0 0
  simp [W,dotProduct] at hw
  have h (i j : J) : W (init (w.u 0) i) (init (w.u 0) j) = 0 := by
    fin_cases i <;> fin_cases j <;> simp [init,W,dotProduct,Fin.sum_univ_two] <;> ring
  have h' (i j : J) : W (init (w.u 0) i) (star (init (w.u 0) j)) = if i=j then I else 0 := by
    fin_cases i <;> fin_cases j <;> simp [init,W,dotProduct,Fin.sum_univ_two,hw]
  have hz (i j : J) : W (init (w.u 0) j) (v₀.u i) = 0 := by
    have hc : Continuous (fun p : V J × V J => W p.1 p.2) := by
      simp only [W,dotProduct]; fun_prop
    have ht := (hc.tendsto _).comp ((rotated_decay ν w v₀ j).prodMk_nhds
      (v₀.decays (skew ν) (by simp) (by simp) i))
    simp only [Function.comp_def,Flow.E_pair,show W (0:V J) 0 = 0 by simp [W]] at ht
    exact (mul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)).resolve_left
      (neg_ne_zero.mpr I_ne_zero)
  choose c hc using fun i => lagrangian _ h h' (v₀.u i) (hz i)
  let L := Matrix.of fun j i => c i j
  refine ⟨L,mul_eq_one_comm.mp ?_,hc⟩
  ext i k
  have e := (v₀.symplectic (skew ν) (by simp) (by simp)).2 k i
  rw [hc k,hc i] at e
  apply mul_left_cancel₀ I_ne_zero
  rw [Matrix.one_apply]
  have h₁ : W (∑ j, c k j • init (w.u 0) j) (star (∑ j, c i j • init (w.u 0) j)) =
      I * (Lᴴ*L) i k := by
    simp [init,W,dotProduct,Fin.sum_univ_two,L,Matrix.mul_apply]
    linear_combination (conj (c i 0) * c k 0 + conj (c i 1) * c k 1) * hw
  rw [← h₁,e]
  by_cases hki : i=k <;> simp [hki,eq_comm]

def row (t : ℝ) (j : J) := exp (-3*t/2) * (v₀.f.Y t (v₀.u j)).1 0

theorem result (s t : ℝ) :
    Many.field (row ν v₀ s) (Many.field (row ν v₀ t) Many.vac) 0 =
      Many.field (fun _ : Fin 1 => scalar w.f (w.u 0) s)
        (Many.field (fun _ : Fin 1 => scalar w.f (w.u 0) t) Many.vac) 0 *
          (Real.cos (ν*(s-t)):ℂ) := by
  obtain ⟨L,hL,h⟩ := alignment ν w v₀
  have e (z : ℝ) : row ν v₀ z = field ν v₀.f (w.u 0) z ᵥ* L := by
    funext j
    simp [row,field,h,vecMul,dotProduct,Fin.sum_univ_two]
    ring
  rw [e,e,wightman ν v₀.f w.f _ _ _ hL]

end Nilpotent.Spectator
