import Nilpotent.Canonical
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Complex-time canonical evolution of the rescaled fields and their covariant velocities. -/
noncomputable section
namespace Nilpotent.General
open Complex Matrix
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

def rhs (A M G : Matrix ι ι ℝ) (t : ℂ) (x : V ι) : V ι :=
  (x.2 - A.map ofReal *ᵥ x.1, -(A.map ofReal *ᵥ x.2) -
    (M.map ofReal + exp (-2*t) • G.map ofReal) *ᵥ x.1)

structure Flow (A M G : Matrix ι ι ℝ) where
  Y : ℂ → V ι →ₗ[ℂ] V ι
  initial : Y 0 = LinearMap.id
  ode : ∀ t x, HasDerivAt (fun z => Y z x) (rhs A M G t (Y t x)) t

def shift (s : ℝ) : ℂ := (s:ℂ) - I*Real.pi/2
def phase : ℂ := exp (I*3*Real.pi/4)

lemma phase_sq : phase^2 = -I := by
  rw [phase, sq, ← exp_add,
    show I*3*Real.pi/4 + I*3*Real.pi/4 =
      (Real.pi:ℂ)*I + (Real.pi:ℂ)/2*I by ring, exp_add,
    exp_pi_mul_I,exp_pi_div_two_mul_I,neg_one_mul]

lemma shifted_exp (s : ℝ) : exp (-2*shift s) = -↑(Real.exp (-2*s)) := by
  rw [shift, show -2*((s:ℂ) - I*Real.pi/2) = ↑(-2*s:ℝ) + (Real.pi:ℂ)*I by push_cast;ring,
    exp_add,exp_pi_mul_I,ofReal_exp,mul_neg_one]

lemma W_nondegenerate (x : V ι) (h : ∀ y, W x y = 0) : x = 0 := by
  classical
  apply Prod.ext
  · funext i
    simpa [W,dotProduct_single] using h (0,Pi.single i 1)
  · funext i
    simpa [W,dotProduct_single] using h (Pi.single i 1,0)

lemma W_smul (x y : V ι) (a b : ℂ) : W (a • x) (b • y) = a*b*W x y := by
  simp [W,smul_dotProduct,dotProduct_smul]
  ring

private lemma d_dot {K : Type} [RCLike K] [NormedAlgebra K ℂ]
    {f g : K → ι → ℂ} {a b : ι → ℂ} {t : K} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun z => f z ⬝ᵥ g z) (a ⬝ᵥ g t + f t ⬝ᵥ b) t := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i))

lemma dW {K : Type} [RCLike K] [NormedAlgebra K ℂ]
    {f g : K → V ι} {a b : V ι} {t : K} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun z => W (f z) (g z)) (W a (g t) + W (f t) b) t := by
  let P := ContinuousLinearMap.fst K (ι → ℂ) (ι → ℂ)
  let Q := ContinuousLinearMap.snd K (ι → ℂ) (ι → ℂ)
  have a₁ := P.hasFDerivAt.comp_hasDerivAt t hf
  have a₂ := Q.hasFDerivAt.comp_hasDerivAt t hf
  have b₁ := P.hasFDerivAt.comp_hasDerivAt t hg
  have b₂ := Q.hasFDerivAt.comp_hasDerivAt t hg
  apply ((d_dot a₁ b₂).sub (d_dot a₂ b₁)).congr_deriv
  change a.1 ⬝ᵥ (g t).2 + (f t).1 ⬝ᵥ b.2 - (a.2 ⬝ᵥ (g t).1 + (f t).2 ⬝ᵥ b.1) = _
  unfold W
  ring

variable {A M G : Matrix ι ι ℝ}

theorem symplectic_rhs (ha : Aᵀ = -A) (hm : Mᵀ=M) (hg : Gᵀ=G)
    (t : ℂ) (x y : V ι) :
    W (rhs A M G t x) y + W x (rhs A M G t y) = 0 := by
  have ha' : (A.map ofReal)ᵀ = -A.map ofReal := by
    rw [← transpose_map, ha, Matrix.map_neg _ ofReal_neg]
  have hm' : (M.map ofReal + exp (-2*t) • G.map ofReal)ᵀ =
      M.map ofReal + exp (-2*t) • G.map ofReal := by
    rw [transpose_add,transpose_smul, ← transpose_map,← transpose_map,hm,hg]
  simp only [W,rhs,sub_dotProduct,neg_dotProduct,dotProduct_sub,dotProduct_neg,
    dotProduct_mulVec, ← mulVec_transpose,ha',hm',neg_mulVec]
  ring

lemma rhs_star (A M G : Matrix ι ι ℝ) (s : ℝ) (x : V ι) :
    star (rhs A M G (shift s) x) = rhs A M G (shift s) (star x) := by
  simp only [rhs, shifted_exp]
  ext i <;> simp [mulVec,dotProduct, -ofReal_exp]

lemma rhs_smul (A M G : Matrix ι ι ℝ) (t a : ℂ) (x : V ι) :
    rhs A M G t (a • x) = a • rhs A M G t x := by
  apply Prod.ext <;> simp only [rhs,Prod.smul_fst,Prod.smul_snd,mulVec_smul,smul_sub,smul_neg]

namespace Flow
variable (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ=M) (hg : Gᵀ=G)
include ha hm hg
theorem preserve (t : ℂ) (x y : V ι) : W (f.Y t x) (f.Y t y) = W x y := by
  have h (z : ℂ) : HasDerivAt (fun s => W (f.Y s x) (f.Y s y)) 0 z :=
    (dW (f.ode z x) (f.ode z y)).congr_deriv (symplectic_rhs ha hm hg _ _ _)
  simpa [f.initial] using is_const_of_deriv_eq_zero (fun z => (h z).differentiableAt)
    (fun z => (h z).deriv) t 0

theorem bijective (t : ℂ) : Function.Bijective (f.Y t) := by
  rw [Function.Bijective,← LinearMap.injective_iff_surjective,and_self, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  intro x hx
  apply W_nondegenerate
  intro y
  rw [← f.preserve ha hm hg t,hx]
  simp [W]

def E (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ=M) (hg : Gᵀ=G)
    (s : ℝ) : V ι ≃ₗ[ℂ] V ι :=
  LinearEquiv.ofBijective (phase • f.Y (shift s)) (by
    rw [Function.Bijective,← LinearMap.injective_iff_surjective,and_self]
    intro x y h
    exact (f.bijective ha hm hg _).1 (smul_right_injective _ (exp_ne_zero _) h))

lemma E_apply (s : ℝ) (x : V ι) : f.E ha hm hg s x = phase • f.Y (shift s) x := rfl

theorem E_pair (s : ℝ) (x y : V ι) :
    W (f.E ha hm hg s x) (f.E ha hm hg s y) = -I * W x y := by
  rw [E_apply,E_apply,W_smul,← sq,phase_sq,f.preserve ha hm hg]

theorem E_deriv (s : ℝ) (x : V ι) :
    HasDerivAt (fun r => f.E ha hm hg r x) (rhs A M G (shift s) (f.E ha hm hg s x)) s := by
  have h : HasDerivAt shift 1 s := by
    have h0 : HasDerivAt ofReal 1 s := by simpa using! ofRealCLM.hasDerivAt (x:=s)
    exact h0.sub_const _
  have d := (f.ode (shift s) x).scomp s h
  rw [one_smul] at d
  simp only [E_apply, rhs_smul]
  exact d.const_smul phase

theorem E_star (s : ℝ) (x y : V ι) :
    W (f.E ha hm hg s x) (star (f.E ha hm hg s y)) =
    W (f.E ha hm hg 0 x) (star (f.E ha hm hg 0 y)) := by
  have h (z : ℝ) : HasDerivAt (fun t => W (f.E ha hm hg t x) (star (f.E ha hm hg t y))) 0 z := by
    apply (dW (f.E_deriv ha hm hg z x) (f.E_deriv ha hm hg z y).star).congr_deriv
    rw [rhs_star,symplectic_rhs ha hm hg]
  exact is_const_of_deriv_eq_zero (fun z => (h z).differentiableAt)
    (fun z => (h z).deriv) s 0

end Flow
end Nilpotent.General
