import Nilpotent.Response

/-! The complex entropy mode, for the branch with time factor exp(-i μ H t). -/
noncomputable section
namespace Nilpotent.Response
open Matrix Complex
variable {ι : Type*} [Fintype ι] {A D : Matrix ι ι ℝ} {μ : ℝ}
def R (y : ι → ℂ) := fun i => (y i).re
def J (y : ι → ℂ) := fun i => (y i).im

def form (μ : ℝ) (A : Matrix ι ι ℝ) (y : ι → ℂ) : ℂ :=
  star y ⬝ᵥ ((μ : ℂ) • y + I • (A.map ofReal *ᵥ y))

def Mode (D A : Matrix ι ι ℝ) (μ : ℝ) (y : ι → ℂ) : Prop :=
  D.map ofReal *ᵥ y = (μ:ℂ)^2 • y + (2*I*μ) • (A.map ofReal *ᵥ y)

lemma re_mv (B : Matrix ι ι ℝ) (y : ι → ℂ) (i : ι) :
    ((B.map ofReal *ᵥ y) i).re = (B *ᵥ R y) i := by
  simp [mulVec,dotProduct,R]
lemma im_mv (B : Matrix ι ι ℝ) (y : ι → ℂ) (i : ι) :
    ((B.map ofReal *ᵥ y) i).im = (B *ᵥ J y) i := by
  simp [mulVec,dotProduct,J]

theorem split {y : ι → ℂ} (h : Mode D A μ y) : Eigen D A μ (R y) (J y) := by
  constructor <;> funext i
  · have e := congrArg Complex.re (congrFun h i)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_re,mul_re,mul_im,
      I_re,I_im,ofReal_re,ofReal_im,sq,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,re_mv,im_mv] at e
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    change _ = μ^2 * (y i).re - _
    linarith
  · have e := congrArg Complex.im (congrFun h i)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_im,mul_re,mul_im,
      I_re,I_im,ofReal_re,ofReal_im,sq,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,re_mv,im_mv] at e
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change _ = μ^2 * (y i).im + _
    linarith

lemma row_complex (x y : ι → ℂ) :
    star x ⬝ᵥ y = ↑(R x ⬝ᵥ R y + J x ⬝ᵥ J y) + I * ↑(R x ⬝ᵥ J y - J x ⬝ᵥ R y) := by
  apply Complex.ext <;> simp [R,J,dotProduct,mul_re,mul_im,Finset.sum_add_distrib,
    sub_eq_add_neg]

theorem form_signed (ha : Aᵀ = -A) (y : ι → ℂ) :
    form μ A y = ↑(signed μ A (R y) (J y)) := by
  rw [form,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    row_complex,row_complex,show R (A.map ofReal *ᵥ y) = A *ᵥ R y by funext i; exact re_mv _ _ _,
    show J (A.map ofReal *ᵥ y) = A *ᵥ J y by funext i; exact im_mv _ _ _,
    skew_zero ha,skew_zero ha,skew_pair ha (J y) (R y),dotProduct_comm (J y) (R y)]
  unfold signed
  push_cast
  linear_combination 2 * ↑(R y ⬝ᵥ A *ᵥ J y) * I_sq

theorem form_energy (ha : Aᵀ = -A) (hd : Dᵀ = D) {y : ι → ℂ} (h : Mode D A μ y) :
    (2*μ:ℂ)*form μ A y = star y ⬝ᵥ (D.map ofReal *ᵥ y + (μ:ℂ)^2 • y) := by
  have hsym : R y ⬝ᵥ D *ᵥ J y = J y ⬝ᵥ D *ᵥ R y := by
    rw [dotProduct_mulVec,← mulVec_transpose,hd,dotProduct_comm]
  rw [form_signed ha,dotProduct_add,dotProduct_smul,smul_eq_mul,row_complex,row_complex,
    show R (D.map ofReal *ᵥ y) = D *ᵥ R y by funext i; exact re_mv _ _ _,
    show J (D.map ofReal *ᵥ y) = D *ᵥ J y by funext i; exact im_mv _ _ _,
    hsym,sub_self,dotProduct_comm (J y) (R y),sub_self]
  have H := congrArg Complex.ofReal (energy_form ha (split h))
  push_cast at H ⊢
  linear_combination H

theorem physical (ha : Aᵀ = -A) (hd : D.PosDef) (hμ : 0 < μ)
    {y : ι → ℂ} (h : Mode D A μ y) (hn : form μ A y = 1 ∨ form μ A y = -1)
    (v : ι → ℝ) (hv : v ⬝ᵥ v = 1) :
    form μ A y = 1 ∧ ‖(fun i => (v i:ℂ)) ⬝ᵥ y‖^2 ≤ 1/μ := by
  rw [form_signed ha] at hn ⊢
  have hsign : signed μ A (R y) (J y) = 1 ∨ signed μ A (R y) (J y) = -1 := by
    rcases hn with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  refine ⟨by rw [norm_sign ha hd hμ (split h) hsign]; simp,?_⟩
  rw [Complex.sq_norm,Complex.normSq_apply]
  simpa [dotProduct,R,J,sq] using
    real_probe ha hd hμ (split h) hsign v hv

end Nilpotent.Response
