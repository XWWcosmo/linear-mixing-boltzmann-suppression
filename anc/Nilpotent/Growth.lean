import Nilpotent.Kernel
import Nilpotent.LegendreODE

noncomputable section
namespace Nilpotent.Legendre
open Real Filter
open Complex (I)
open scoped Topology

lemma Ksmall {w : ℝ → ℝ} (hw : Regular w) (n : ℕ) (b : Bool) (ρ : ℝ) :
    Tendsto (fun y => mul ρ y * ↑(K (side b) w n y)) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (K_decay hw n b)
  rw [Complex.ofReal_zero] at h
  have g := h.zero_mul_isBoundedUnder_le (g:=boost (-ρ))
    (isBoundedUnder_of_eventually_le (a:=1) (.of_forall fun _ => (boost_norm _ _).le))
  apply g.congr
  intro y; simp [mul]; ring

namespace Sol
variable {q ρ : ℝ} (f : Sol q ρ) {l : ℂ}


def grow (ρ : ℝ) (A B : ℝ → ℝ) (y : ℝ) := mul ρ y * (↑(A y)+I*B y)

theorem growth (hq : 0 < q) (hρ : 0 < ρ) (hl : Tendsto f.out atTop (𝓝 l)) :
    Tendsto (grow ρ f.A f.B) atTop (𝓝 (goal ρ l/(2*ρ))) ∧
    Tendsto (grow ρ f.Ap f.Bp) atTop (𝓝 (goal ρ l/(2*ρ))) := by
  obtain ⟨hw,hv⟩ := f.regular hq hρ
  have hn := Complex.ofReal_ne_zero.mpr hρ.ne'
  constructor
  · have h := ((combo_limit f hw hv hl true false 0).add
      ((Ksmall hw 0 false ρ).const_mul (q:ℂ))).div_const (ρ:ℂ)
    rw [mul_zero,add_zero,div_div] at h
    apply h.congr
    intro y
    simp only [side,grow,A,B,Bool.false_eq_true,ite_false,ite_true]
    push_cast
    field_simp
    ring
  · have h := ((((combo_limit f hw hv hl false true 1).add
      ((Ksmall hw 1 true ρ).const_mul (q:ℂ))).add
      (Ksmall hv 0 true ρ)).add ((Ksmall hw 0 false ρ).const_mul (I*ρ))).div_const (ρ:ℂ)
    simp only [mul_zero,add_zero,div_div] at h
    apply h.congr
    intro y
    simp only [side,grow,Ap,Bp,Bool.false_eq_true,ite_false,ite_true]
    push_cast
    field_simp
    ring

lemma grow_bound (ρ : ℝ) (A B : ℝ → ℝ) (y : ℝ) :
    ‖mul ρ y * ↑(A y)‖ ≤ ‖grow ρ A B y‖ ∧ ‖mul ρ y * ↑(B y)‖ ≤ ‖grow ρ A B y‖ := by
  unfold grow
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,norm_eq_abs,norm_eq_abs]
  have a := Complex.abs_re_le_norm ((A y:ℂ)+I*B y)
  have b := Complex.abs_im_le_norm ((A y:ℂ)+I*B y)
  simp only [Complex.add_re,Complex.add_im,Complex.I_mul_re,Complex.I_mul_im,
      Complex.ofReal_im,Complex.ofReal_re,neg_zero,add_zero,zero_add] at a b
  exact ⟨mul_le_mul_of_nonneg_left a (norm_nonneg _), mul_le_mul_of_nonneg_left b (norm_nonneg _)⟩
end Sol
end Nilpotent.Legendre
