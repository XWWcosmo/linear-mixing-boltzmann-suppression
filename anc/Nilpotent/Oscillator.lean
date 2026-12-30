import Nilpotent.Action
import Nilpotent.SecondOrder

/-! # The conformal oscillators in §2.2
Complexified Hamilton equations. The two signs represent the two
independent frequency components of each column, not a reality constraint.
The quantity U is aA, and ω is k times the sound speed.
-/
noncomputable section
namespace Nilpotent.Oscillator
open Matrix Complex
open scoped Real
variable {ι : Type*} [Fintype ι]

def H (U V : Matrix ι ι ℂ) (ω : ι → ℝ) (q p : ι → ℂ) :=
  (p ⬝ᵥ p + ∑ i, (ω i:ℂ)^2*q i^2)/2 - p ⬝ᵥ U *ᵥ q + q ⬝ᵥ V *ᵥ q/2

def b (w : ℝ) (q p : ℂ) := ((w:ℂ)*q+I*p)/↑(√(2*w))
def rot (w t : ℝ) := exp (I*w*t)
def kernel (u v : ℂ) (w z : ℝ) (σ : ℂ) :=
  (u*((w:ℂ)+σ*z)+I*v)/(↑(√(2*w))*↑(√(2*z)))

theorem split (u v q p : ℂ) {w z : ℝ} (hw : 0<w) (hz : 0<z) :
    ((w:ℂ)*(u*q)+I*(u*p+v*q))/↑(√(2*w)) =
      kernel u v w z 1 * b z q p + kernel u v w z (-1) * b z q (-p) := by
  have h : (↑(√(2*z)):ℂ)^2 = 2*z := by rw [← ofReal_pow,Real.sq_sqrt (by positivity)];push_cast;rfl
  have h1 : (↑(√(2*w)):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h2 : (↑(√(2*z)):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  unfold kernel b
  field_simp
  rw [h]
  ring

def positive (w : ℝ) (q p : ℝ → ℂ) (t : ℝ) := rot w t * b w (q t) (p t)
def negative (w : ℝ) (q p : ℝ → ℂ) (t : ℝ) := exp (-I*w*t) * b w (q t) (-p t)

theorem evolution {U V : Matrix ι ι ℂ} {ω : ι → ℝ} (hw : ∀ i, 0 < ω i)
    {q p : ι → ℝ → ℂ} {t : ℝ}
    (hq : ∀ i, HasDerivAt (q i) (p i t - ∑ j, U i j * q j t) t)
    (hp : ∀ i, HasDerivAt (p i) (-(ω i:ℂ)^2*q i t -
      ∑ j, (U i j * p j t + V i j * q j t)) t) (i : ι) :
    HasDerivAt (positive (ω i) (q i) (p i))
      (-(∑ j, kernel (U i j) (V i j) (ω i) (ω j) 1 *
        rot (ω i-ω j) t * positive (ω j) (q j) (p j) t) -
       ∑ j, kernel (U i j) (V i j) (ω i) (ω j) (-1) *
        rot (ω i+ω j) t * negative (ω j) (q j) (p j) t) t := by
  have hd := (((hasDerivAt_id' (t:ℂ)).const_mul (I*ω i)).cexp).comp_ofReal
  apply (hd.mul ((((hq i).const_mul (ω i:ℂ)).add ((hp i).const_mul I)).div_const
    (↑(√(2*ω i)):ℂ))).congr_deriv
  have h (j) : kernel (U i j) (V i j) (ω i) (ω j) 1 *
        rot (ω i-ω j) t * positive (ω j) (q j) (p j) t +
        kernel (U i j) (V i j) (ω i) (ω j) (-1) *
        rot (ω i+ω j) t * negative (ω j) (q j) (p j) t =
        rot (ω i) t * (((ω i:ℂ)*(U i j*q j t)+I*(U i j*p j t+V i j*q j t))/↑(√(2*ω i))) := by
    rw [split _ _ _ _ (hw i) (hw j),positive,negative]
    have a : rot (ω i-ω j) t * rot (ω j) t = rot (ω i) t := by
      unfold rot;rw [← exp_add];congr 1;push_cast;ring
    have c : rot (ω i+ω j) t * exp (-I*ω j*t) = rot (ω i) t := by
      unfold rot;rw [← exp_add];congr 1;push_cast;ring
    rw [mul_assoc,mul_assoc (kernel _ _ _ _ (-1)),← mul_assoc (rot ..),
      ← mul_assoc (rot (ω i+ω j) t),a,c]
    ring
  rw [← neg_add',← Finset.sum_add_distrib]
  simp_rw [h]
  conv => rhs; rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  simp only [Pi.add_apply,rot,mul_one]
  ring_nf; simp [I_sq]

theorem pair_zero (u : ℂ) {w z : ℝ} (hw : 0<w) (hz : 0<z) :
    kernel u 0 w z (-1) = 0 ↔ u = 0 ∨ w = z := by
  have h1 : (↑(√(2*w)):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have h2 : (↑(√(2*z)):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [kernel,div_eq_zero_iff,mul_zero,add_zero,neg_one_mul,← sub_eq_add_neg,
    mul_eq_zero,sub_eq_zero,ofReal_inj]
  simp only [mul_ne_zero h1 h2,or_false]
end Nilpotent.Oscillator
