import Nilpotent.Oscillator
import Nilpotent.ShortWave

/-! The conformal frequency equations on actual solutions in a real
speed basis. H = k = 1 and z = -η. -/
noncomputable section
namespace Nilpotent.Oscillator
open Matrix Complex General
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A M : Matrix ι ι ℝ}
  {d : ι → ℝ} (f : Flow A M (diagonal fun i => d i ^ 2)) (x : V ι)

def q (i : ι) (t : ℝ) := f.q x (↑(-t)) i
def p (i : ι) (t : ℝ) := -f.r x (↑(-t)) i
def U (A : Matrix ι ι ℝ) (t : ℝ) := (↑(-t):ℂ)⁻¹ • A.map ofReal
def pot (M : Matrix ι ι ℝ) (t : ℝ) :=
  ((↑(-t):ℂ)⁻¹)^2 • (M.map ofReal + (1/4:ℂ) • (1:Matrix ι ι ℂ))

theorem physical {t : ℝ} (ht : t < 0) (hd : ∀ i, 0 < d i) (i : ι) :
    HasDerivAt (positive (d i) (q f x i) (p f x i))
      (-(∑ j, kernel (U A t i j) (pot M t i j) (d i) (d j) 1 *
        rot (d i-d j) t * positive (d j) (q f x j) (p f x j) t) -
       ∑ j, kernel (U A t i j) (pot M t i j) (d i) (d j) (-1) *
        rot (d i+d j) t * negative (d j) (q f x j) (p f x j) t) t := by
  have hz : -I * ↑(-t) ∈ slitPlane := by
    simpa [Incoming.point] using Incoming.slit (x:=-t) (y:=0) (.inr (neg_ne_zero.mpr ht.ne))
  apply evolution hd
  · intro j
    apply ((hasDerivAt_pi.mp (f.dq x hz) j).comp_ofReal.scomp t (hasDerivAt_id' t).neg).congr_deriv
    simp only [q,p,U,Pi.smul_apply,Pi.add_apply,real_smul,ofReal_neg,ofReal_one,
      smul_eq_mul,Matrix.smul_apply,mulVec,dotProduct,mul_assoc,← Finset.mul_sum]
    ring
  intro j
  apply ((hasDerivAt_pi.mp (f.dr x hz) j).comp_ofReal.scomp t (hasDerivAt_id' t).neg).neg.congr_deriv
  have e : (diagonal fun i => d i ^ 2).map ofReal = diagonal fun i => (d i:ℂ)^2 := by
    ext i k;by_cases a : i=k <;> simp [a]
  simp only [e,q,p,U,pot,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,real_smul,
    ofReal_neg,ofReal_one,smul_eq_mul,Matrix.smul_apply,Matrix.add_apply,
    Finset.sum_add_distrib,add_mul,mul_neg,Finset.sum_neg_distrib,mulVec,dotProduct,mul_assoc,
    ← Finset.mul_sum]
  simp [Matrix.one_apply,diagonal_apply,ite_mul]
  ring
end Nilpotent.Oscillator
