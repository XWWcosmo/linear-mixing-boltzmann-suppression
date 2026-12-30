import Nilpotent.Bound
import Nilpotent.Projection
import Mathlib.Algebra.Order.Star.Real

/-! # A coupled two-field realization with unequal speeds
In H = k = 1 units the bare entropy mass squared is 9/4, the mixing is
1, and the two sound speeds are 7/10 and 11/10. The example checks the
hypotheses of the finite-channel construction on concrete real matrices.
-/
noncomputable section
namespace Nilpotent.Example
open Complex Matrix General Channels
open scoped ComplexConjugate

def A : Matrix (Fin 2) (Fin 2) ℝ := !![0,1/2; -1/2,0]
def M : Matrix (Fin 2) (Fin 2) ℝ := !![-2,3/2; 3/2,1/4]
def G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(7/10)^2,(11/10)^2]
def s : Fin 4 → ℂ := ![3/2,-3/2,I,-I]
def x : Fin 4 → V (Fin 2) :=
  ![(![1,0],![3/2,-1/2]),(![-3,4],![13/2,-9/2]),
    (![6+4*I,13],![5/2+6*I,-3+11*I]),(![6-4*I,13],![5/2-6*I,-3-11*I])]

theorem skew : Aᵀ = -A := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A]
theorem herm : Mᵀ = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M]
theorem positive : G.PosDef := by
  apply PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

set_option maxHeartbeats 650000 in
theorem eigen (j : Fin 4) : s j • x j = mainOp A M (x j) := by
  apply Prod.ext <;> funext i
  all_goals
    fin_cases j <;> fin_cases i <;> norm_num [s,x,mainOp,A,M,vecHead,vecTail,mulVec,dotProduct,Fin.sum_univ_two] <;>
      ring_nf
  all_goals norm_num [I_sq]; ring

theorem injective : Function.Injective s := by
  intro i j he
  have h := congrArg Complex.re he
  have k := congrArg Complex.im he
  fin_cases i <;> fin_cases j <;> norm_num [s,div_ofNat_re,div_ofNat_im] at *

theorem nonzero (j : Fin 4) : x j ≠ 0 := by
  intro e
  have h := congrArg (fun v : V (Fin 2) => (v.1 0).re) e
  fin_cases j <;> norm_num [x] at h

theorem li : LinearIndependent ℂ x :=
  Module.End.eigenvectors_linearIndependent' (mainOp A M).toLinearMap s injective x
    fun j => ⟨Module.End.mem_eigenspace_iff.mpr (eigen j).symm, nonzero j⟩

def basis : Module.Basis (Fin 4) ℂ (V (Fin 2)) :=
  Module.Basis.mk li (li.span_eq_top_of_card_eq_finrank
    (by norm_num [V,Module.finrank_prod,Module.finrank_pi])).ge

theorem spectral (j) : s j • basis j = mainOp A M (basis j) := by
  rw [basis,Module.Basis.mk_apply]
  exact eigen j

theorem separation (i j : Fin 4) (n : ℕ) : s i - 2*((n:ℂ)+1) ≠ s j := by
  intro e
  have h := congrArg Complex.re e
  have hn := Nat.cast_nonneg (α:=ℝ) n
  fin_cases i <;> fin_cases j <;> norm_num [s,div_ofNat_re] at h <;> try linarith
  cases n with
  | zero => norm_num at h
  | succ n => push_cast at h; linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem trial : ∃ v : Vacuum A M G, Nonempty (Result v 1 (x 0) (x 2)) := by
  have hs (j : Fin 4) (hj : j ≠ 0) : (s j).re < 3/2 := by
    fin_cases j <;> norm_num [s,div_ofNat_re] at *
  have h := multifield skew herm positive basis spectral separation 0 rfl hs 2
    one_pos (by simp [s]) (fun _ _ e e' => injective (e.trans e'.symm))
  simpa only [basis,Module.Basis.mk_apply] using h
end Nilpotent.Example
