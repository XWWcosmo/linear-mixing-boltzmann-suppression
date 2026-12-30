import Nilpotent.ShortWave
import Nilpotent.Normal
noncomputable section
namespace Nilpotent.Channels
open Complex Matrix General
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A M G : Matrix ι ι ℝ}

def idx : ι ⊕ ι → ι := Sum.elim id id
def signed (d : ι → ℝ) : ι ⊕ ι → ℝ := Sum.elim d (-d)
def component (d : ι → ℝ) (q r : ι → ℂ) (j : ι ⊕ ι) :=
  (q (idx j) + r (idx j)/(I*signed d j))/2
def B (d : ι → ℝ) (U : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.of fun j k => U (idx j) (idx k) * (1+(signed d k:ℂ)/signed d j)/2
def C (d : ι → ℝ) (N : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.of fun j k => -N (idx j) (idx k)/(2*I*signed d j)
def X (f : Flow A M G) (d : ι → ℝ) (L : Matrix ι ι ℂ) (z : ℂ) :
    V ι →ₗ[ℂ] (ι ⊕ ι → ℂ) where
  toFun x := component d (L *ᵥ f.q x z) (L *ᵥ f.r x z)
  map_add' := by
    intro x y; funext j
    simp [component,Flow.q,Flow.r,smul_add,add_sub_add_comm,mulVec_add,mulVec_sub,mulVec_smul]
    ring
  map_smul' := by
    intro a x; funext j
    simp [component,Flow.q,Flow.r,mulVec_sub,mulVec_smul]
    ring

end Nilpotent.Channels
