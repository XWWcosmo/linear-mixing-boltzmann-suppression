import Nilpotent.AppBRay
import Nilpotent.VolterraReal
import Nilpotent.AppB

/-! Identify the ray solution with the physical BD column. H=1. M in
General.Flow is the completed matrix shifted by -9/4. The potential of
the ray equation uses M + (1/4)1 instead. The sqrt(2) converts the
commutator-normalised column to the dimensionless u of the paper. -/
noncomputable section
namespace Nilpotent.AppB
open Matrix Complex General Channels Volterra Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A M : Matrix ι ι ℝ}
   (f : Flow A M 1) (x : V ι) (L : Matrix ι ι ℂ) (a : ι → ℝ)

def turnMass (M : Matrix ι ι ℝ) := M + (1/4:ℝ) • (1 : Matrix ι ι ℝ)
def factor (a : ι → ℝ) (z : ℂ) (i : ι) :=
  (Real.sqrt 2:ℂ) * exp (-I*z - I*a i*log z)
def strip (L : Matrix ι ι ℂ) (a : ι → ℝ) (z : ℂ) (v : ι → ℂ) :=
  fun i => factor a z i * (L *ᵥ v) i
def w (z : ℂ) := strip L a z (f.q x z)
def w' (z : ℂ) := strip L a z (f.r x z) - I • w f x L a z

variable {L a}

theorem strip_rot (L : Matrix ι ι ℂ) (a : ι → ℝ) (z : ℂ) (v : ι → ℂ) :
    strip L a z v = (↑(Real.sqrt 2) * exp (-I*z)) • rot (-a) z (L *ᵥ v) := by
  funext i
  simp [strip,factor,rot_apply,sub_eq_add_neg,exp_add,mul_assoc]

theorem strip_mass (hl : Lᴴ * L = 1) (M : Matrix ι ι ℝ) (a : ι → ℝ)
    (z : ℂ) (v : ι → ℂ) :
    Volterra.potential a (massOp L (turnMass M)) z (strip L a z v) =
    (z⁻¹)^2 • strip L a z (M.map ofReal *ᵥ v + (1/4:ℂ) • v) := by
  have inv : ∀ q, rot a z (rot (-a) z q) = q := by
    intro q; simpa using Volterra.inverse (-a) z q
  have hM : (turnMass M).map ofReal = M.map ofReal + (1/4:ℂ) • (1:Matrix ι ι ℂ) := by
    ext i j
    by_cases h : i=j <;> simp [turnMass,h]
  have he : massOp L (turnMass M) (L *ᵥ v) =
      L *ᵥ (M.map ofReal *ᵥ v + (1/4:ℂ) • v) := by
    change (L * (turnMass M).map ofReal * Lᴴ) *ᵥ (L *ᵥ v) = _
    rw [hM,← mulVec_mulVec,mulVec_mulVec v Lᴴ L,hl,one_mulVec,
      ←mulVec_mulVec,add_mulVec,smul_mulVec,one_mulVec]
  simp only [Volterra.potential,strip_rot,smul_apply,
    ContinuousLinearMap.comp_apply,map_smul,inv,he,inv_pow]
  exact smul_comm _ _ _

theorem strip_deriv (ha : L * A.map ofReal = Normal.D a * L)
    {g : ℂ → ι → ℂ} {v : ι → ℂ} {z : ℂ} (hz : z ∈ slitPlane)
    (hg : HasDerivAt g (v + z⁻¹ • (A.map ofReal *ᵥ g z)) z) :
    HasDerivAt (fun t => strip L a t (g t))
      (strip L a z v - I • strip L a z (g z)) z := by
  have hq := (Normal.op L).hasFDerivAt.comp_hasDerivAt z hg
  have h (i) : HasDerivAt (fun t => (L *ᵥ g t) i)
      ((L *ᵥ v) i + z⁻¹ * (I*a i * (L *ᵥ g z) i)) z := by
    have e := hasDerivAt_pi.mp hq i
    apply e.congr_deriv
    simp only [Normal.op_apply,mulVec_add,mulVec_smul,mulVec_mulVec,ha,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [←mulVec_mulVec,Normal.D,mulVec_diagonal]
  apply hasDerivAt_pi.mpr
  intro i
  have d := (((((hasDerivAt_id' z).const_mul (-I)).sub
    ((hasDerivAt_log hz).const_mul (I*a i))).cexp).const_mul (↑(Real.sqrt 2):ℂ))
  apply (d.mul (h i)).congr_deriv
  simp only [strip, factor, Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem factored_ode (ha : L * A.map ofReal = Normal.D a * L)
    (hl : Lᴴ * L = 1) {z : ℂ} (hz : z ∈ slitPlane) (hz' : -I*z ∈ slitPlane) :
    HasDerivAt (w f x L a) (w' f x L a z) z ∧
    HasDerivAt (w' f x L a) ((-2*I) • w' f x L a z -
      Volterra.potential a (massOp L (turnMass M)) z (w f x L a z)) z := by
  have dq := strip_deriv ha hz (f.dq x hz')
  refine ⟨dq,?_⟩
  have h1 : (1:Matrix ι ι ℝ).map ofReal = 1 := Matrix.map_one _ ofReal_zero ofReal_one
  have dr := f.dr x hz'
  rw [h1,one_mulVec,add_sub_right_comm] at dr
  have h := strip_deriv ha hz dr
  apply (h.sub (dq.const_smul I)).congr_deriv
  rw [w,strip_mass hl]
  funext j
  simp only [w',w,strip,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mulVec_neg,
    mulVec_sub,mulVec_smul,Pi.neg_apply]
  linear_combination -factor a z j * (L *ᵥ f.q x z) j * I_sq

end Nilpotent.AppB
