import Nilpotent.Endpoint
import Nilpotent.Hamiltonian

/-!
# The real Euler principle and the complex canonical flow

At H=k=1 the input M of the canonical flow is the completed mass minus
9/4. The two real coordinates of the canonical system are a^(3/2) Φ
and its covariant derivative. All Fourier amplitudes have a real time
coordinate. Complex initial data correspond to two real solutions.
-/
noncomputable section
namespace Nilpotent.General
open Matrix Complex Action
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Vec" => ι → ℝ
local notation "Mat" => Matrix ι ι ℝ
abbrev Phase (ι : Type*) := (ι → ℝ) × (ι → ℝ)
variable {A M G : Matrix ι ι ℝ} {t : ℝ} {x v : ℝ → ι → ℝ} {Y : ℝ → Phase ι}

def potential (M G : Mat) (t : ℝ) :=
  M + (9/4:ℝ) • (1:Mat) + Real.exp (-2*t) • G

def factor (t : ℝ) := Real.exp (3/2*t)
def backFactor (t : ℝ) := Real.exp (-3/2*t)
def canonicalState (A : Mat) (x v : ℝ → Vec) (t : ℝ) : Phase ι :=
  (factor t • x t, factor t • (Dt (fun _ => A) x v t + (3/2:ℝ) • x t))
def physicalField (Y : ℝ → Phase ι) (t : ℝ) := backFactor t • (Y t).1
def physicalVelocity (A : Mat) (Y : ℝ → Phase ι) (t : ℝ) :=
  backFactor t • ((Y t).2 - A *ᵥ (Y t).1 - (3/2:ℝ) • (Y t).1)
def realRhs (A M G : Mat) (t : ℝ) (X : Phase ι) : Phase ι :=
  (X.2 - A *ᵥ X.1, -(A *ᵥ X.2) - (M + Real.exp (-2*t) • G) *ᵥ X.1)

private theorem df (t : ℝ) : HasDerivAt factor (3/2 * factor t) t := by
  apply ((hasDerivAt_id' t).const_mul (3/2:ℝ)).exp.congr_deriv
  simp [factor,mul_comm]

private theorem db (t : ℝ) : HasDerivAt backFactor (-3/2 * backFactor t) t := by
  apply ((hasDerivAt_id' t).const_mul (-3/2:ℝ)).exp.congr_deriv
  simp [backFactor,mul_comm]

theorem factor_id (t : ℝ) : factor t * backFactor t = 1 := by
  rw [factor,backFactor,← Real.exp_add,show 3/2*t + -3/2*t = 0 by ring,Real.exp_zero]

theorem volume_id (t : ℝ) : volume 1 t * backFactor t = factor t := by
  rw [volume,backFactor,← Real.exp_add,factor];congr 1;ring

omit [Fintype ι] in
private theorem symmetric_potential (hm : Mᵀ = M) (hg : Gᵀ = G) (t : ℝ) :
    (potential M G t)ᵀ = potential M G t := by simp [potential,hm,hg]

omit [DecidableEq ι] in
theorem undo (A : Mat) (x v : ℝ → Vec) :
    physicalField (canonicalState A x v) = x ∧
    physicalVelocity A (canonicalState A x v) = v := by
  constructor <;> funext t
  · rw [physicalField,canonicalState,smul_smul,mul_comm,factor_id,one_smul]
  simp only [physicalVelocity,canonicalState,Dt,mulVec_smul,smul_sub,smul_add,smul_smul,
    show backFactor t * factor t = 1 by rw [mul_comm,factor_id],one_smul]
  module

omit [DecidableEq ι] in
theorem redo (A : Mat) (Y : ℝ → Phase ι) :
    canonicalState A (physicalField Y) (physicalVelocity A Y) = Y := by
  funext t
  apply Prod.ext
  · rw [canonicalState,physicalField,smul_smul,factor_id,one_smul]
  simp only [canonicalState,Dt,physicalField,physicalVelocity,mulVec_smul,smul_add,
    smul_sub,smul_smul,factor_id,one_smul]
  module

theorem rescaled (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)
    (h : EL (volume 1) (fun _ => A) (potential M G) x v t) :
    HasDerivAt (canonicalState A x v)
      (realRhs A M G t (canonicalState A x v t)) t := by
  have hD := eom (dvol 1 t) (Real.exp_pos _) ha (symmetric_potential hm hg) h
  apply (((df t).fun_smul h.1).prodMk ((df t).fun_smul
    (hD.fun_add (h.1.const_smul (3/2:ℝ))))).congr_deriv
  apply Prod.ext <;>
    simp only [realRhs,canonicalState,Dt,potential,mulVec_add,mulVec_smul,
      add_mulVec,smul_mulVec,one_mulVec,Pi.smul_apply] <;> module

omit [DecidableEq ι] in
private theorem inverse_motion {u : ℝ → ℝ} {G M : ℝ → Matrix ι ι ℝ}
    (hm : ∀ s, (M s)ᵀ = M s) (hx : HasDerivAt x (v t) t)
    (hp : HasDerivAt (momentum u G x v)
      ((G t)ᵀ *ᵥ momentum u G x v t - u t • M t *ᵥ x t) t) :
    EL u G M x v t := by
  refine ⟨hx,fun y => ?_⟩
  have h1 (s : ℝ) : deriv (fun z : ℝ => bulk (u s) (G s) (M s) (x s) (v s + z • y)) 0 =
      momentum u G x v s ⬝ᵥ y := by
    simpa [momentum] using (variation (u s) (G s) (M s) (hm s) (x s) (v s) 0 y).deriv
  have h2 : deriv (fun z : ℝ => bulk (u t) (G t) (M t) (x t + z • y) (v t)) 0 =
      ((G t)ᵀ *ᵥ momentum u G x v t - u t • M t *ᵥ x t) ⬝ᵥ y := by
    simpa [momentum] using (variation (u t) (G t) (M t) (hm t) (x t) (v t) y 0).deriv
  simp_rw [h1,h2]
  simpa only [dotProduct_zero,add_zero] using dDot hp (hasDerivAt_const t y)

omit [DecidableEq ι] in
theorem physical_momentum (A : Mat) (Y : ℝ → Phase ι) (t : ℝ) :
    momentum (volume 1) (fun _ => A) (physicalField Y) (physicalVelocity A Y) t =
      factor t • ((Y t).2 - (3/2:ℝ) • (Y t).1) := by
  rw [momentum,mom,physicalField,physicalVelocity,mulVec_smul,← smul_add,smul_smul,volume_id]
  module

theorem unscaled (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)
    (h : HasDerivAt Y (realRhs A M G t (Y t)) t) :
    EL (volume 1) (fun _ => A) (potential M G) (physicalField Y) (physicalVelocity A Y) t := by
  have h₁ : HasDerivAt (fun s => (Y s).1) (realRhs A M G t (Y t)).1 t :=
    (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t h
  have h₂ : HasDerivAt (fun s => (Y s).2) (realRhs A M G t (Y t)).2 t :=
    (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t h
  apply inverse_motion (symmetric_potential hm hg)
  · apply ((db t).fun_smul h₁).congr_deriv
    simp only [physicalVelocity,realRhs]
    module
  rw [funext (physical_momentum A Y)]
  apply ((df t).fun_smul (h₂.fun_sub (h₁.const_smul (3/2:ℝ)))).congr_deriv
  rw [ha,physicalField,mulVec_smul (potential M G t),smul_smul (volume 1 t),volume_id]
  simp only [realRhs,potential,add_mulVec,smul_mulVec,one_mulVec,neg_mulVec,
    mulVec_sub,mulVec_smul,Pi.smul_apply]
  module

theorem principle (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G) :
    EL (volume 1) (fun _ => A) (potential M G) x v t ↔
      HasDerivAt (canonicalState A x v)
        (realRhs A M G t (canonicalState A x v t)) t := by
  refine ⟨rescaled ha hm hg, fun h => ?_⟩
  simpa only [(undo A x v).1,(undo A x v).2] using unscaled ha hm hg h

def part (P : ℂ →L[ℝ] ℝ) (y : V ι) : Phase ι := (fun i => P (y.1 i),fun i => P (y.2 i))
def embed (y : Phase ι) : V ι := (fun i => ↑(y.1 i),fun i => ↑(y.2 i))

omit [DecidableEq ι] in
private theorem part_mv (P : ℂ →L[ℝ] ℝ) (B : Mat) (y : ι → ℂ) (i : ι) :
    P ((B.map ofReal *ᵥ y) i) = (B *ᵥ fun j => P (y j)) i := by
  simp only [mulVec,dotProduct,Matrix.map_apply,map_sum,← Complex.real_smul,map_smul,
    smul_eq_mul]

omit [DecidableEq ι] in
private theorem part_rhs (P : ℂ →L[ℝ] ℝ) (y : V ι) (t : ℝ) :
    part P (rhs A M G t y) = realRhs A M G t (part P y) := by
  have h : exp (-2*↑t) = ↑(Real.exp (-2*t)) := by rw [ofReal_exp];push_cast;rfl
  apply Prod.ext <;> funext i <;>
    simp only [rhs,realRhs,part,add_mulVec,smul_mulVec,Pi.add_apply,
      Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,map_sub,map_neg,map_add,part_mv,h,
      smul_eq_mul,← Complex.real_smul,map_smul]

omit [DecidableEq ι] in
private theorem embed_rhs (y : Phase ι) (t : ℝ) :
    embed (realRhs A M G t y) = rhs A M G t (embed y) := by
  apply Prod.ext <;> funext i <;> simp [embed,realRhs,rhs,add_mulVec,mulVec,dotProduct,ofReal_exp]

omit [DecidableEq ι] in
private theorem embed_deriv (h : HasDerivAt Y (realRhs A M G t (Y t)) t) :
    HasDerivAt (fun s => embed (Y s)) (rhs A M G t (embed (Y t))) t := by
  rw [← embed_rhs]
  have h₁ : HasDerivAt (fun s => (Y s).1) (realRhs A M G t (Y t)).1 t :=
    (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t h
  have h₂ : HasDerivAt (fun s => (Y s).2) (realRhs A M G t (Y t)).2 t :=
    (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t h
  exact (hasDerivAt_pi.mpr (fun i => (hasDerivAt_pi.mp h₁ i).ofReal_comp)).prodMk
    (hasDerivAt_pi.mpr (fun i => (hasDerivAt_pi.mp h₂ i).ofReal_comp))

namespace Flow
variable (f : Flow A M G)
omit [DecidableEq ι] in
theorem real_time (y : V ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f.Y s y) (rhs A M G t (f.Y t y)) t := by
  have h := (f.ode (t:ℂ) y).scomp t (hasDerivAt_id' (t:ℂ)).comp_ofReal
  rw [one_smul] at h
  exact h

def projected (P : ℂ →L[ℝ] ℝ) (y : V ι) (t : ℝ) := part P (f.Y t y)

omit [DecidableEq ι] in
private theorem projected_deriv (P : ℂ →L[ℝ] ℝ) (y : V ι) (t : ℝ) :
    HasDerivAt (f.projected P y) (realRhs A M G t (f.projected P y t)) t := by
  rw [projected,← part_rhs]
  have h := f.real_time y t
  have h₁ : HasDerivAt (fun s : ℝ => (f.Y s y).1) (rhs A M G t (f.Y t y)).1 t :=
    (ContinuousLinearMap.fst ℝ (ι → ℂ) (ι → ℂ)).hasFDerivAt.comp_hasDerivAt t h
  have h₂ : HasDerivAt (fun s : ℝ => (f.Y s y).2) (rhs A M G t (f.Y t y)).2 t :=
    (ContinuousLinearMap.snd ℝ (ι → ℂ) (ι → ℂ)).hasFDerivAt.comp_hasDerivAt t h
  exact (hasDerivAt_pi.mpr (fun i => P.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mp h₁ i))).prodMk (hasDerivAt_pi.mpr (fun i =>
    P.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp h₂ i)))

variable (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)
include ha hm hg

/-- Specializing P to reCLM and imCLM yields both real Euler solutions. -/
theorem physical_el (P : ℂ →L[ℝ] ℝ) (y : V ι) (t : ℝ) :
    EL (volume 1) (fun _ => A) (potential M G) (physicalField (f.projected P y))
      (physicalVelocity A (f.projected P y)) t :=
  unscaled ha hm hg (f.projected_deriv P y t)

omit [DecidableEq ι] in
theorem real_unique {F : ℝ → V ι} (h : ∀ t : ℝ, HasDerivAt F (rhs A M G t (F t)) t) (t : ℝ) :
    F t = f.Y t (F 0) := by
  apply sub_eq_zero.mp
  apply W_nondegenerate
  intro w
  obtain ⟨y,rfl⟩ := (f.bijective ha hm hg t).surjective w
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => W (f.Y r y) (F r)) 0 s :=
    (dW (f.real_time y s) (h s)).congr_deriv (symplectic_rhs ha hm hg s _ _)
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [ofReal_zero,f.initial,LinearMap.id_apply] at hc
  rw [W_swap,← show ⇑(form (f.Y t y)) = W (f.Y t y) from rfl,map_sub,
    neg_eq_zero,sub_eq_zero]
  exact hc.trans (f.preserve ha hm hg t y (F 0)).symm

/-- Every real Euler solution belongs to the complex flow with the
initial state computed from the field and its velocity. -/
theorem represents (h : ∀ t, EL (volume 1) (fun _ => A) (potential M G) x v t) (t : ℝ) :
    embed (canonicalState A x v t) = f.Y t (embed (canonicalState A x v 0)) :=
  f.real_unique ha hm hg (fun s => embed_deriv (rescaled ha hm hg (h s))) t

end Flow
end Nilpotent.General
