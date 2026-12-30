import Nilpotent.Current
import Nilpotent.Rescale
import Nilpotent.Multifield

/-! # The original action, canonical normalization, and vacuum columns -/
noncomputable section
namespace Nilpotent.Action
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Vec" => ι → ℝ
local notation "Mat" => Matrix ι ι ℝ

def rawEL (u : ℝ → ℝ) (B m : ℝ → Mat) (x v : ℝ → Vec) (t : ℝ) :=
  HasDerivAt x (v t) t ∧ ∀ y : Vec,
    HasDerivAt (fun s => deriv (fun z : ℝ => raw (u s) 1 (B s) (m s) (x s) (v s + z • y)) 0)
      (deriv (fun z : ℝ => raw (u t) 1 (B t) (m t) (x t + z • y) (v t)) 0) t

private theorem density (u : ℝ) (B D m : Mat) (H : ℝ) (x v : Vec) :
    raw u 1 B m x v = bulk u (A B) (completed m B D H) x v +
      u * (v ⬝ᵥ S B *ᵥ x) + u/2 * (x ⬝ᵥ (S D + (3*H) • S B) *ᵥ x) := by
  have hb : v ⬝ᵥ B *ᵥ x = v ⬝ᵥ S B *ᵥ x + v ⬝ᵥ A B *ᵥ x := by
    rw [← dotProduct_add,← add_mulVec,decomposition]
  simp only [raw,bulk,completed,mBulk,one_mulVec,dotProduct_add,add_dotProduct,add_mulVec,
    hb,← mulVec_mulVec,dotProduct_comm (A B *ᵥ x) v,flip (A B) x (A B *ᵥ x)]
  ring

private theorem shift_momentum (u : ℝ) (B D m : Mat) (hs : mᵀ = m) (H : ℝ) (x v y : Vec) :
    deriv (fun z : ℝ => raw u 1 B m x (v + z • y)) 0 =
      deriv (fun z : ℝ => bulk u (A B) (completed m B D H) x (v + z • y)) 0 +
      u * (y ⬝ᵥ S B *ᵥ x) := by
  have h : HasDerivAt (fun z : ℝ => v + z • y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add v
  have hh := variation u (A B) _ (completed_symmetric hs B D H) x v 0 y
  simp only [smul_zero, add_zero, dotProduct_zero] at hh
  simp_rw [density u B D m H]
  rw [hh.deriv]
  exact ((hh.fun_add ((dDot h (hasDerivAt_const (0:ℝ) (S B *ᵥ x))).const_mul u)).add_const
    (u/2 * (x ⬝ᵥ (S D + (3*H) • S B) *ᵥ x))).deriv.trans (by simp)

private theorem shift_force (u : ℝ) (B D m : Mat) (hs : mᵀ = m) (H : ℝ) (x v y : Vec) :
    deriv (fun z : ℝ => raw u 1 B m (x + z • y) v) 0 =
      deriv (fun z : ℝ => bulk u (A B) (completed m B D H) (x + z • y) v) 0 +
      (3*H*u * (y ⬝ᵥ S B *ᵥ x) + u * (y ⬝ᵥ (S D *ᵥ x + S B *ᵥ v))) := by
  have h : HasDerivAt (fun z : ℝ => x + z • y) y 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  have hh := variation u (A B) _ (completed_symmetric hs B D H) x v y 0
  simp only [smul_zero,add_zero,dotProduct_zero,zero_add] at hh
  have hd (P : Mat) : MD (fun _ => P) 0 0 := fun _ _ => hasDerivAt_const _ _
  have h₁ := (dDot (hasDerivAt_const (0:ℝ) v) (dMV (hd (S B)) h)).const_mul u
  have h₂ := (dDot h (dMV (hd (S D + (3*H) • S B)) h)).const_mul (u/2)
  simp_rw [density u B D m H]
  rw [hh.deriv,((hh.fun_add h₁).fun_add h₂).deriv]
  have hv (P : Mat) (w : Vec) : w ⬝ᵥ S P *ᵥ y = y ⬝ᵥ S P *ᵥ w := by
    rw [dotProduct_comm, flip, symmetric]
  simp only [zero_smul,add_zero,zero_dotProduct,zero_mulVec,zero_add,add_mulVec,
    dotProduct_add,smul_mulVec,dotProduct_smul,smul_eq_mul,hv]
  ring

/-- The time-dependent endpoint changes the canonical momentum and leaves
the solutions unchanged. The mass m may include any time-dependent gradient. -/
theorem raw_iff {u H : ℝ → ℝ} {B D m : ℝ → Mat} {x v : ℝ → Vec} {t : ℝ}
    (hu : HasDerivAt u (3*H t*u t) t) (hb : MD B (D t) t) (hs : ∀ s, (m s)ᵀ = m s) :
    rawEL u B m x v t ↔
      EL u (fun s => A (B s)) (fun s => completed (m s) (B s) (D s) (H s)) x v t := by
  apply and_congr_right
  intro hx
  apply forall_congr'
  intro y
  simp_rw [fun s => shift_momentum (u s) (B s) (D s) _ (hs s) (H s) (x s) (v s) y,
    shift_force (u t) (B t) (D t) _ (hs t) (H t) (x t) (v t) y]
  have h := hu.fun_mul (dDot (hasDerivAt_const t y) (dMV (dS hb) hx))
  simp only [zero_dotProduct,zero_add] at h
  constructor
  · intro h'
    simpa only [add_sub_cancel_right] using h'.fun_sub h
  exact fun h' => h'.fun_add h

end Nilpotent.Action

namespace Nilpotent.General
open Matrix Complex Action
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B m G : Matrix ι ι ℝ}
local notation "Vec" => ι → ℝ
local notation "Mat" => Matrix ι ι ℝ

def massShift (B m : Mat) := completed m B 0 1 - (9/4:ℝ) • (1:Mat)
def fullMass (m G : Mat) (t : ℝ) := m + Real.exp (-2*t) • G

theorem massShift_symm (B : Mat) (hm : mᵀ = m) :
    (massShift B m)ᵀ = massShift B m := by simp [massShift,completed_symmetric hm]

theorem original_iff (B : Mat) (hm : mᵀ = m) (hg : Gᵀ = G)
    (x v : ℝ → Vec) (t : ℝ) :
    rawEL (volume 1) (fun _ => B) (fullMass m G) x v t ↔
      EL (volume 1) (fun _ => A B) (potential (massShift B m) G) x v t := by
  have hs (s : ℝ) : (fullMass m G s)ᵀ = fullMass m G s := by simp [fullMass,hm,hg]
  have hd : MD (fun _ => B) 0 t := fun _ _ => hasDerivAt_const _ _
  have he : (fun s => completed (fullMass m G s) B 0 1) = potential (massShift B m) G := by
    funext s
    rw [potential,massShift,sub_add_cancel]
    unfold completed mBulk fullMass
    abel
  rw [raw_iff (H:=fun _ => 1) (D:=fun _ => 0) (dvol 1 t) hd hs,he]

omit [DecidableEq ι] in
theorem physical_pairing (A : Mat) (x v y w : ℝ → Vec) (t : ℝ) :
    W (embed (canonicalState A x v t)) (embed (canonicalState A y w t)) =
      ↑(x t ⬝ᵥ momentum (volume 1) (fun _ => A) y w t -
        momentum (volume 1) (fun _ => A) x v t ⬝ᵥ y t) := by
  have h (a b : Vec) : (fun i => (a i:ℂ)) ⬝ᵥ (fun i => (b i:ℂ)) = ↑(a ⬝ᵥ b) := by
    simp [dotProduct]
  have hv : volume 1 t = factor t ^2 := by
    rw [volume,factor,sq,← Real.exp_add];congr 1;ring
  rw [W,embed,embed,h,h,← ofReal_sub]
  congr 1
  simp only [canonicalState,Dt,momentum,mom,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    dotProduct_add,add_dotProduct,hv]
  ring

omit [DecidableEq ι] in
theorem physical_readout {A M : Mat} (f : Flow A M G) (P : ℂ →L[ℝ] ℝ)
    (y : V ι) (t : ℝ) (i : ι) :
    physicalField (f.projected P y) t i = P ((f.physical y t).1 i) := by
  have he : exp ((-3/2:ℂ)*t) = ↑(backFactor t) := by rw [backFactor,ofReal_exp];push_cast;rfl
  simp only [Flow.physical,physicalField,Flow.projected,part,he,Prod.smul_fst,
    Pi.smul_apply,smul_eq_mul,← Complex.real_smul,map_smul]

theorem original_vacuum (B : Mat) (hm : mᵀ = m) (hg : G.PosDef) :
    ∃ v : Channels.Vacuum (A B) (massShift B m) G,
      (∀ i, ∃! x, Channels.BD v.f v.d v.ν v.L v.U i x) ∧
      (∀ (i : ι) (P : ℂ →L[ℝ] ℝ) (t : ℝ), rawEL (volume 1) (fun _ => B) (fullMass m G)
        (physicalField (v.f.projected P (v.u i)))
        (physicalVelocity (A B) (v.f.projected P (v.u i))) t) ∧
      (∀ i j, W (v.u i) (v.u j) = 0) ∧
      ∀ i j, W (v.u i) (star (v.u j)) = if i=j then I else 0 := by
  have ht : Gᵀ = G := by simpa using hg.isHermitian.eq
  obtain ⟨v,S,h,a,b,_⟩ := Channels.selection (anti B) (massShift_symm B hm) hg
  exact ⟨v,h,fun i P t => (original_iff B hm ht _ _ _).mpr
    (v.f.physical_el (anti B) (massShift_symm B hm) ht P (v.u i) t),a,b⟩

end Nilpotent.General
