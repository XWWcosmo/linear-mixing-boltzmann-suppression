import Mathlib.Analysis.Calculus.Deriv.Inv
import Nilpotent.Stability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module

/-!
# Finite-mode quadratic action and the protected direction

`u` denotes the positive volume factor a³. In the local action `m` denotes the
full symmetric mass plus the physical gradient term p²G. In shift identities
it denotes just the homogeneous mass. Dot products in the action are bilinear.
-/
noncomputable section
namespace Nilpotent.Action
open Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι]
local notation "Mat" => Matrix ι ι ℝ
local notation "Vec" => ι → ℝ

theorem flip (A : Mat) (x y : Vec) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ Aᵀ *ᵥ y := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem skew (A : Mat) (hA : Aᵀ = -A) (x : Vec) : x ⬝ᵥ A *ᵥ x = 0 := by
  have h := flip A x x
  rw [hA, neg_mulVec, dotProduct_neg, dotProduct_comm] at h
  linarith

def raw (u : ℝ) (h B m : Mat) (x v : Vec) :=
  u/2 * (v ⬝ᵥ h *ᵥ v + 2 * (v ⬝ᵥ B *ᵥ x) - x ⬝ᵥ m *ᵥ x)

def bulk (u : ℝ) (A M : Mat) (x v : Vec) :=
  u/2 * ((v + A *ᵥ x) ⬝ᵥ (v + A *ᵥ x) - x ⬝ᵥ M *ᵥ x)

def S (B : Mat) := (1/2 : ℝ) • (B + Bᵀ)
def A (B : Mat) := (1/2 : ℝ) • (B - Bᵀ)
def mBulk (m B dB : Mat) (H : ℝ) := m + S dB + (3*H) • S B
def completed (m B dB : Mat) (H : ℝ) := mBulk m B dB H + (A B)ᵀ * A B

omit [Fintype ι] in
theorem symmetric (B : Mat) : (S B)ᵀ = S B := by simp [S, add_comm]
omit [Fintype ι] in
theorem anti (B : Mat) : (A B)ᵀ = -A B := by
  rw [A, transpose_smul, transpose_sub, transpose_transpose, ← neg_sub, smul_neg]
omit [Fintype ι] in
theorem decomposition (B : Mat) : S B + A B = B := by unfold S A; module

/-- (1.3)–(1.4) at the level of the complete quadratic form. -/
theorem frame [DecidableEq ι] (u : ℝ) (h B m E dE : Mat)
    (hh : hᵀ = h) (hE : Eᵀ * h * E = 1) (x v : Vec) :
    raw u h B m (E *ᵥ x) (E *ᵥ v + dE *ᵥ x) =
      raw u 1 (Eᵀ * B * E + Eᵀ * h * dE)
        (Eᵀ * m * E - dEᵀ * h * dE - dEᵀ * B * E - Eᵀ * Bᵀ * dE) x v := by
  have h1 : Eᵀ *ᵥ h *ᵥ E *ᵥ v = v := by rw [mulVec_mulVec, mulVec_mulVec, hE, one_mulVec]
  have h2 : (dE *ᵥ x) ⬝ᵥ h *ᵥ E *ᵥ v = (E *ᵥ v) ⬝ᵥ h *ᵥ dE *ᵥ x := by
    rw [dotProduct_comm, flip h, hh]
  have h3 : x ⬝ᵥ Eᵀ *ᵥ Bᵀ *ᵥ dE *ᵥ x = x ⬝ᵥ dEᵀ *ᵥ B *ᵥ E *ᵥ x := by
    rw [← flip E, ← flip B, dotProduct_comm, flip dE]
  simp only [raw, one_mulVec, add_mulVec, mulVec_add, dotProduct_add, add_dotProduct,
    sub_mulVec, dotProduct_sub, ← mulVec_mulVec, h2]
  simp only [flip, h1, h3]
  ring

variable {x v : ℝ → ι → ℝ} {dx dv : ι → ℝ} {B : ℝ → Matrix ι ι ℝ} {dB : Matrix ι ι ℝ} {t : ℝ}

/-- Entrywise time derivative. -/
def MD (B : ℝ → Mat) (dB : Mat) (t : ℝ) :=
  ∀ i j, HasDerivAt (fun s => B s i j) (dB i j) t

theorem dDot (hx : HasDerivAt x dx t) (hv : HasDerivAt v dv t) :
    HasDerivAt (fun s => x s ⬝ᵥ v s) (dx ⬝ᵥ v t + x t ⬝ᵥ dv) t := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp hx i).mul (hasDerivAt_pi.mp hv i)

theorem dMV (hB : MD B dB t) (hx : HasDerivAt x dx t) :
    HasDerivAt (fun s => B s *ᵥ x s) (dB *ᵥ x t + B t *ᵥ dx) t := by
  rw [hasDerivAt_pi]
  exact fun i => dDot (hasDerivAt_pi.mpr (hB i)) hx

omit [Fintype ι] in
theorem dS (hB : MD B dB t) : MD (fun s => S (B s)) (S dB) t :=
  fun i j => ((hB i j).add (hB j i)).const_mul (1/2 : ℝ)

/-- (1.5)–(1.7) including the actual time derivative of the boundary density. -/
theorem boundary [DecidableEq ι] {u : ℝ → ℝ} {H : ℝ} (hu : HasDerivAt u (3 * H * u t) t)
    (hB : MD B dB t) (hx : HasDerivAt x dx t) (m : Mat) :
    HasDerivAt (fun s => u s / 2 * (x s ⬝ᵥ S (B s) *ᵥ x s))
      (raw (u t) 1 (B t) m (x t) dx -
        bulk (u t) (A (B t)) (completed m (B t) dB H) (x t) dx) t := by
  apply ((hu.div_const 2).mul (dDot hx (dMV (dS hB) hx))).congr_deriv
  have h1 : x t ⬝ᵥ S (B t) *ᵥ dx = dx ⬝ᵥ S (B t) *ᵥ x t := by
    rw [dotProduct_comm, flip, symmetric]
  have h2 : dx ⬝ᵥ B t *ᵥ x t =
      dx ⬝ᵥ S (B t) *ᵥ x t + dx ⬝ᵥ A (B t) *ᵥ x t := by
    rw [← dotProduct_add, ← add_mulVec, decomposition]
  simp only [raw, bulk, completed, mBulk, one_mulVec, dotProduct_add, add_dotProduct,
    add_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul, h1, h2, ← mulVec_mulVec,
    dotProduct_comm (A (B t) *ᵥ x t) dx, flip (A (B t)) (x t) (A (B t) *ᵥ x t)]
  ring

/-- Exact invariance of the homogeneous action under finite translations. -/
theorem shift [DecidableEq ι] (u : ℝ) (B m : Mat) (e x v : Vec)
    (hB : B *ᵥ e = 0) (hm : m *ᵥ e = 0) (hs : mᵀ = m) (c : ℝ) :
    raw u 1 B m (x + c • e) v = raw u 1 B m x v := by
  have he : e ⬝ᵥ m *ᵥ x = 0 := by rw [dotProduct_comm, flip, hs, hm, dotProduct_zero]
  simp [raw, mulVec_add, mulVec_smul, hB, hm, add_dotProduct, smul_dotProduct, he]

theorem protection (H : ℝ) (B m : Mat) (e : Vec)
    (hB : B *ᵥ e = 0) (hm : m *ᵥ e = 0) :
    mBulk m B 0 H *ᵥ e = -(3*H) • (A B *ᵥ e) := by
  have he : S B *ᵥ e + A B *ᵥ e = 0 := by rw [← add_mulVec, decomposition, hB]
  simp [mBulk, add_mulVec, hm, smul_mulVec, eq_neg_of_add_eq_zero_left he,
    show S (0 : Mat) = 0 by simp [S]]

theorem torque (H : ℝ) (B m : Mat) (e : Vec)
    (hB : B *ᵥ e = 0) (hm : m *ᵥ e = 0) (hs : mᵀ = m) :
    e ⬝ᵥ (A B * completed m B 0 H - completed m B 0 H * A B) *ᵥ e =
      6*H * ((A B *ᵥ e) ⬝ᵥ (A B *ᵥ e)) := by
  have hc : A B * completed m B 0 H - completed m B 0 H * A B =
      A B * mBulk m B 0 H - mBulk m B 0 H * A B := by
    simp [completed, anti, mul_add, add_mul, mul_assoc]
  have ht : (mBulk m B 0 H)ᵀ = mBulk m B 0 H := by simp [mBulk, hs, symmetric]
  rw [hc, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec e (A B), ← mulVec_transpose, anti, neg_mulVec,
    dotProduct_mulVec e (mBulk m B 0 H), ← mulVec_transpose, ht, protection H B m e hB hm,
    neg_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

variable {R C : ℝ → Matrix ι ι ℝ} {dR dC : Matrix ι ι ℝ}

theorem dMM (hR : MD R dR t) (hC : MD C dC t) :
    MD (fun s => R s * C s) (dR * C t + R t * dC) t :=
  fun i j => dDot (x := fun s k => R s i k) (v := fun s k => C s k j)
    (dx := fun k => dR i k) (dv := fun k => dC k j)
    (hasDerivAt_pi.mpr (hR i)) (hasDerivAt_pi.mpr fun k => hC k j)

omit [Fintype ι] in
theorem dTr (hR : MD R dR t) : MD (fun s => (R s)ᵀ) dRᵀ t := fun i j => hR j i

/-- Parallel transport preserves the frame metric at every time. -/
theorem orthogonal [DecidableEq ι] (hB : ∀ s, (B s)ᵀ = -B s)
    (hr : ∀ s, MD R (-(B s * R s)) s) {t₀ : ℝ} (h0 : R t₀ = 1) (t : ℝ) :
    (R t)ᵀ * R t = 1 := by
  have hd : ∀ s, MD (fun y => (R y)ᵀ * R y) 0 s := by
    intro s
    have h := dMM (dTr (hr s)) (hr s)
    simpa [transpose_mul, hB, mul_assoc] using h
  ext i j
  have h : ∀ s, HasDerivAt (fun y => ((R y)ᵀ * R y) i j) 0 s := fun s => hd s i j
  simpa [h0] using is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t t₀

theorem rotated (G : Mat) (hg : Gᵀ = -G) (hr : MD R (-(G * R t)) t) (hc : MD C dC t) :
    MD (fun s => (R s)ᵀ * C s * R s)
      ((R t)ᵀ * (dC + (G * C t - C t * G)) * R t) t := by
  have h := dMM (dMM (dTr hr) hc) hr
  rw [show (-(G * R t))ᵀ = (R t)ᵀ * G by simp [hg]] at h
  convert h using 1
  simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  abel

theorem covariant (G : Mat) (hr : MD R (-(G * R t)) t) (hx : HasDerivAt x dx t) :
    deriv (fun s => R s *ᵥ x s) t + G *ᵥ R t *ᵥ x t = R t *ᵥ dx := by
  rw [(dMV hr hx).deriv, neg_mulVec, mulVec_mulVec]
  abel

theorem transported [DecidableEq ι] (H : ℝ) (M R : Mat) (hr : Rᵀ * R = 1) (x v w : Vec) :
    R *ᵥ w + (3*H) • (R *ᵥ v) + M *ᵥ R *ᵥ x = 0 ↔
      w + (3*H) • v + (Rᵀ * M * R) *ᵥ x = 0 := by
  constructor
  · intro h
    have h' := congrArg (fun y => Rᵀ *ᵥ y) h
    simpa only [mulVec_add, mulVec_smul, mulVec_mulVec, hr, one_mulVec, mulVec_zero, mul_assoc] using h'
  intro h
  have h' := congrArg (fun y => R *ᵥ y) h
  have hinv : R * Rᵀ = 1 := mul_eq_one_comm.mp hr
  simpa only [mulVec_add, mulVec_smul, mulVec_mulVec, ← mul_assoc, hinv, one_mul, mulVec_zero] using h'

def mom (u : ℝ) (G : Mat) (x v : Vec) := u • (v + G *ᵥ x)

theorem legendre {u : ℝ} (hu : 0 < u) (G M : Mat) (x v : Vec) :
    let p := mom u G x v
    p ⬝ᵥ v - bulk u G M x v = (p ⬝ᵥ p) / (2*u) + u/2 * (x ⬝ᵥ M *ᵥ x) - p ⬝ᵥ G *ᵥ x := by
  simp only [mom, bulk, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_add, add_dotProduct]
  field_simp
  ring

theorem variation (u : ℝ) (G M : Mat) (hM : Mᵀ = M) (x v y w : Vec) :
    HasDerivAt (fun z : ℝ => bulk u G M (x + z • y) (v + z • w))
      (mom u G x v ⬝ᵥ w + (Gᵀ *ᵥ mom u G x v - u • (M *ᵥ x)) ⬝ᵥ y) 0 := by
  have hx : HasDerivAt (fun z : ℝ => x + z • y) y 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x)
  have hv : HasDerivAt (fun z : ℝ => v + z • w) w 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v)
  have hd : ∀ P : Mat, MD (fun _ => P) 0 0 := fun P i j => hasDerivAt_const 0 _
  have he := hv.fun_add (dMV (hd G) hx)
  apply (((dDot he he).sub (dDot hx (dMV (hd M) hx))).const_mul (u/2)).congr_deriv
  simp only [zero_smul, add_zero, zero_mulVec, zero_add, mom, mulVec_smul,
    smul_dotProduct, sub_dotProduct, smul_eq_mul, flip Gᵀ, transpose_transpose,
    flip M, hM, dotProduct_comm y (M *ᵥ x)]
  rw [dotProduct_comm (w + _), dotProduct_add]
  ring

/-- Euler–Lagrange principle for the one-mode bulk density, using only directional
derivatives in field space and time. -/
def EL (u : ℝ → ℝ) (G M : ℝ → Mat) (x v : ℝ → Vec) (t : ℝ) :=
  HasDerivAt x (v t) t ∧ ∀ y : Vec,
    HasDerivAt (fun s => deriv (fun z : ℝ => bulk (u s) (G s) (M s) (x s) (v s + z • y)) 0)
      (deriv (fun z : ℝ => bulk (u t) (G t) (M t) (x t + z • y) (v t)) 0) t

variable {u : ℝ → ℝ} {G M : ℝ → Matrix ι ι ℝ}
def momentum (u : ℝ → ℝ) (G : ℝ → Mat) (x v : ℝ → Vec) (s : ℝ) := mom (u s) (G s) (x s) (v s)

theorem motion (hM : ∀ s, (M s)ᵀ = M s) (h : EL u G M x v t) :
    HasDerivAt (momentum u G x v) ((G t)ᵀ *ᵥ momentum u G x v t - u t • (M t *ᵥ x t)) t := by
  classical
  rw [hasDerivAt_pi]
  intro i
  let y : Vec := Pi.single i 1
  have h1 : ∀ s, deriv (fun z : ℝ => bulk (u s) (G s) (M s) (x s) (v s + z • y)) 0 =
      momentum u G x v s i := by
    intro s
    simpa [y, momentum] using (variation (u s) (G s) (M s) (hM s) (x s) (v s) 0 y).deriv
  have h2 : deriv (fun z : ℝ => bulk (u t) (G t) (M t) (x t + z • y) (v t)) 0 =
      ((G t)ᵀ *ᵥ momentum u G x v t - u t • (M t *ᵥ x t)) i := by
    simpa [y, momentum] using (variation (u t) (G t) (M t) (hM t) (x t) (v t) y 0).deriv
  simpa only [h1, h2] using h.2 y


def Dt (G : ℝ → Mat) (x v : ℝ → Vec) (t : ℝ) := v t + G t *ᵥ x t

theorem eom {H : ℝ} (hu : HasDerivAt u (3 * H * u t) t) (hu0 : 0 < u t)
    (hG : (G t)ᵀ = -G t) (hM : ∀ s, (M s)ᵀ = M s) (h : EL u G M x v t) :
    HasDerivAt (Dt G x v)
      (-(G t *ᵥ Dt G x v t) - (3*H) • Dt G x v t - M t *ᵥ x t) t := by
  have h1 := (hu.inv hu0.ne').smul (motion hM h)
  have he : (fun s => (u s)⁻¹ • momentum u G x v s) =ᶠ[nhds t] Dt G x v := by
    filter_upwards [hu.continuousAt.eventually_ne hu0.ne'] with s hs
    simp [momentum, mom, Dt, smul_smul, hs]
  apply (h1.congr_of_eventuallyEq he.symm).congr_deriv
  simp only [momentum, mom, Dt, hG, neg_mulVec, mulVec_smul, smul_sub, smul_neg, smul_smul,
    Pi.inv_apply, inv_mul_cancel₀ hu0.ne', one_smul,
    show -(3 * H * u t) / u t ^ 2 * u t = -(3*H) by field_simp, neg_smul]
  abel

theorem angular {X : ℝ → Matrix ι ι ℝ} {dX : Matrix ι ι ℝ}
    (hX : MD X dX t) (hx : (X t)ᵀ = -X t) (hM : ∀ s, (M s)ᵀ = M s)
    (h : EL u G M x v t) :
    let Q := fun Y : Mat => momentum u G x v t ⬝ᵥ Y *ᵥ x t
    HasDerivAt (fun s => momentum u G x v s ⬝ᵥ X s *ᵥ x s)
      (Q dX + Q (G t * X t - X t * G t) +
        u t/2 * (x t ⬝ᵥ (X t * M t - M t * X t) *ᵥ x t)) t := by
  intro Q
  apply (dDot (motion hM h) (dMV hX h.1)).congr_deriv
  have hz := skew (X t) hx (v t + G t *ᵥ x t)
  have h1 : momentum u G x v t ⬝ᵥ X t *ᵥ v t +
      momentum u G x v t ⬝ᵥ X t *ᵥ G t *ᵥ x t = 0 := by
    rw [← dotProduct_add, ← mulVec_add, momentum, mom, smul_dotProduct, hz, smul_zero]
  have h2 : x t ⬝ᵥ X t *ᵥ M t *ᵥ x t = -(x t ⬝ᵥ M t *ᵥ X t *ᵥ x t) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hx, neg_mulVec, neg_dotProduct,
      dotProduct_comm, flip, hM]
  unfold Q
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, flip, transpose_transpose,
    flip (M t), hM, dotProduct_add, sub_mulVec, dotProduct_sub, sub_mulVec,
    dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h2]
  linarith

/-- (4.1) shift variation at any homogeneous solution candidate, off shell. -/
theorem translation {e w : ℝ → ι → ℝ} {d : ι → ℝ} {H : ℝ}
    (hu : HasDerivAt u (3*H*u t) t) (hx : HasDerivAt x (v t) t)
    (he : HasDerivAt (Dt G e w) d t) (hG : (G t)ᵀ = -G t) (hM : (M t)ᵀ = M t) :
    deriv (fun z : ℝ => bulk (u t) (G t) (M t) (x t + z • e t) (v t + z • w t)) 0 =
      deriv (fun s => u s * (x s ⬝ᵥ Dt G e w s)) t -
      u t * (x t ⬝ᵥ (d + G t *ᵥ Dt G e w t + (3*H) • Dt G e w t + M t *ᵥ e t)) := by
  rw [(variation _ _ _ hM _ _ _ _).deriv, (hu.fun_mul (dDot hx he)).deriv]
  simp only [mom, Dt, smul_dotProduct, sub_dotProduct, smul_eq_mul,
    dotProduct_add, dotProduct_smul, mulVec_add, 
    add_dotProduct, flip (M t), hM, flip (G t), hG, neg_mulVec, dotProduct_neg,
    mulVec_smul, mulVec_neg, neg_dotProduct]
  ring

/-- (4.2) conservation for a homogeneous solution. -/
theorem charge {e w : ℝ → ι → ℝ} (hM : ∀ s, (M s)ᵀ = M s)
    (h : EL u G M x v t) (he : EL u G M e w t) :
    HasDerivAt (fun s => momentum u G x v s ⬝ᵥ e s - momentum u G e w s ⬝ᵥ x s) 0 t := by
  apply ((dDot (motion hM h) he.1).sub (dDot (motion hM he) h.1)).congr_deriv
  rw [sub_dotProduct, sub_dotProduct, flip, flip (G t)ᵀ, transpose_transpose,
    smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, flip (M t), hM,
    dotProduct_comm (M t *ᵥ e t)]
  simp only [momentum, mom, smul_dotProduct, smul_eq_mul, add_dotProduct,
    dotProduct_comm (w t) (v t), dotProduct_comm (G t *ᵥ e t) (G t *ᵥ x t),
    dotProduct_comm (G t *ᵥ e t) (v t), dotProduct_comm (G t *ᵥ x t) (w t)]
  ring

theorem fixed_charge (u : ℝ) (G : Mat) (hG : Gᵀ = -G) (x v e : Vec) :
    mom u G x v ⬝ᵥ e - mom u G e 0 ⬝ᵥ x = u * (e ⬝ᵥ (v + (2 : ℝ) • G *ᵥ x)) := by
  rw [mom, mom, zero_add, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    dotProduct_comm _ e, flip G e, hG, neg_mulVec, dotProduct_neg,
    dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

end Nilpotent.Action
