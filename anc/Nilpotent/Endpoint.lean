import Nilpotent.Action
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Integrated endpoint and a homogeneous witness of nonconservation -/
noncomputable section
namespace Nilpotent.Action
open Matrix
open scoped Matrix
variable {ι : Type*} [Fintype ι]
local notation "Mat" => Matrix ι ι ℝ
local notation "Vec" => ι → ℝ

/-- Integrating the finite-mode densities over a compact time interval.
All integrability obligations are discharged from regularity of input paths. -/
theorem endpoints [DecidableEq ι] {u H : ℝ → ℝ} {B m dB : ℝ → Mat} {x v : ℝ → Vec}
    (hu : ∀ t, HasDerivAt u (3 * H t * u t) t) (hH : Continuous H)
    (hb : ∀ t, MD B (dB t) t) (hB : Continuous B) (hd : Continuous dB)
    (hm : Continuous m) (hx : ∀ t, HasDerivAt x (v t) t) (hv : Continuous v) (a b : ℝ) :
    (∫ s in a..b, raw (u s) 1 (B s) (m s) (x s) (v s)) =
      (∫ s in a..b, bulk (u s) (A (B s)) (completed (m s) (B s) (dB s) (H s)) (x s) (v s))
        + u b / 2 * (x b ⬝ᵥ S (B b) *ᵥ x b) - u a / 2 * (x a ⬝ᵥ S (B a) *ᵥ x a) := by
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have h1 : Continuous (fun s => raw (u s) 1 (B s) (m s) (x s) (v s)) := by
    simp only [raw, one_mulVec]
    exact (cu.div_const 2).mul (((hv.dotProduct hv).add
      (continuous_const.mul (hv.dotProduct (hB.matrix_mulVec cx)))).sub
      (cx.dotProduct (hm.matrix_mulVec cx)))
  have hs : Continuous (fun s => S (B s)) :=
    (continuous_const (y := (1/2:ℝ))).smul (hB.add hB.matrix_transpose)
  have hds : Continuous (fun s => S (dB s)) :=
    (continuous_const (y := (1/2:ℝ))).smul (hd.add hd.matrix_transpose)
  have ha : Continuous (fun s => A (B s)) :=
    (continuous_const (y := (1/2:ℝ))).smul (hB.sub hB.matrix_transpose)
  have hc : Continuous (fun s => completed (m s) (B s) (dB s) (H s)) :=
    ((hm.add hds).add (((continuous_const (y := (3:ℝ))).mul hH).smul hs)).add (ha.matrix_transpose.matrix_mul ha)
  have ht := hv.add (ha.matrix_mulVec cx)
  have h2 : Continuous (fun s => bulk (u s) (A (B s)) (completed (m s) (B s) (dB s) (H s))
      (x s) (v s)) := (cu.div_const 2).mul
      ((ht.dotProduct ht).sub (cx.dotProduct (hc.matrix_mulVec cx)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => boundary (hu s) (hb s) (hx s) (m s)) ((h1.sub h2).intervalIntegrable a b)
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable a b) (h2.intervalIntegrable a b)] at h
  linarith

/-- Endpoint shifts preserve the symplectic pairing. -/
theorem pairing (u : ℝ) (B : Mat) (x y p q : Vec) :
    x ⬝ᵥ (q + u • (S B *ᵥ y)) - (p + u • (S B *ᵥ x)) ⬝ᵥ y = x ⬝ᵥ q - p ⬝ᵥ y := by
  rw [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, flip, symmetric]
  abel

def volume (H t : ℝ) := Real.exp (3*H*t)

theorem dvol (H t : ℝ) : HasDerivAt (volume H) (3*H*volume H t) t := by
  apply ((hasDerivAt_id' t).const_mul (3*H)).exp.congr_deriv
  simp [volume, mul_comm]

theorem completed_symmetric {m : Mat} (hs : mᵀ = m) (B dB : Mat) (H : ℝ) :
    (completed m B dB H)ᵀ = completed m B dB H := by
  simp [completed, mBulk, hs, symmetric]

/-- A genuine solution with the clock displaced and no initial velocity. -/
theorem clock_solution (H : ℝ) (B m : Mat) (e : Vec)
    (hB : B *ᵥ e = 0) (hm : m *ᵥ e = 0) (hs : mᵀ = m) (t : ℝ) :
    EL (volume H) (fun _ => A B) (fun _ => completed m B 0 H)
      (fun _ => e) (fun _ => 0) t := by
  refine ⟨hasDerivAt_const t _, ?_⟩
  intro y
  have he := completed_symmetric hs B 0 H
  have h1 (s : ℝ) :
      deriv (fun z : ℝ => bulk (volume H s) (A B) (completed m B 0 H) e (0 + z • y)) 0 =
        volume H s * ((A B *ᵥ e) ⬝ᵥ y) := by
    simpa [mom] using (variation (volume H s) (A B) _ he e 0 0 y).deriv
  simp_rw [h1]
  apply ((dvol H t).mul_const _).congr_deriv
  have h2 := (variation (volume H t) (A B) _ he e 0 y 0).deriv
  simp only [smul_zero, add_zero, dotProduct_zero, zero_add, mom] at h2
  rw [h2, completed, add_mulVec, ← mulVec_mulVec, protection H B m e hB hm,
    mulVec_smul, smul_add, smul_smul, sub_add_cancel_right]
  simp only [smul_dotProduct, smul_eq_mul, neg_dotProduct]
  ring

/-- The angular charge increases on an explicit solution whenever the
clock is mixed. The conclusion does not require a general existence theorem. -/
theorem nonconservation {H : ℝ} (hH : 0 < H) (B m : Mat) (e : Vec)
    (hB : B *ᵥ e = 0) (hm : m *ᵥ e = 0) (hs : mᵀ = m) (hmix : A B *ᵥ e ≠ 0) :
    ∃ x v : ℝ → Vec, ∀ t,
      EL (volume H) (fun _ => A B) (fun _ => completed m B 0 H) x v t ∧
      0 < deriv (fun s => momentum (volume H) (fun _ => A B) x v s ⬝ᵥ A B *ᵥ x s) t := by
  refine ⟨fun _ => e, fun _ => 0, fun t => ⟨clock_solution H B m e hB hm hs t, ?_⟩⟩
  have hx : MD (fun _ => A B) 0 t := fun _ _ => hasDerivAt_const _ _
  have h := (angular hx (anti B) (fun _ => completed_symmetric hs B 0 H)
    (clock_solution H B m e hB hm hs t)).deriv
  rw [h]
  have hp : 0 < (A B *ᵥ e) ⬝ᵥ (A B *ᵥ e) := by
    unfold dotProduct
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hmix
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i,
      mul_self_pos.mpr hi⟩
  simp only [sub_self, zero_mulVec, dotProduct_zero, zero_add, torque H B m e hB hm hs, volume]
  positivity

end Nilpotent.Action
