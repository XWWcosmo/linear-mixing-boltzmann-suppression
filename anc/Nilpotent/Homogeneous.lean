import Nilpotent.Stability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-!
# From the homogeneous Lagrangian to (5.1)

Work in the complexification of the polynomial Lagrangian in the constant
shift-adapted frame. The bilinear transpose, not the Hermitian adjoint,
is used in the variation. Only actual homogeneous solutions of pure exponential
form are characterized by this calculation. No finite-momentum ansatz is used.
-/
namespace Nilpotent.Homogeneous
noncomputable section
open Matrix Complex Nilpotent.Stability
open scoped Matrix

variable {ι : Type*} [Fintype ι]
local notation "V" => ι → ℂ
local notation "Mat" => Matrix ι ι ℂ

def lag (M C : Mat) (ρ : V) (u : ℂ) (_φ : ℂ) (σ : V) (v : ℂ) (w : V) : ℂ :=
  u * (v^2/2 + w ⬝ᵥ w / 2 + v * (ρ ⬝ᵥ σ) + w ⬝ᵥ C *ᵥ σ - σ ⬝ᵥ M *ᵥ σ / 2)

def momentum (M C : Mat) (ρ : V) (u φ : ℂ) (σ : V) (v : ℂ) (w : V) (b : ℂ) (y : V) :=
  deriv (fun z : ℂ => lag M C ρ u φ σ (v + z*b) (w + z • y)) 0

def force (M C : Mat) (ρ : V) (u φ : ℂ) (σ : V) (v : ℂ) (w : V) (b : ℂ) (y : V) :=
  deriv (fun z : ℂ => lag M C ρ u (φ + z*b) (σ + z • y) v w) 0

private theorem poly (a b c : ℂ) :
    deriv (fun z : ℂ => a + z*b + z^2*c) 0 = b := by
  have h := (((hasDerivAt_id' (0 : ℂ)).mul_const b).const_add a).fun_add
    (((hasDerivAt_id' (0 : ℂ)).pow 2).mul_const c)
  simpa using h.deriv

theorem momentum_eq (M C : Mat) (ρ : V) (u φ : ℂ) (σ : V) (v : ℂ) (w : V) (b : ℂ) (y : V) :
    momentum M C ρ u φ σ v w b y =
      u * ((v + ρ ⬝ᵥ σ)*b + (w + C *ᵥ σ) ⬝ᵥ y) := by
  unfold momentum
  refine Eq.trans ?_ (poly (lag M C ρ u φ σ v w) _ (u * (b^2 + y ⬝ᵥ y) / 2))
  congr 1
  funext z
  simp only [lag, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm y w, dotProduct_comm y (C *ᵥ σ)]
  ring

variable {M C : Matrix ι ι ℂ} {ρ : ι → ℂ}

theorem force_eq (hM : Mᵀ = M) (hC : Cᵀ = -C) (ρ : V) (u φ : ℂ) (σ : V)
    (v : ℂ) (w : V) (b : ℂ) (y : V) :
    force M C ρ u φ σ v w b y =
      u * ((v • ρ - C *ᵥ w - M *ᵥ σ) ⬝ᵥ y) := by
  have h1 : w ⬝ᵥ C *ᵥ y = -((C *ᵥ w) ⬝ᵥ y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hC, neg_mulVec, neg_dotProduct]
  have h2 : σ ⬝ᵥ M *ᵥ y = (M *ᵥ σ) ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM]
  unfold force
  refine Eq.trans ?_ (poly (lag M C ρ u φ σ v w) _ (-u * (y ⬝ᵥ M *ᵥ y) / 2))
  congr 1
  funext z
  simp only [lag, sub_dotProduct, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, h1, h2, dotProduct_comm y (M *ᵥ σ)]
  ring

def wave (r : ℂ) (t : ℝ) := exp (r*t)

theorem wave_deriv (r : ℂ) (t : ℝ) :
    HasDerivAt (wave r) (wave r t * r) t := by
  apply ((hasDerivAt_id' t).ofReal_comp.const_mul r).cexp.congr_deriv
  simp [wave]

/-- Ordinary time Euler–Lagrange equations for all virtual displacements. -/
def EL (H : ℝ) (M C : Mat) (ρ : V) (φ : ℝ → ℂ) (σ : ℝ → V) :=
  ∀ (t : ℝ) (b : ℂ) (y : V), HasDerivAt
    (fun s => momentum M C ρ (wave (3*H) s) (φ s) (σ s) (deriv φ s) (deriv σ s) b y)
    (force M C ρ (wave (3*H) t) (φ t) (σ t) (deriv φ t) (deriv σ t) b y) t

def mode (H : ℝ) (M C : Mat) (ρ : V) (Δ f : ℂ) (x : V) :=
  EL H M C ρ (fun t => wave (-↑H*Δ) t * f) (fun t => wave (-↑H*Δ) t • x)

def residual (H : ℝ) (M C : Mat) (ρ : V) (r f : ℂ) (x : V) :=
  (3*(H:ℂ) + r) • (r • x + C *ᵥ x) - ((r*f) • ρ - C *ᵥ (r • x) - M *ᵥ x)

variable {H : ℝ}

private theorem trial (hM : Mᵀ = M) (hC : Cᵀ = -C) (ρ : V) (H : ℝ) (r f : ℂ) (x : V) :
    EL H M C ρ (fun t => wave r t * f) (fun t => wave r t • x) ↔
      (3*(H:ℂ)+r) * (r*f + ρ ⬝ᵥ x) = 0 ∧ residual H M C ρ r f x = 0 := by
  have hp (s : ℝ) (b : ℂ) (y : V) :
      momentum M C ρ (wave (3*H) s) (wave r s * f) (wave r s • x)
        (deriv (fun t => wave r t * f) s) (deriv (fun t => wave r t • x) s) b y =
      wave (3*H) s * wave r s * ((r*f + ρ ⬝ᵥ x)*b + (r • x + C *ᵥ x) ⬝ᵥ y) := by
    rw [momentum_eq, ((wave_deriv r s).mul_const f).deriv,
      ((wave_deriv r s).smul_const x).deriv]
    simp only [mulVec_smul, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hf (s : ℝ) (b : ℂ) (y : V) :
      force M C ρ (wave (3*H) s) (wave r s * f) (wave r s • x)
        (deriv (fun t => wave r t * f) s) (deriv (fun t => wave r t • x) s) b y =
      wave (3*H) s * wave r s * (((r*f) • ρ - C *ᵥ (r • x) - M *ᵥ x) ⬝ᵥ y) := by
    rw [force_eq hM hC, ((wave_deriv r s).mul_const f).deriv,
      ((wave_deriv r s).smul_const x).deriv]
    simp only [mulVec_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  unfold EL
  simp only [hp, hf]
  have hd (s : ℝ) (b : ℂ) (y : V) :=
    ((wave_deriv (3*H) s).fun_mul (wave_deriv r s)).mul_const
      ((r*f + ρ ⬝ᵥ x)*b + (r • x + C *ᵥ x) ⬝ᵥ y)
  constructor
  · intro h
    have h0 (b : ℂ) (y : V) := (hd 0 b y).unique (h 0 b y)
    constructor
    · simpa [wave] using h0 1 0
    apply dotProduct_eq_zero
    intro y
    have he := h0 0 y
    simp [wave] at he
    simp [residual]
    linear_combination he
  rintro ⟨hz, he⟩ s b y
  apply (hd s b y).congr_deriv
  have hy := congrArg (fun z => z ⬝ᵥ y) he
  rw [residual, sub_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at hy
  linear_combination wave (3*H) s * wave r s * (b * hz + hy)


variable [DecidableEq ι]

theorem mode_iff (hH : 0 < H) (hM : Mᵀ = M) (hC : Cᵀ = -C) (ρ : V)
    {Δ : ℂ} (hΔ : Δ ≠ 3) (f : ℂ) (x : V) :
    mode H M C ρ Δ f x ↔
      (-↑H*Δ)*f + ρ ⬝ᵥ x = 0 ∧ pencil H (M + vecMulVec ρ ρ) C Δ *ᵥ x = 0 := by
  have hp : (3*(H:ℂ) + -↑H*Δ) ≠ 0 := by
    rw [show 3*(H:ℂ) + -↑H*Δ = ↑H*(3-Δ) by ring]
    exact mul_ne_zero (ofReal_ne_zero.mpr hH.ne') (sub_ne_zero.mpr hΔ.symm)
  rw [mode, trial hM hC, mul_eq_zero_iff_left hp]
  refine and_congr_right fun hz => ?_
  have he : residual H M C ρ (-↑H*Δ) f x =
      pencil H (M + vecMulVec ρ ρ) C Δ *ᵥ x := by
    have hρ : vecMulVec ρ ρ *ᵥ x = (ρ ⬝ᵥ x) • ρ := by
      ext i
      simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm,
        mul_left_comm]
    rw [residual, eq_neg_of_add_eq_zero_left hz, pencil, add_mulVec, add_mulVec, add_mulVec,
      hρ, smul_mulVec, smul_mulVec, one_mulVec, mulVec_smul]
    module
  rw [he]

/-- (5.1) is necessary and sufficient for a nonzero entropy amplitude on
a pure homogeneous mode away from the two clock weights. -/
theorem determinant_iff (hH : 0 < H) (hM : Mᵀ = M) (hC : Cᵀ = -C) (ρ : V)
    {Δ : ℂ} (hΔ : Δ ≠ 3) (h0 : Δ ≠ 0) :
    (∃ f x, x ≠ 0 ∧ mode H M C ρ Δ f x) ↔
      (pencil H (M + vecMulVec ρ ρ) C Δ).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨f, x, hx, he⟩
    exact ⟨x, hx, ((mode_iff hH hM hC ρ hΔ f x).mp he).2⟩
  rintro ⟨x, hx, he⟩
  refine ⟨-(ρ ⬝ᵥ x) / (-↑H * Δ), x, hx, (mode_iff hH hM hC ρ hΔ _ _).mpr ⟨?_, he⟩⟩
  rw [mul_div_cancel₀ _ (mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hH.ne')) h0),
    neg_add_cancel]

/- Apply the first stability test directly to the Euler–Lagrange system. -/
open scoped ComplexOrder in
theorem mode_decay (hH : 0 < H) (hM : Mᵀ = M) (hC : Cᵀ = -C)
    (hC' : Cᴴ = -C) (hp : (M + vecMulVec ρ ρ).PosDef) {Δ f : ℂ} {x : V}
    (hx : x ≠ 0) (he : mode H M C ρ Δ f x) : 0 < Δ.re := by
  by_cases hΔ : Δ = 3
  · norm_num [hΔ]
  exact decay hH hC' hp (exists_mulVec_eq_zero_iff.mp
    ⟨x, hx, ((mode_iff hH hM hC ρ hΔ f x).mp he).2⟩)

open scoped ComplexOrder in
theorem mode_oscillate (hH : 0 < H) (hM : Mᵀ = M) (hC : Cᵀ = -C)
    (hC' : Cᴴ = -C) (hp : (shifted H (M + vecMulVec ρ ρ)).PosDef)
    {Δ f : ℂ} {x : V} (hΔ : Δ ≠ 3)
    (hx : x ≠ 0) (he : mode H M C ρ Δ f x) : Δ.re = 3/2 ∧ Δ.im ≠ 0 :=
  oscillate hH hC' hp (exists_mulVec_eq_zero_iff.mp
    ⟨x, hx, ((mode_iff hH hM hC ρ hΔ f x).mp he).2⟩)

end
end Nilpotent.Homogeneous
