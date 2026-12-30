import Nilpotent.Exclusion
import Nilpotent.SpeedBasis

/-! # Common unit sound speed with degenerate rotation eigenvalues -/
noncomputable section
namespace Nilpotent.Channels
open Matrix Complex Reflection
open scoped Matrix Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L U S : Matrix ι ι ℂ} {ν : ι → ℝ} {A : Matrix ι ι ℝ}

theorem common_eigen (hl : Lᴴ * L = 1) (ha : L * A.map ofReal = U * L)
    (hb : Normal.block (fun _ => 1) ν U) (i : ι) :
    ∃ v ≠ (0 : ι → ℂ), (I • A.map ofReal) *ᵥ v = (-(ν i) : ℂ) • v := by
  have hu : U = Normal.D ν := by ext j k; exact hb _ _ rfl
  let v := Lᴴ *ᵥ Pi.single i (1:ℂ)
  have h : L *ᵥ v = Pi.single i 1 := by
    unfold v; rw [mulVec_mulVec,mul_eq_one_comm.mp hl,one_mulVec]
  refine ⟨v,?_,?_⟩
  · intro he
    have hx := congrFun h i
    simp [he] at hx
  have he : L *ᵥ ((I • A.map ofReal) *ᵥ v) = L *ᵥ ((-(ν i):ℂ) • v) := by
    rw [smul_mulVec,mulVec_smul,mulVec_mulVec,ha,← mulVec_mulVec,mulVec_smul,h,hu,
      Normal.D,diagonal_mulVec_single]
    funext j
    by_cases h : j = i
    · subst j; simp [← mul_assoc]
    simp [h]
  simpa only [mulVec_mulVec,← mul_assoc,hl,one_mulVec,one_mul] using congrArg (fun z => Lᴴ *ᵥ z) he

theorem common_unitary (hl : Lᴴ * L = 1) :
    (L.map star * Lᴴ) * (L.map star * Lᴴ)ᴴ = 1 := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc,← mul_assoc Lᴴ,hl,one_mul]
  have h := congrArg Matrix.transpose (mul_eq_one_comm.mp hl)
  rw [transpose_mul,conjTranspose_transpose,transpose_one] at h
  have h' : (L.map star)ᴴ = Lᵀ := by ext; simp
  rw [h',h]

theorem common_bound (hl : Lᴴ * L = 1)
    (hs : ∀ j i, S j i = ↑(Real.exp (-π * ν i)) * (L.map star * Lᴴ) j i)
    {ξ : ℝ} (hν : ∀ i, |ν i| ≤ ξ) : ∀ a, Reflection.x S a ≤ Real.exp (π*(2*ξ)) := by
  intro a
  let v := Reflection.U S *ᵥ Pi.single a (1 : ℂ)
  let K := L.map star * Lᴴ
  have hcoord : coord S v = Pi.single a 1 := by
    unfold coord v
    rw [mulVec_mulVec, U_left, one_mulVec]
  have hv : mass v = 1 := by
    rw [mass_coord S v, hcoord]
    simp [Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖), ite_pow]
  have hu : mass (T K v) = 1 := by
    have h := T_inner K v v
    rw [show K * Kᴴ = 1 from common_unitary hl,one_mulVec,innerRow_self,innerRow_self,hv] at h
    exact ofReal_injective h
  have ht : mass (T S v) = Reflection.x S a := by
    rw [T_mass, hcoord]
    simp [Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖), ite_pow]
  have he (i : ι) : T S v i = T K v i * Real.exp (-π*ν i) := by
    simp only [T,vecMul,dotProduct,hs,K,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← ht]
  calc
    _ ≤ ∑ i, ‖T K v i‖^2 * Real.exp (π*(2*ξ)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
        mul_pow,sq (Real.exp _),← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left (abs_le'.mp (hν i)).2 Real.pi_pos.le]
    _ = _ := by rw [← Finset.sum_mul,show ∑ i, ‖T K v i‖^2 = 1 from hu,one_mul]

end Nilpotent.Channels

namespace Nilpotent.Exclusion
open Real Matrix Highest Reflection
open scoped Matrix ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exclusion allows unitary mixing within degenerate phase blocks. -/
theorem unitary_exclusion (ρ : ι → ℝ) {C m : Matrix ι ι ℝ} (hC : Cᵀ = -C) (hm : m.PosSemidef)
    {μ : ℝ} (hμ : IsGreatest (roots ρ C m) μ) (hμ' : 3/2 < μ)
    (f w : Unit ⊕ ι → ℂ) (hw : mass w = 1)
    (hcan : μ * mass f + (star f ⬝ᵥ (rotation (row ρ) (internal C) *ᵥ f)).re = 1)
    {R : ℝ} (hR : 0 < R)
    {A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    {S L U : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ} {ν : Unit ⊕ ι → ℝ}
    (hr : Complex.I • A.map Complex.ofReal = rotation (row ρ) (internal C))
    (hl : Lᴴ * L = 1) (ha : L * A.map Complex.ofReal = U * L)
    (hblo : Normal.block (fun _ => 1) ν U)
    (hs : ∀ j i, S j i = ↑(exp (-π * ν i)) * (L.map star * Lᴴ) j i)
    (hinv : S.map star * S = 1) (n α β : Unit ⊕ ι → ℂ) (hn : mass n = 1) (hf : n = -(T S n))
    (hb : β = (-Complex.I * (exp (-(π*μ)) : ℝ)) • T S α)
    (hc : mass α - mass β = 1 ∨ mass α - mass β = -1)
    (hp : innerRow w f * innerRow n α = star (star (innerRow w f) * innerRow n β)) :
    ‖innerRow w f * innerRow n α‖^2 / R ≤ exp (-(2*π*gap μ)) / (gap μ * R) ∧
    (1 ≤ ‖innerRow w f * innerRow n α‖^2 / R → R * gap μ * exp (2*π*gap μ) ≤ 1) ∧
    (1 ≤ R → 1.7502 ≤ μ → ‖innerRow w f * innerRow n α‖^2 / R < 1) := by
  have hi : ∀ i, |ν i| ≤ μ/2 + 9/(8*μ) := by
    intro i
    obtain ⟨v, hv, he⟩ := Channels.common_eigen hl ha hblo i
    rw [hr] at he
    have he' : rotation (row ρ) (internal C) *ᵥ v = (-ν i) • v := by
      funext j
      simpa only [Pi.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_neg] using congrFun he j
    simpa only [abs_neg] using physical ρ hC hm hμ hv he'
  have hg := gap_pos hμ'
  unfold gap at hg
  have hpos : 0 < μ := by linarith
  exact exclusion hμ' hR (by positivity : 0 ≤ μ/2 + 9/(8*μ)) le_rfl
    (response ρ hC hm hμ hμ' f w hw hcan)
    (Branches.bound _ hpos (by linarith) hinv (Channels.common_bound hl hs hi) hn hf hb hc hp)

end Nilpotent.Exclusion
