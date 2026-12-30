import Nilpotent.ExclusionModel
import Nilpotent.PairFamily

/-! The invariant clock and entropy plane in Appendix A.2, in units H = 1.
Project the derivative coupling and its transpose separately. This ensures
that the change of canonical momentum and the completed mass both restrict
to the same two-field model. -/
noncomputable section
namespace Nilpotent.Check
open Matrix General

variable {ι : Type*} [Fintype ι]

theorem unit_direction (ρ : ι → ℝ) (hρ : ρ ≠ 0) :
    ∃ (e : ι → ℝ) (r : ℝ), e ⬝ᵥ e = 1 ∧ 0 < r ∧ ρ = r • e ∧ r^2 = ρ ⬝ᵥ ρ := by
  have h : 0 < ρ ⬝ᵥ ρ := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (ρ i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hρ))
  let r := Real.sqrt (ρ ⬝ᵥ ρ)
  have hr : 0 < r := Real.sqrt_pos.mpr h
  have hsq : r^2 = ρ ⬝ᵥ ρ := Real.sq_sqrt h.le
  refine ⟨r⁻¹ • ρ, r, ?_, hr, (smul_inv_smul₀ hr.ne' ρ).symm, hsq⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hsq]
  field_simp

def plane (e : ι → ℝ) : Matrix (Fin 2) (Unit ⊕ ι) ℝ :=
  Matrix.of ![Sum.elim (fun _ => 1) (fun _ => 0), Sum.elim (fun _ => 0) e]

theorem plane_orthogonal (e : ι → ℝ) (he : e ⬝ᵥ e = 1) :
    plane e * (plane e)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plane, Matrix.mul_apply, Fintype.sum_sum_type]
  exact he

private theorem plane_mixing (e : ι → ℝ) (r : ℝ) (C : Matrix ι ι ℝ)
    (ha : Cᵀ = -C) (hc : C *ᵥ e = 0) :
    plane e * Model.mixing (r • e) C = PairFamily.coupling r * plane e := by
  have h : e ᵥ* C = 0 := by rw [← mulVec_transpose, ha, neg_mulVec, hc, neg_zero]
  ext i j
  fin_cases i <;> cases j <;>
    simp [plane, Model.mixing, PairFamily.coupling, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]
  exact congrFun h _

private theorem plane_mixing_transpose (e : ι → ℝ) (r : ℝ) (C : Matrix ι ι ℝ)
    (he : e ⬝ᵥ e = 1) (hc : C *ᵥ e = 0) :
    plane e * (Model.mixing (r • e) C)ᵀ = (PairFamily.coupling r)ᵀ * plane e := by
  ext i j
  fin_cases i <;> cases j <;>
    simp [plane, Model.mixing, PairFamily.coupling, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]
  · simpa [dotProduct, mul_left_comm, Finset.mul_sum] using congrArg (r * ·) he
  · simpa [mulVec, dotProduct, mul_comm] using congrFun hc _

private theorem plane_bare (e : ι → ℝ) (m : Matrix ι ι ℝ) {b : ℝ}
    (hm : mᵀ = m) (hb : m *ᵥ e = b • e) :
    plane e * Model.bare m = PairFamily.bare b * plane e := by
  have h : e ᵥ* m = b • e := by rw [← mulVec_transpose, hm, hb]
  ext i j
  fin_cases i <;> cases j <;>
    simp [plane, Model.bare, PairFamily.bare, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two]
  exact congrFun h _

theorem plane_rotation (e : ι → ℝ) (r : ℝ) (C : Matrix ι ι ℝ)
    (he : e ⬝ᵥ e = 1) (ha : Cᵀ = -C) (hc : C *ᵥ e = 0) :
    plane e * Action.A (Model.mixing (r • e) C) = PairFamily.A r * plane e := by
  rw [← PairFamily.skew, Action.A, Action.A, Matrix.mul_smul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.sub_mul, plane_mixing e r C ha hc, plane_mixing_transpose e r C he hc]

theorem plane_mass [DecidableEq ι] (e : ι → ℝ) (r μ : ℝ) (C m : Matrix ι ι ℝ)
    (he : e ⬝ᵥ e = 1) (ha : Cᵀ = -C) (hc : C *ᵥ e = 0)
    (hm : mᵀ = m) (hb : m *ᵥ e = (μ^2+9/4-r^2) • e) :
    plane e * massShift (Model.mixing (r • e) C) (Model.bare m) =
      PairFamily.M r μ * plane e := by
  have hA := plane_rotation e r C he ha hc
  rw [← PairFamily.skew] at hA
  have hS : plane e * Action.S (Model.mixing (r • e) C) =
      Action.S (PairFamily.coupling r) * plane e := by
    rw [Action.S, Action.S, Matrix.mul_smul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.add_mul, plane_mixing e r C ha hc, plane_mixing_transpose e r C he hc]
  rw [← PairFamily.mass]
  simp only [massShift, Action.completed, Action.mBulk, Action.anti, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, plane_bare e m hm hb, hS, Matrix.neg_mul,
    Matrix.mul_neg, ← Matrix.mul_assoc, hA]
  rw [Matrix.mul_assoc (Action.A (PairFamily.coupling r)) (plane e), hA, ← Matrix.mul_assoc]
  simp [Action.S]

/-- The hypotheses can be checked on the original, unnormalised mixing vector. -/
theorem plane_of_nonzero [DecidableEq ι] (ρ : ι → ℝ) (μ : ℝ) (C m : Matrix ι ι ℝ)
    (hρ : ρ ≠ 0) (ha : Cᵀ = -C) (hc : C *ᵥ ρ = 0)
    (hm : mᵀ = m) (hb : m *ᵥ ρ = (μ^2+9/4-ρ ⬝ᵥ ρ) • ρ) :
    ∃ (e : ι → ℝ) (r : ℝ), e ⬝ᵥ e = 1 ∧ 0 < r ∧ ρ = r • e ∧ r^2 = ρ ⬝ᵥ ρ ∧
      plane e * (plane e)ᵀ = 1 ∧
      plane e * Action.A (Model.mixing ρ C) = PairFamily.A r * plane e ∧
      plane e * massShift (Model.mixing ρ C) (Model.bare m) = PairFamily.M r μ * plane e := by
  obtain ⟨e, r, he, hr, h, hs⟩ := unit_direction ρ hρ
  have hc' : C *ᵥ e = 0 := by
    apply smul_right_injective _ hr.ne'
    dsimp only
    rw [← mulVec_smul, ← h, hc, smul_zero]
  have hb' : m *ᵥ e = (μ^2+9/4-r^2) • e := by
    apply smul_right_injective _ hr.ne'
    dsimp only
    rw [← mulVec_smul, smul_comm r, ← h, hs, hb]
  refine ⟨e, r, he, hr, h, hs, plane_orthogonal e he, ?_, ?_⟩
  · rw [h]
    exact plane_rotation e r C he ha hc'
  · rw [h]
    exact plane_mass e r μ C m he ha hc' hm hb'

end Nilpotent.Check
