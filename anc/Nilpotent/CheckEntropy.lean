import Nilpotent.AppABridge

/-! Appendix A.2 in units H = 1.  The field in the signed norm is the
conjugate of the leading Frobenius mode, so its rescaled time exponent
is −iμ.  Eliminate the momentum before restricting to the entropy block. -/
noncomputable section
namespace Nilpotent.AppA
open Matrix Complex General Channels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem shifted_matrix (B m : Matrix ι ι ℝ) :
    (massShift B m).map ofReal =
      m.map ofReal + (3/2 : ℂ) • (B.map ofReal + Bᵀ.map ofReal)
        - (9/4 : ℂ) • 1 - (Action.A B).map ofReal * (Action.A B).map ofReal := by
  have hm : (Action.A B * Action.A B).map ofReal =
      (Action.A B).map ofReal * (Action.A B).map ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [massShift, Action.completed, Action.anti, neg_mul, ← hm]
  ext i j
  by_cases h : i = j <;> simp [Action.mBulk, Action.S, h] <;> ring

private theorem eliminate (B m : Matrix ι ι ℝ) (t : ℂ) (x : V ι)
    (he : t • x = mainOp (Action.A B) (massShift B m) x) :
    (t^2 - 9/4) • x.1 + m.map ofReal *ᵥ x.1 +
      (3/2 + t) • (B.map ofReal *ᵥ x.1) +
      (3/2 - t) • (Bᵀ.map ofReal *ᵥ x.1) = 0 := by
  have hq : t • x.1 = x.2 - (Action.A B).map ofReal *ᵥ x.1 := congrArg Prod.fst he
  have hp : t • x.2 = -((Action.A B).map ofReal *ᵥ x.2)
      - (massShift B m).map ofReal *ᵥ x.1 := congrArg Prod.snd he
  have ha : (Action.A B).map ofReal = (1/2 : ℂ) • (B.map ofReal - Bᵀ.map ofReal) := by
    ext i j
    simp [Action.A]
  rw [← eq_sub_iff_add_eq.mp hq, shifted_matrix, sub_mulVec, sub_mulVec,
    add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_smul] at hp
  simp only [ha, smul_mulVec, sub_mulVec, add_mulVec, smul_add] at hp
  funext i
  replace hp := congrFun hp i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
    smul_eq_mul] at hp ⊢
  linear_combination hp

theorem entropy_from_leading (ρ : ι → ℝ) (C m : Matrix ι ι ℝ) (ha : Cᵀ = -C)
    {μ ε : ℝ} {z : V (Unit ⊕ ι)}
    (he : (I*μ) • z = mainOp (Action.A (Model.mixing ρ C))
      (massShift (Model.mixing ρ C) (Model.bare m)) z)
    (hn : W z (star z) = -I*ε) :
    (fun i => (ρ i : ℂ)) ⬝ᵥ (vector z ∘ Sum.inr) =
        ((3/2 : ℂ) + I*μ) * vector z (.inl ()) ∧
    Response.Mode (m + vecMulVec ρ ρ - (9/4 : ℝ) • 1) C μ (vector z ∘ Sum.inr) ∧
    Response.form μ C (vector z ∘ Sum.inr) = ↑ε := by
  let B := Model.mixing ρ C
  let x : V (Unit ⊕ ι) := (Real.sqrt 2 : ℂ) • star z
  have hx : (-(I*μ)) • x = mainOp (Action.A B) (massShift B (Model.bare m)) x := by
    unfold x B
    rw [map_smul, ← real_main, ← he, star_smul, smul_comm]
    simp
  have h := eliminate B (Model.bare m) _ x hx
  change ((-(I*μ))^2 - 9/4) • vector z + (Model.bare m).map ofReal *ᵥ vector z +
    (3/2 + -(I*μ)) • (B.map ofReal *ᵥ vector z) +
    (3/2 - -(I*μ)) • (Bᵀ.map ofReal *ᵥ vector z) = 0 at h
  rw [neg_sq, mul_pow, I_sq, neg_one_mul] at h
  let y := vector z ∘ Sum.inr
  let c := vector z (.inl ())
  let r := fun i => (ρ i : ℂ)
  have hq : r ⬝ᵥ y = ((3/2 : ℂ) + I*μ) * c := by
    have h₀ := congrFun h (.inl ())
    simp [B, Model.mixing, Model.bare, mulVec, dotProduct, Fintype.sum_sum_type] at h₀
    have hne : (3/2 : ℂ) - I*μ ≠ 0 := by
      intro e
      have := congrArg Complex.re e
      norm_num at this
    apply mul_left_cancel₀ hne
    simp only [r, y, c, dotProduct, Function.comp_apply]
    linear_combination h₀ + (μ:ℂ)^2 * vector z (.inl ()) * I_sq
  refine ⟨hq, ?_, response_from_charge ρ ha he hn (b:=3/2) (by push_cast; exact hq)⟩
  have heq : (m + vecMulVec ρ ρ - (9/4 : ℝ) • 1).map ofReal =
      m.map ofReal + vecMulVec r r - (9/4 : ℂ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [r, vecMulVec_apply, h]
  have hr : vecMulVec r r *ᵥ y = (r ⬝ᵥ y) • r := by
    rw [vecMulVec_mulVec]
    funext i
    exact mul_comm _ _
  change Response.Mode _ _ _ y
  rw [Response.Mode, heq, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, hr, hq]
  funext i
  have hi := congrFun h (.inr i)
  have hs (j : ι) : C j i = -C i j := congrFun (congrFun ha i) j
  simp [B, Model.mixing, Model.bare, mulVec, dotProduct, Fintype.sum_sum_type, hs] at hi
  simp [r, y, c, mulVec, dotProduct]
  linear_combination hi

end Nilpotent.AppA
