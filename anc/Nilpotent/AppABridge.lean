import Nilpotent.AppAPair
import Nilpotent.ExclusionModel

/-! Appendix A.2. Removing the clock contribution to the canonical
quadratic form directly in the full field-space coordinates. -/
noncomputable section
namespace Nilpotent.AppA
open Complex Matrix General Reflection Channels Highest
open scoped ComplexConjugate

private theorem clock_cancel (μ b : ℝ) (c q : ℂ)
    (hq : q = (↑b + I*μ)*c) :
    (μ:ℂ)*(conj c*c) + (conj c*(I/2*q) + conj (I/2*q)*c) = 0 := by
  rw [hq];simp only [map_mul,map_add,map_div₀,conj_I,conj_ofReal,map_ofNat]
  linear_combination (μ * conj c * c) * I_sq

variable {ι : Type*} [Fintype ι] (ρ : ι → ℝ) {C : Matrix ι ι ℝ}
    {μ b : ℝ} {f : Unit ⊕ ι → ℂ}

private theorem row_pair (y : ι → ℂ) :
    ((Highest.row ρ) *ᵥ y) () = I/2 * ((fun i => (ρ i:ℂ)) ⬝ᵥ y) := by
  simp only [Highest.row,mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

private theorem block (f : Unit ⊕ ι → ℂ) :
    let c := f (.inl ())
    let y := f ∘ Sum.inr
    let q := (fun i => (ρ i:ℂ)) ⬝ᵥ y
    star f ⬝ᵥ (rotation (Highest.row ρ) (internal C) *ᵥ f) =
      (conj c * (I/2*q) + conj (I/2*q)*c) + star y ⬝ᵥ (I • (C.map ofReal *ᵥ y)) := by
  intro c y q
  have hb : star f = Sum.elim (star (f ∘ Sum.inl)) (star y) := by
    funext i;cases i <;> rfl
  rw [rotation,fromBlocks_mulVec,zero_mulVec,zero_add,hb,sumElim_dotProduct_sumElim,
      dotProduct_add,← add_assoc]
  have hh : star y ᵥ* (Highest.row ρ)ᴴ = star (Highest.row ρ *ᵥ y) := (star_mulVec _ _).symm
  have hk : internal C *ᵥ y = I • (C.map ofReal *ᵥ y) := smul_mulVec I (C.map ofReal) y
  change (star (f ∘ Sum.inl) ⬝ᵥ (Highest.row ρ *ᵥ y) +
      star y ⬝ᵥ ((Highest.row ρ)ᴴ *ᵥ (f ∘ Sum.inl))) + star y ⬝ᵥ (internal C *ᵥ y) = _
  rw [dotProduct_mulVec (star y),hh,hk]
  simp only [dotProduct,Fintype.sum_unique,Pi.star_apply,star_def]
  rw [row_pair]
  rfl

theorem charge_form
    (hq : (fun i => (ρ i:ℂ)) ⬝ᵥ (f ∘ Sum.inr) = ((b:ℂ) + I*μ) * f (.inl ())) :
    Response.form μ C (f ∘ Sum.inr) =
      (μ:ℂ)*↑(mass f) + star f ⬝ᵥ (rotation (Highest.row ρ) (internal C) *ᵥ f) := by
  have h := clock_cancel μ b (f (.inl ())) _ hq
  have he : (mass f:ℂ) = conj (f (.inl ()))*f (.inl ()) + star (f ∘ Sum.inr) ⬝ᵥ (f ∘ Sum.inr) := by
    rw [←innerRow_self,innerRow]
    simp [dotProduct,Fintype.sum_sum_type]
  rw [he,block ρ,Response.form,dotProduct_add,dotProduct_smul,smul_eq_mul]
  linear_combination -h

theorem response_from_charge {M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    (ha : Cᵀ = -C) {z : V (Unit ⊕ ι)} {ε : ℝ}
    (he : (I*μ) • z = mainOp (Action.A (Model.mixing ρ C)) M z)
    (hn : W z (star z) = -I*ε)
    (hq : (fun i => (ρ i:ℂ)) ⬝ᵥ (vector z ∘ Sum.inr) =
      ((b:ℂ) + I*μ) * vector z (.inl ())) :
    Response.form μ C (vector z ∘ Sum.inr) = ↑ε := by
  have h := field_norm (Action.anti _) he hn
  rw [Model.spin ρ C ha] at h
  have e := congrArg Complex.re (charge_form (C:=C) ρ hq)
  rw [Response.form_signed ha,Complex.ofReal_re,add_re,←ofReal_mul,ofReal_re] at e
  rw [Response.form_signed ha,e,h]


/-- Fin 2 convention of pair_from_modes, with the response evaluated on
the physical oscillator rather than supplied as an independent parameter. -/
theorem single_from_charge {M : Matrix (Fin 2) (Fin 2) ℝ} (r : ℝ)
    {z : V (Fin 2)} {ε : ℝ}
    (he : (I*μ) • z = mainOp !![0,r/2;-r/2,0] M z)
    (hn : W z (star z) = -I*ε)
    (hq : (r:ℂ) * vector z 1 = ((b:ℂ) + I*μ) * vector z 0) :
    Response.form μ 0 (fun _ : Unit => vector z 1) = ↑ε := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0,r/2;-r/2,0]
  have ha : Bᵀ = -B := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [B,neg_div]
  have h := field_norm ha he hn
  have e := clock_cancel μ b (vector z 0) _ hq
  have ht : (μ:ℂ)*↑(mass (vector z)) + star (vector z) ⬝ᵥ ((I • B.map ofReal) *ᵥ vector z) =
      Response.form μ 0 (fun _ : Unit => vector z 1) := by
    rw [←innerRow_self,innerRow]
    simp only [dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      mulVec, Pi.star_apply,star_def, Response.form, zero_mulVec,Matrix.map_zero _ ofReal_zero,
      smul_zero,add_zero,Fintype.sum_unique,B]
    simp [map_ofNat] at e ⊢
    linear_combination e
  replace ht := congrArg Complex.re ht
  have h0 : (0 : Matrix Unit Unit ℝ)ᵀ = -0 := by simp
  rw [Response.form_signed h0,Complex.ofReal_re,add_re,←ofReal_mul,ofReal_re,h] at ht
  rw [Response.form_signed h0,←ht]
end Nilpotent.AppA
