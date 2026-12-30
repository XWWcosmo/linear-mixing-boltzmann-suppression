import Nilpotent.CheckReduction
import Nilpotent.CheckPair

/-! Sharpness of the full bound for an embedded pair. -/
noncomputable section
namespace Nilpotent.Check
open Complex Matrix General General.Even Reflection Channels Filter PairFamily
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The residue of the projected BD columns is fixed by the singular
value of the two-dimensional block. Equality with the full envelope is
equivalent to that block carrying the largest singular value. -/
theorem block_saturation (ρ : ι → ℝ) {μ : ℝ} (C m : Matrix ι ι ℝ)
    (hρ : ρ ≠ 0) (hμ : 0 < μ) (ha : Cᵀ = -C) (hc : C *ᵥ ρ = 0)
    (hm : mᵀ = m) (hb : m *ᵥ ρ = (μ^2+9/4-ρ ⬝ᵥ ρ) • ρ)
    (u : Vacuum (Action.A (Model.mixing ρ C))
      (massShift (Model.mixing ρ C) (Model.bare m)) 1) :
    ∃ (e : ι → ℝ) (r : ℝ) (v : Vacuum (PairFamily.A r) (M r μ) 1)
      (b : Result v μ (mode r μ 0) (mode r μ 2)) (S : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ),
      e ⬝ᵥ e = 1 ∧ 0 < r ∧ ρ = r • e ∧
      reflects (fun i => u.f.E (Action.anti _) (massShift_symm _
        (Model.bare_symm _ hm)) transpose_one 0 (u.u i)) S ∧
      let cols := fun i => project (plane e) (u.u i)
      let n := fun i => W (cseries (-3/2) b.p 0) (cols i)
      let a := fun i => W (cseries (I*μ) b.w 0) (cols i) / (-I*b.ε)
      let s := Real.sqrt (upper b.S)
      Reflection.mass n = 1 ∧
      2 * ‖(b.w 0).1 1 * innerRow n a‖^2 =
        (s - 1/s)^2 / (2*μ*Real.sinh (2*Real.pi*μ)) ∧
      (‖innerRow n a‖^2 = 2 * Real.sinh (Real.pi * singularShift S)^2 /
        Real.sinh (2*Real.pi*μ) ↔ s = Real.sqrt (upper S)) := by
  obtain ⟨e,r,v,he,hr,hρe,⟨b⟩,hcov,_⟩ := closed_pair ρ C m hρ hμ ha hc hm hb u
  obtain ⟨S,hS,hinv,_⟩ :=
    u.reflection (Action.anti _) (massShift_symm _ (Model.bare_symm _ hm)) transpose_one
  refine ⟨e,r,v,b,S,he,hr,hρe,hS,?_⟩
  intro cols n a s
  let P := cseries (-3/2) b.p 0
  let F := cseries (I*μ) b.w 0
  have hn : Reflection.mass n = 1 := by
    have h : innerRow n n = innerRow (readout P v.u) (readout P v.u) := hcov (form P) (form P)
    rw [innerRow_self,innerRow_self,b.unit] at h
    exact ofReal_injective h
  have heq : innerRow n a = innerRow (readout P v.u) (proj F v.u b.ε) := by
    have h := hcov (form P) ((-I * b.ε)⁻¹ • form F)
    simpa only [LinearMap.smul_apply,smul_eq_mul,mul_comm ((-I * b.ε)⁻¹),← div_eq_mul_inv]
      using! h
  have hnorm := pair_exact hμ b
  obtain ⟨hs,_,hs'⟩ := actual_max b.involutive
  obtain ⟨ht,_,ht'⟩ := actual_max hinv
  have hd := Real.sinh_pos_iff.mpr (show 0 < 2*Real.pi*μ by positivity)
  have hz : ‖innerRow n a‖^2 =
      2 * Real.sinh (Real.log s)^2 / Real.sinh (2*Real.pi*μ) := by
    rw [heq,show Real.log s = _ from hs']
    exact hnorm
  refine ⟨hn,?_,?_⟩
  · have hq := (PairFamily.normalized hμ b).2
    have hw : (b.w 0).1 1 = ofReal (b.a*(4*μ^2+9)) := by simp [b.start,mode]
    have hw' : (b.a*(4*μ^2+9))^2 = 1/(2*μ) :=
      (eq_div_iff (by positivity)).mpr (by linarith)
    have hlog : Real.sinh (Real.log s) = (s - 1/s)/2 := by
      rw [Real.sinh_eq,Real.exp_neg,Real.exp_log (zero_lt_one.trans_le hs),one_div]
    rw [norm_mul,mul_pow,hw,norm_real,Real.norm_eq_abs,sq_abs,hw',hz,hlog]
    field_simp
  · rw [hz,←ht',div_left_inj₀ hd.ne',mul_right_inj' (by norm_num : (2:ℝ) ≠ 0)]
    exact Response.saturation_iff ht hs

end Nilpotent.Check
