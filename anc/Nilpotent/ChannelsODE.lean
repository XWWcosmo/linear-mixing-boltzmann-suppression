import Nilpotent.Channels
import Nilpotent.Normal

/-! # Exact reduction to incoming and outgoing speed channels -/
noncomputable section
namespace Nilpotent.Channels
open Matrix Complex General
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A M G : Matrix ι ι ℝ} {d : ι → ℝ} {L U N : Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
private theorem sn (hd : ∀ i, 0 < d i) (j : ι ⊕ ι) : (signed d j : ℂ) ≠ 0 := by
  cases j <;> simp [signed,(hd _).ne']

omit [DecidableEq ι] in
theorem component_B (hd : ∀ i, 0 < d i) (U : Matrix ι ι ℂ) (q r : ι → ℂ) (j : ι ⊕ ι) :
    (B d U *ᵥ component d q r) j = component d (U *ᵥ q) (U *ᵥ r) j := by
  change (∑ k, B d U j k * component d q r k) =
    ((∑ i, U (idx j) i * q i) + (∑ i, U (idx j) i * r i)/(I*signed d j))/2
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := ofReal_ne_zero.mpr (hd i).ne'
  have hj := sn hd j
  simp only [B,component,Matrix.of_apply,show idx (Sum.inl i) = i by rfl,
    show idx (Sum.inr i) = i by rfl,show signed d (Sum.inl i) = d i by rfl,
    show signed d (Sum.inr i) = -d i by rfl,Complex.ofReal_neg,mul_neg,div_neg]
  field_simp [I_ne_zero]
  ring

omit [DecidableEq ι] in
theorem component_C (d : ι → ℝ) (N : Matrix ι ι ℂ) (q r : ι → ℂ) (j : ι ⊕ ι) :
    (C d N *ᵥ component d q r) j = -(N *ᵥ q) (idx j) / (2*I*signed d j) := by
  change (∑ k, C d N j k * component d q r k) =
    -(∑ i, N (idx j) i * q i)/(2*I*signed d j)
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib,← Finset.sum_neg_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [C,component,Matrix.of_apply,show idx (Sum.inl i) = i by rfl,
    show idx (Sum.inr i) = i by rfl,show signed d (Sum.inl i) = d i by rfl,
    show signed d (Sum.inr i) = -d i by rfl,Complex.ofReal_neg, mul_neg,div_neg]
  ring

omit [DecidableEq ι] in
private theorem md (L : Matrix ι ι ℂ) {f : ℂ → ι → ℂ} {x : ι → ℂ} {z : ℂ}
    (h : HasDerivAt f x z) : HasDerivAt (fun w => L *ᵥ f w) (L *ᵥ x) z :=
  L.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z h

private theorem reduced (hd : ∀ i, 0 < d i)
    {q r : ℂ → ι → ℂ} {z : ℂ}
    (hq : HasDerivAt q (r z + z⁻¹ • (U *ᵥ q z)) z)
    (hr : HasDerivAt r (-(diagonal (fun i => (d i:ℂ)^2) *ᵥ q z) +
      z⁻¹ • (U *ᵥ r z) - (z⁻¹)^2 • (N *ᵥ q z)) z) :
    let X := fun w => component d (q w) (r w)
    HasDerivAt X (Normal.D (signed d) *ᵥ X z + z⁻¹ • B d U *ᵥ X z +
      (z⁻¹)^2 • C d N *ᵥ X z) z := by
  intro X
  rw [hasDerivAt_pi]
  intro j
  apply (((hasDerivAt_pi.mp hq (idx j)).add
    ((hasDerivAt_pi.mp hr (idx j)).div_const (I*signed d j))).div_const 2).congr_deriv
  have hsq : (d (idx j):ℂ)^2 = (signed d j:ℂ)^2 := by cases j <;> simp [idx,signed]
  have hn := sn hd j
  simp only [X,Normal.D,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,
    mulVec_diagonal,component_B hd,component_C,hsq]
  unfold component
  have hl : (I * signed d j)^2 = -(signed d j:ℂ)^2 := by rw [mul_pow,I_sq,neg_one_mul]
  rw [← neg_mul,hl.symm]
  field_simp [I_ne_zero]
  ring

theorem solve (f : Flow A M G)
    (hd : ∀ i, 0 < d i)
    (hG : L * G.map ofReal = diagonal (fun i => (d i:ℂ)^2) * L)
    (hA : L * A.map ofReal = U * L)
    (hM : L * (M.map ofReal + (1/4:ℂ) • (1:Matrix ι ι ℂ)) = N * L) (x : V ι) :
    Normal.Sol (signed d) (B d U) (C d N) (fun z => X f d L z x) := by
  intro z hz
  have hq := md L (f.dq x hz)
  have hr := md L (f.dr x hz)
  have h₁ (v : ι → ℂ) : L *ᵥ (M.map ofReal *ᵥ v + (1/4:ℂ) • v) = N *ᵥ L *ᵥ v := by
    rw [mulVec_mulVec,← hM,← mulVec_mulVec,add_mulVec,smul_mulVec,one_mulVec]
  rw [mulVec_add,mulVec_smul,mulVec_mulVec,hA,← mulVec_mulVec] at hq
  rw [mulVec_sub,mulVec_add,mulVec_neg,mulVec_smul,mulVec_smul,h₁,
    mulVec_mulVec,hG,← mulVec_mulVec,mulVec_mulVec _ L (A.map ofReal),hA,← mulVec_mulVec] at hr
  exact reduced hd hq hr

end Nilpotent.Channels
