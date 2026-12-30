import Nilpotent.Channels
import Nilpotent.Monodromy
noncomputable section
namespace Nilpotent.Channels
open Complex Matrix General Filter
open scoped Topology ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A M G : Matrix ι ι ℝ}
variable {d ν : ι → ℝ} {L U : Matrix ι ι ℂ}

omit [Fintype ι] in
theorem same_block (hd : ∀ i, 0 < d i) (hu : Normal.block d ν U) :
    Normal.block (signed d) (ν ∘ idx) (B d U) := by
  intro i j h
  have hn : (signed d i : ℂ) ≠ 0 := by
    cases i <;> simp [signed,(hd _).ne']
  rw [B,of_apply,← h,div_self hn,show (1+1:ℂ)=2 by norm_num,mul_div_cancel_right₀ _ (by norm_num)]
  cases i with
  | inl i =>
    cases j with
    | inl j => simpa [idx,Normal.D,diagonal_apply] using hu i j h
    | inr j => simp [signed] at h; linarith [hd i,hd j]
  | inr i =>
    cases j with
    | inl j => simp [signed] at h; linarith [hd i,hd j]
    | inr j =>
      simp [signed] at h
      simpa [idx,Normal.D,diagonal_apply] using hu i j h

omit [Fintype ι] [DecidableEq ι] in
theorem component_zero (hd : ∀ i, 0 < d i) {q r : ι → ℂ}
    (hz : component d q r = 0) : q = 0 ∧ r = 0 := by
  have h (i : ι) : q i = 0 ∧ r i = 0 := by
    have a := congrFun hz (.inl i)
    have b := congrFun hz (.inr i)
    simp [component,idx,signed] at a b
    have hn := ofReal_ne_zero.mpr (hd i).ne'
    constructor
    · linear_combination (a+b)/2
    · have t : r i / (I*d i) = 0 := by linear_combination (a-b)/2
      exact (div_eq_zero_iff.mp t).resolve_right (mul_ne_zero I_ne_zero hn)
  exact ⟨funext fun i => (h i).1,funext fun i => (h i).2⟩

theorem injective (f : Flow A M G) (ha : Aᵀ = -A) (hm : Mᵀ = M) (hg : Gᵀ = G)
    (hd : ∀ i, 0 < d i) (hl : Lᴴ * L = 1) (t : ℝ) (ht : 0 < t) :
    Function.Injective (X f d L t) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨a,b⟩ := component_zero hd
    (q:=L *ᵥ f.q x t) (r:=L *ᵥ f.r x t) hx
  have h {q : ι → ℂ} (h0 : L *ᵥ q = 0) : q = 0 := by
    simpa [mulVec_mulVec,hl] using congrArg (Lᴴ *ᵥ ·) h0
  apply (f.bijective ha hm hg (Incoming.τ t)).1
  rw [f.reconstruct x (ofReal_ne_zero.mpr ht.ne'),h a,h b]
  simp

omit [DecidableEq ι] in
theorem size : Module.finrank ℂ (V ι) = Fintype.card (ι ⊕ ι) := by
  simp [V,Module.finrank_prod]

def input (d : ι → ℝ) (i : ι) : ι ⊕ ι → ℂ :=
  Pi.single (.inl i) (1/↑(Real.sqrt (2*d i)))

def incident (d ν : ι → ℝ) (i : ι) (t : ℝ) :=
  exp (I*d i*t-I*ν i*↑(-Real.log t)) * (1/↑(Real.sqrt (2*d i)))

omit [Fintype ι] [DecidableEq ι] in
theorem incident_norm (d ν : ι → ℝ) (i : ι) (t : ℝ) :
    ‖incident d ν i t‖ = 1/Real.sqrt (2*d i) := by
  simp [incident,norm_exp,Real.norm_of_nonneg (Real.sqrt_nonneg _)]

omit [Fintype ι] in
theorem support (d : ι → ℝ) (i : ι) (j : ι ⊕ ι) (h : signed d j ≠ d i) : input d i j = 0 :=
  Pi.single_eq_of_ne (by rintro rfl;exact h rfl) _

omit [Fintype ι] in
theorem incident_eq (d ν : ι → ℝ) (i : ι) {t : ℝ} (ht : 0 < t) (j : ι ⊕ ι) :
    exp (I*signed d j*t-I*(ν ∘ idx) j*Incoming.τ t) * input d i j =
      (Pi.single (.inl i) (incident d ν i t) : ι ⊕ ι → ℂ) j := by
  by_cases h : j = Sum.inl i
  · subst j; simp [input,signed,idx,Incoming.τpos ht,incident]
  simp [input,h]
end Nilpotent.Channels
