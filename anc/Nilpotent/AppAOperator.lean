import Nilpotent.AppCOperator

/-! Appendix A. A general complex solution contracted with the quantised
field need not give a Hermitian observable. Its adjoint is verified between
all pairs of number states. The commutator holds on every number coefficient. -/
noncomputable section
namespace Nilpotent.AppA
open General Many Reflection Complex
open scoped ComplexConjugate
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A single occupation state, with arbitrary occupation in every channel. -/
def ket (m : ι → ℕ) : State ι := fun n => if n = m then 1 else 0

theorem ann_adjoint (i : ι) (m n : ι → ℕ) :
    conj (ann i (ket m) n) = cre i (ket n) m := by
  by_cases h : n + Pi.single i 1 = m
  · subst m
    have e : n + Pi.single i 1 - Pi.single i 1 = n := by
      funext j
      exact Nat.add_sub_cancel _ _
    simp [ann,cre,ket,e]
  by_cases he : m - Pi.single i 1 = n
  · have h0 : m i = 0 := by
      by_contra h'
      apply h
      rw [← he]
      funext j
      apply Nat.sub_add_cancel
      by_cases hj : j=i
      · subst j
        simpa using Nat.one_le_iff_ne_zero.mpr h'
      simp [Pi.single_eq_of_ne hj]
    simp [ann,cre,ket,h,h0]
  simp [ann,cre,ket,h,he]

theorem cre_adjoint (i : ι) (m n : ι → ℕ) :
    conj (cre i (ket m) n) = ann i (ket n) m := by
  rw [← ann_adjoint,starRingEnd_self_apply]


def combo (a b : ι → ℂ) (f : State ι) : State ι :=
  fun n => ∑ i, op (a i) (b i) i f n

def adjoint (a b : ι → ℂ) := combo (star b) (star a)

theorem combo_adjoint (a b : ι → ℂ) (m n : ι → ℕ) :
    conj (combo a b (ket m) n) = adjoint a b (ket n) m := by
  simp only [adjoint,combo,op,map_sum,map_add,map_mul,ann_adjoint,cre_adjoint,
    Pi.star_apply,star_def,add_comm]

theorem combo_twice (a b c d : ι → ℂ) (f : State ι) (n : ι → ℕ) :
    combo a b (combo c d f) n = ∑ i, ∑ j, op (a i) (b i) i (op (c j) (d j) j f) n := by
  simp only [combo,op,ann,cre,Finset.mul_sum,← Finset.sum_add_distrib]

theorem combo_comm (a b : ι → ℂ) (f : State ι) :
    combo a b (adjoint a b f) - adjoint a b (combo a b f) =
      (↑(mass a - mass b) : ℂ) • f := by
  funext n
  rw [Pi.sub_apply,adjoint,combo_twice,combo_twice]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [ofReal_sub,← innerRow_self,← innerRow_self]
  simp only [← Finset.sum_sub_distrib,op_comm,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,Pi.smul_apply,smul_eq_mul,innerRow_sum,Finset.mul_sum,Pi.star_apply,star_def,
    mul_comm]

/-- Coefficients of the annihilation and creation operators in (x, Φ). -/
def annRow (u : ι → V ι) (x : V ι) (i : ι) := I * W (star x) (u i)
def creRow (u : ι → V ι) (x : V ι) (i : ι) := I * W (star x) (star (u i))
def pairedField (u : ι → V ι) (x : V ι) := combo (annRow u x) (creRow u x)
def pairedAdjoint (u : ι → V ι) (x : V ι) := adjoint (annRow u x) (creRow u x)

theorem paired_adjoint (u : ι → V ι) (x : V ι) (m n : ι → ℕ) :
    conj (pairedField u x (ket m) n) = pairedAdjoint u x (ket n) m :=
  combo_adjoint _ _ _ _

variable (u : ι → V ι)
    (hx : ∀ i j, W (u i) (u j) = 0)
    (hy : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)

include hx hy
/-- The canonical commutator for an arbitrary complex solution. -/
theorem paired_commutator (x : V ι) (f : State ι) :
    pairedField u x (pairedAdjoint u x f) - pairedAdjoint u x (pairedField u x f) =
      (I * W (star x) x) • f := by
  have h := symplectic_identity u hx hy (star x) x
  rw [star_star,innerRow_self,innerRow_self,← ofReal_sub] at h
  rw [pairedField,pairedAdjoint,combo_comm,h]
  have ha : mass (annRow u x) = mass (readout (star x) u) := by
    simp [mass,annRow,readout]
  have hb : mass (creRow u x) = mass (readout x u) := by
    simp only [mass,creRow,readout,W_star,norm_mul,norm_I,one_mul,norm_conj]
  rw [ha,hb]

omit hx hy [DecidableEq ι] in
theorem row_factor (F : V ι) (ε : ℝ) (hε : ε ≠ 0) :
    annRow u (star F) = (ε:ℂ) • proj F u ε ∧
    creRow u (star F) = (ε:ℂ) • star (dual F u ε) := by
  have he : (ε:ℂ) ≠ 0 := ofReal_ne_zero.mpr hε
  constructor <;> funext i
  · simp only [annRow,star_star,proj,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  · simp only [creRow,star_star,dual,Pi.smul_apply,smul_eq_mul,Pi.star_apply,
      star_def,map_div₀,map_mul,conj_I,conj_ofReal,← W_star,star_star]
    field_simp
    ring_nf
    rw [I_sq]
    ring

omit hx hy in
/-- The actual heavy-branch projection is N times the Bogoliubov
combination with rows α and β*. -/
theorem heavy_projection (F : V ι) (ε : ℝ) (hε : ε ≠ 0) (f : State ι) :
    pairedField u (star F) f =
      (ε:ℂ) • combo (proj F u ε) (star (dual F u ε)) f := by
  obtain ⟨ha,hb⟩ := row_factor u F ε hε
  rw [pairedField,ha,hb]
  funext n
  simp only [combo,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [op]
  ring

/-- Comparing the two evaluations of the operator commutator on any
nonzero occupation coefficient fixes the difference of the row norms. -/
theorem operator_row_norm (F : V ι) (ε : ℝ) (he : ε = 1 ∨ ε = -1)
    (hn : W F (star F) = -I * ε) :
    mass (proj F u ε) - mass (dual F u ε) = ε := by
  have hε : ε ≠ 0 := by rcases he with rfl|rfl <;> norm_num
  obtain ⟨ha,hb⟩ := row_factor u F ε hε
  have h := paired_commutator u hx hy (star F) (vac (ι := ι))
  rw [pairedField,pairedAdjoint,combo_comm,star_star,hn,← mul_assoc,mul_neg,
    I_mul_I,neg_neg,one_mul,ha,hb] at h
  have he' : ‖(ε:ℂ)‖ = 1 := by rcases he with rfl|rfl <;> simp
  have hβ : mass (star (dual F u ε)) = mass (dual F u ε) := by simp [mass]
  have h' := congrFun h 0
  simp only [mass_smul,he',one_pow,one_mul,hβ,Pi.smul_apply,smul_eq_mul,vac,
    ite_true,mul_one] at h'
  exact ofReal_injective h'

theorem bogoliubov_commutator (F : V ι) (ε : ℝ) (he : ε = 1 ∨ ε = -1)
    (hn : W F (star F) = -I * ε) (f : State ι) :
    let α := proj F u ε
    let β := dual F u ε
    combo α (star β) (adjoint α (star β) f) -
      adjoint α (star β) (combo α (star β) f) = (ε:ℂ) • f := by
  intro α β
  have hβ : mass (star β) = mass β := by simp [mass]
  rw [combo_comm,hβ,operator_row_norm u hx hy F ε he hn]

end Nilpotent.AppA
