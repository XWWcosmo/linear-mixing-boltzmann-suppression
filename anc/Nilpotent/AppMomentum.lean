import Nilpotent.AppAOperator

/-! Appendices A and C in the plane-wave basis. At k ≠ 0 the two summands
of ι ⊕ ι label independent oscillators of momentum k and -k. -/
noncomputable section
namespace Nilpotent.Momentum
open General Many Reflection Complex AppA
open scoped ComplexConjugate
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

abbrev States (ι : Type*) := State (ι ⊕ ι)

def plus (a b : ι → ℂ) := combo (Sum.elim a (0 : ι → ℂ)) (Sum.elim (0 : ι → ℂ) b)
def minus (a b : ι → ℂ) := combo (Sum.elim (0 : ι → ℂ) a) (Sum.elim b (0 : ι → ℂ))

theorem plus_apply (a b : ι → ℂ) (f : States ι) (n : ι ⊕ ι → ℕ) :
    plus a b f n = ∑ i, (a i * ann (.inl i) f n + b i * cre (.inr i) f n) := by
  simp [plus,combo,Fintype.sum_sum_type,op,Finset.sum_add_distrib]

theorem minus_apply (a b : ι → ℂ) (f : States ι) (n : ι ⊕ ι → ℕ) :
    minus a b f n = ∑ i, (a i * ann (.inr i) f n + b i * cre (.inl i) f n) := by
  simp [minus,combo,Fintype.sum_sum_type,op,Finset.sum_add_distrib,add_comm]

theorem plane_adjoint (a b : ι → ℂ) (m n : ι ⊕ ι → ℕ) :
    conj (plus a b (ket m) n) = minus (star b) (star a) (ket n) m := by
  simp only [plus_apply,minus_apply,map_sum,map_add,map_mul,ann_adjoint,cre_adjoint,
    Pi.star_apply,star_def,add_comm]

/-- The CCR between opposite momenta, after removing the common delta function. -/
theorem opposite (a b c d : ι → ℂ) (f : States ι) :
    plus a b (minus c d f) - minus c d (plus a b f) =
      ((∑ i, a i * d i) - ∑ i, c i * b i) • f := by
  funext n
  rw [Pi.sub_apply,plus,minus,combo_twice,combo_twice]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib,op_comm,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,Pi.smul_apply,smul_eq_mul]
  rw [Fintype.sum_sum_type]
  simp [Finset.sum_mul,sub_eq_add_neg,add_mul,Finset.sum_add_distrib]

theorem plane_comm (a b : ι → ℂ) (f : States ι) :
    plus a b (minus (star b) (star a) f) - minus (star b) (star a) (plus a b f) =
      (↑(mass a - mass b):ℂ) • f := by
  rw [opposite,ofReal_sub,← innerRow_self,← innerRow_self,innerRow_sum,innerRow_sum]
  simp only [Pi.star_apply,star_def,mul_comm]

variable (u : ι → V ι)
    (hx : ∀ i j, W (u i) (u j) = 0)
    (hy : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)

/-- The heavy projection with b_{k,i} and b†_{-k,i} in separate slots. -/
theorem projection (F : V ι) (ε : ℝ) (he : ε ≠ 0) (f : States ι) :
    plus (annRow u (star F)) (creRow u (star F)) f =
      (ε:ℂ) • plus (proj F u ε) (star (dual F u ε)) f := by
  obtain ⟨ha,hb⟩ := row_factor u F ε he
  rw [ha,hb]
  funext n
  simp only [plus_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

include hx hy
theorem paired (x : V ι) (f : States ι) :
    let a := annRow u x
    let b := creRow u x
    plus a b (minus (star b) (star a) f) - minus (star b) (star a) (plus a b f) =
      (I * W (star x) x) • f := by
  intro a b
  have h := paired_commutator u hx hy x (vac (ι := ι))
  rw [pairedField,pairedAdjoint,combo_comm] at h
  have hs := congrFun h 0
  simp only [Pi.smul_apply,smul_eq_mul,vac,ite_true,mul_one] at hs
  rw [plane_comm,hs]

theorem heavy (F : V ι) (ε : ℝ) (he : ε = 1 ∨ ε = -1)
    (hn : W F (star F) = -I * ε) (f : States ι) :
    let α := proj F u ε
    let β := dual F u ε
    plus α (star β) (minus β (star α) f) - minus β (star α) (plus α (star β) f) =
      (ε:ℂ) • f := by
  intro α β
  have h := plane_comm α (star β) f
  rw [star_star,show mass (star β) = mass β by simp [mass],operator_row_norm u hx hy F ε he hn] at h
  exact h

/-- [φ_k(0), O_{-k}(z)]' on an arbitrary joint occupation state. -/
theorem clock_probe {P C : V ι} (hp : star P = P) (hP : P ≠ 0) (hc : star C = C)
    (a : ι → ℂ) (hY : ∀ i, W P (u i - a i • C) = 0)
    (L : V ι →ₗ[ℂ] ℂ) (hr : ∀ x, L (star x) = conj (L x)) (f : States ι) :
    let b := fun i => L (u i)
    plus a (star a) (minus b (star b) f) - minus b (star b) (plus a (star a) f) =
      (-I * L P / W P C) • f := by
  intro b
  obtain ⟨hd,he⟩ := AppC.clock_row u hx hy hp hP a hY
  have h : innerRow a b - innerRow b a = -I * L P / W P C := by
    rw [he]
    exact AppC.real_probe u hx hy hp hc hd L hr
  rw [opposite,← h,innerRow_sum,innerRow_sum]
  simp only [Pi.star_apply,star_def]
end Nilpotent.Momentum
