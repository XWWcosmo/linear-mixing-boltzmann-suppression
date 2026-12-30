import Nilpotent.Ladder

/-! (2.4) at a fixed real Fourier mode: identities on every number coefficient. -/
noncomputable section
namespace Nilpotent.Many
open Complex Matrix
variable {ι : Type*} [DecidableEq ι]

def op (a b : ℂ) (i : ι) (f : State ι) : State ι :=
  fun n => a * ann i f n + b * cre i f n

theorem twice (a b c d : ℂ) (i j : ι) (f : State ι) (n : ι → ℕ) :
    op a b i (op c d j f) n = a*c*ann i (ann j f) n + a*d*ann i (cre j f) n +
      b*c*cre i (ann j f) n + b*d*cre i (cre j f) n := by
  simp only [op,ann,cre]
  ring

def Q (k : ℝ) := @op ι _ (1/↑(Real.sqrt (2*k))) (1/↑(Real.sqrt (2*k)))
def P (k : ℝ) := @op ι _ (-I*k/↑(Real.sqrt (2*k))) (I*k/↑(Real.sqrt (2*k)))

variable {k : ℝ} (hk : 0 < k)
include hk
private theorem r2 : (↑(Real.sqrt (2*k)):ℂ)^2 = 2*k := by
  rw [← ofReal_pow,Real.sq_sqrt (by positivity)];push_cast;rfl

theorem diagonal_term (i : ι) (f : State ι) (n : ι → ℕ)
    (he : ann i (cre i f) - cre i (ann i f) = f) :
    (P k i (P k i f) n + (k:ℂ)^2 * Q k i (Q k i f) n)/2 =
      k * (cre i (ann i f) n + f n/2) := by
  have e : ann i (cre i f) n = f n + cre i (ann i f) n :=
    sub_eq_iff_eq_add.mp (congrFun he n)
  have hn : (↑(Real.sqrt (2*k)):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [P,Q,twice,twice,e]
  field_simp
  rw [r2 hk]
  ring_nf
  simp only [I_sq]
  ring

theorem cross_term (i j : ι) (f : State ι) (n : ι → ℕ)
    (ha : ann i (ann j f) = ann j (ann i f))
    (hc : cre i (cre j f) = cre j (cre i f))
    (he : ann i (cre j f) = cre j (ann i f))
    (he' : ann j (cre i f) = cre i (ann j f)) :
    P k i (Q k j f) n - P k j (Q k i f) n =
      I * (cre i (ann j f) n - cre j (ann i f) n) := by
  have hn : (↑(Real.sqrt (2*k)):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  rw [P,Q,twice,twice,ha,hc,he,he']
  field_simp
  rw [r2 hk]
  ring

variable [Fintype ι]
theorem ordering (A : Matrix ι ι ℝ) (ha : Aᵀ = -A) (a : ℝ) (f : State ι) (n : ι → ℕ) :
    (∑ i, (P k i (P k i f) n + (k:ℂ)^2 * Q k i (Q k i f) n)/2) -
      a * (∑ i, ∑ j, (A i j:ℂ) * P k i (Q k j f) n) =
    (k:ℂ) * ((∑ i, cre i (ann i f) n) + (Fintype.card ι:ℂ)/2 * f n) -
      I*a*(∑ i, ∑ j, (A i j:ℂ) * cre i (ann j f) n) := by
  have skew (i j) : A j i = -A i j := congrFun (congrFun ha i) j
  have e (i j : ι) :
      P k i (Q k j f) n - P k j (Q k i f) n =
      I * (cre i (ann j f) n - cre j (ann i f) n) := by
    by_cases h : i=j
    · subst j;ring
    exact cross_term hk i j f n (aa i j f) (cc i j f)
      (sub_eq_zero.mp ((ac i j f).trans (ite_eq_right h)))
      (sub_eq_zero.mp ((ac j i f).trans (ite_eq_right (Ne.symm h))))
  have swap (g : ι → ι → ℂ) :
      (∑ i, ∑ j, (A i j:ℂ)*(g i j - g j i)) = 2 * (∑ i, ∑ j, (A i j:ℂ)*g i j) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f:=fun i j => (A i j:ℂ) * g j i)]
    have b (i j : ι) : (A j i:ℂ)*g i j = -((A i j:ℂ)*g i j) := by rw [skew,ofReal_neg,neg_mul]
    simp only [b,Finset.sum_neg_distrib];ring
  have rot := swap (fun i j => P k i (Q k j f) n)
  simp_rw [e,mul_left_comm (↑(A _ _):ℂ) I,← Finset.mul_sum] at rot
  rw [swap (fun i j => cre i (ann j f) n)] at rot
  have eq (i : ι) := diagonal_term hk i f n ((ac i i f).trans (ite_eq_left rfl))
  simp only [eq,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  linear_combination (a:ℂ)/2 * rot
end Nilpotent.Many
