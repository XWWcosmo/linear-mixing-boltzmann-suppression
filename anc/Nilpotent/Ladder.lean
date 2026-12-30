import Nilpotent.ManyFock

/-! # Canonical commutators on occupation-number coefficients
The zero-occupation case is evaluated separately to justify the
truncated subtraction of natural numbers in the creation operator.
-/
noncomputable section
namespace Nilpotent.Many
open Complex
variable {ι : Type*} [DecidableEq ι]

theorem aa (i j : ι) (f : State ι) : ann i (ann j f) = ann j (ann i f) := by
  by_cases e : i = j
  · subst i; rfl
  funext n
  simp only [ann,Pi.add_apply,Pi.single_eq_of_ne e,Pi.single_eq_of_ne (Ne.symm e),add_zero]
  rw [add_right_comm n, mul_left_comm]

theorem cc (i j : ι) (f : State ι) : cre i (cre j f) = cre j (cre i f) := by
  by_cases e : i = j
  · subst i; rfl
  funext n
  have h : n - Pi.single i 1 - Pi.single j 1 = n - Pi.single j 1 - Pi.single i 1 := by
    funext k
    simp only [Pi.sub_apply,Nat.sub_sub,add_comm]
  simp only [cre,Pi.sub_apply,Pi.single_eq_of_ne e,Pi.single_eq_of_ne (Ne.symm e),Nat.sub_zero]
  rw [h,mul_left_comm]

theorem ac (i j : ι) (f : State ι) :
    ann i (cre j f) - cre j (ann i f) = if i=j then f else 0 := by
  funext n
  by_cases e : i = j
  · subst j
    have h : n + Pi.single i 1 - Pi.single i 1 = n :=
      funext fun _ => Nat.add_sub_cancel _ _
    simp only [ite_true,Pi.sub_apply,ann,cre,h,Pi.add_apply,Pi.single_eq_same,
      Nat.cast_add,Nat.cast_one]
    by_cases h0 : n i = 0
    · simp [h0]
    have hn := Nat.one_le_iff_ne_zero.mpr h0
    have h' : n - Pi.single i 1 + Pi.single i 1 = n := by
      funext k
      apply Nat.sub_add_cancel
      by_cases hk : k = i
      · subst k; simpa using hn
      simp [Pi.single_eq_of_ne hk]
    rw [h',Nat.cast_sub hn,Nat.cast_one,sub_add_cancel,← mul_assoc,← mul_assoc,
      ← ofReal_mul,← ofReal_mul,← sq,← sq,Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity),ofReal_add,ofReal_one]
    ring
  have h : n + Pi.single i 1 - Pi.single j 1 = n - Pi.single j 1 + Pi.single i 1 := by
    funext k
    by_cases hk : k = i
    · subst k; simp [Pi.single_eq_of_ne e]
    simp [Pi.single_eq_of_ne hk]
  simp only [ite_eq_right e,Pi.zero_apply,Pi.sub_apply,ann,cre,Pi.add_apply,
    Pi.single_eq_of_ne e,Pi.single_eq_of_ne (Ne.symm e),Nat.sub_zero,add_zero,h]
  rw [mul_left_comm,sub_self]

end Nilpotent.Many
