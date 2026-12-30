import Nilpotent.EigenPair

/-! # Consequences of the model's nonresonance inequalities -/
noncomputable section
namespace Nilpotent.General
open Complex Matrix Filter Nilpotent.General.Even Reflection Topology
open scoped ComplexConjugate Real
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {A M : Matrix ι ι ℝ}
    (b : Module.Basis κ ℂ (V ι)) {s : κ → ℂ}
    (he : ∀ j, s j • b j = mainOp A M (b j))

include he in
theorem eig_index {z : ℂ} {w : V ι} (hn : w ≠ 0) (hw : z • w = mainOp A M w) :
    ∃ k, s k = z := by
  by_contra! e
  apply hn
  apply b.ext_elem
  intro j
  have h := coord_main b he j w
  rw [← hw,map_smul,Finsupp.smul_apply,smul_eq_mul] at h
  rw [map_zero,Finsupp.zero_apply]
  exact by_contra fun h0 => e j (mul_right_cancel₀ h0 h.symm)

include he in
theorem gap (h : ∀ j k (n : ℕ), s j - 2*((n:ℂ)+1) ≠ s k)
    (j : κ) (n : ℕ) (w : V ι) (hw : freq 1 (s j) (n+1) • w = mainOp A M w) : w = 0 := by
  by_contra hn
  obtain ⟨k,hk⟩ := eig_index b he hn hw
  exact h j k n (by simpa only [freq,ofReal_one,mul_one,Nat.cast_add,Nat.cast_one] using hk.symm)

include he in
theorem clock_gap (nr : ∀ j n, ∀ w : V ι, freq 1 (s j) (n+1) • w = mainOp A M w → w = 0)
    {p₀ : V ι} (hn : p₀ ≠ 0) (he₀ : (-3/2:ℂ) • p₀ = mainOp A M p₀) :
    ∀ n, ∀ w : V ι, freq 1 (-3/2) (n+1) • w = mainOp A M w → w = 0 := by
  obtain ⟨k,hk⟩ := eig_index b he hn he₀
  exact hk ▸ nr k

omit [Fintype κ] in
theorem monodromy_gap (h : ∀ j k (n : ℕ), s j - 2*((n:ℂ)+1) ≠ s k)
    {j k : κ} (hne : s j ≠ s k) (n : ℤ) : s j - s k ≠ 2*n := by
  intro e
  rcases n with n|n
  · cases n with
    | zero => exact hne (sub_eq_zero.mp (by simpa using e))
    | succ n =>
      apply h j k n
      rw [Int.ofNat_eq_natCast,Int.cast_natCast,Nat.cast_add,Nat.cast_one] at e
      linear_combination e
  · apply h k j n
    push_cast at e
    linear_combination -e
end Nilpotent.General
