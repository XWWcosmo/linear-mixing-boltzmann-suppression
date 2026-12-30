import Nilpotent.Reflection
import Mathlib.Tactic.FieldSimp

/-! Interference of finitely many incoming sectors in §3.3. -/
noncomputable section
namespace Nilpotent.Interference
open Complex Reflection
open scoped ComplexConjugate

variable {κ : Type*} [LinearOrder κ]

private theorem pairs (s : Finset κ) (F : κ → κ → ℝ) (hd : ∀ i, F i i = 0) :
    (∑ i ∈ s, ∑ j ∈ s, F i j) = ∑ i ∈ s, ∑ j ∈ s with i < j, (F i j + F j i) := by
  simp only [Finset.sum_add_distrib, Finset.sum_filter]
  have he : (∑ i ∈ s, ∑ j ∈ s, F i j) =
      (∑ i ∈ s, ∑ j ∈ s, if i < j then F i j else 0) +
      (∑ j ∈ s, ∑ i ∈ s, if i < j then F j i else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h, h.not_gt]
    · simp [hd]
    · simp [h, h.not_gt]
  rw [he, Finset.sum_comm (f := fun j i => if i < j then F j i else 0)]

/-- (3.13) and (3.16), in terms of the actual weights r rather than their logarithms. -/
theorem interference (s : Finset κ) (r : κ → ℝ) (z : κ → ℂ)
    (h : ∑ i ∈ s, (1 - I*r i) * z i = 0) :
    ‖∑ i ∈ s, z i‖^2 =
      ∑ i ∈ s, ∑ j ∈ s with i < j, (r j - r i)*(z i * conj (z j)).im := by
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h
  have hr : (∑ i ∈ s, (r i : ℂ) * z i) = -I * (∑ i ∈ s, z i) := by
    rw [sub_eq_zero.mp h, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  let F (i j : κ) := r j * (z i * conj (z j)).im
  have hd (i : κ) : F i i = 0 := by simp only [F, Complex.mul_conj, ofReal_im, mul_zero]
  calc
    _ = ((∑ i ∈ s, z i) * conj (∑ i ∈ s, (r i : ℂ) * z i)).im := by
      rw [hr, map_mul, map_neg, conj_I, neg_neg, mul_left_comm, Complex.mul_conj,
        I_mul_im, ofReal_re, Complex.sq_norm]
    _ = ∑ i ∈ s, ∑ j ∈ s, F i j := by
      rw [map_sum, Finset.sum_mul, Complex.im_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Complex.im_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, Complex.conj_ofReal, mul_left_comm]
      simp [F]
    _ = _ := by
      rw [pairs s F hd]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [F]; ring

theorem collinear (s : Finset κ) (r : κ → ℝ) (z : κ → ℂ)
    (h : ∑ i ∈ s, (1 - I*r i) * z i = 0)
    (hc : ∀ i ∈ s, ∀ j ∈ s, (z i * conj (z j)).im = 0) : ∑ i ∈ s, z i = 0 := by
  have he := interference s r z h
  have hz : ‖∑ i ∈ s, z i‖^2 = 0 := by
    rw [he]
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    rw [hc i hi j (Finset.mem_filter.mp hj).1, mul_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- (3.14) including the sign and strict destructive-interference inequality. -/
theorem two {r t : ℝ} {u v : ℂ} (hr : 0 < r) (hlt : r < t) (hu : u ≠ 0)
    (h : (1-I*r)*u + (1-I*t)*v = 0) :
    v / u = -(1-I*r) / (1-I*t) ∧
    (v/u).re = -(1+r*t)/(1+t^2) ∧ (v/u).re < 0 ∧
    ‖u+v‖/‖u‖ = (t-r)/Real.sqrt (1+t^2) ∧ (t-r)/Real.sqrt (1+t^2) < 1 := by
  have ht := hr.trans hlt
  have ht' : 1-I*(t:ℂ) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
  have he : v / u = -(1-I*r) / (1-I*t) := by
    rw [div_eq_div_iff hu ht']
    linear_combination h
  have hre : (v/u).re = -(1+r*t)/(1+t^2) := by
    rw [he, Complex.div_re]
    simp [Complex.normSq_apply]
    ring
  have hab : (u+v)/u = -I*((t-r : ℝ):ℂ)/(1-I*t) := by
    rw [add_div, div_self hu, he, Complex.ofReal_sub]
    field_simp
    ring
  refine ⟨he, hre, ?_, ?_, ?_⟩
  · rw [hre]
    exact div_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity)) (by positivity)
  · rw [← norm_div, hab, norm_div, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt), Complex.norm_def]
    simp [Complex.normSq_apply, sq]
  · rw [div_lt_one (by positivity)]
    exact (sub_lt_self t hr).trans_le (Real.le_sqrt_of_sq_le (by linarith))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def sector (S : Matrix ι ι ℂ) (n α : ι → ℂ) (d : ℂ) (t : ℝ) :=
  d * innerRow (P S t n) α

def values (S : Matrix ι ι ℂ) := Finset.univ.image (x S)

theorem regroup (S : Matrix ι ι ℂ) (n α : ι → ℂ) (d : ℂ) (w : ℝ → ℂ) :
    (∑ t ∈ values S, w t * sector S n α d t) =
    d * (∑ i, w (x S i) * (coord S n i * conj (coord S α i))) := by
  have hg (i : ι) (_ : i ∈ Finset.univ) : x S i ∈ values S :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [sector, innerRow_coord S, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coord_P]
  by_cases he : x S i = t
  · simp [he, mul_left_comm]
  simp [he]

/-- Interference resolved by distinct squared singular values. The probe may
    be blind, and singular values may have arbitrary multiplicities. -/
theorem sectors {S : Matrix ι ι ℂ} {n α β : ι → ℂ} {d : ℂ} {h : ℝ}
    (hf : n = -(T S n)) (hb : β = (-I * (h : ℂ)) • T S α)
    (hp : d * innerRow n α = star (star d * innerRow n β)) :
    ‖d * innerRow n α‖^2 =
      h * ∑ t ∈ values S, ∑ u ∈ values S with t < u,
        (u-t) * (sector S n α d t * conj (sector S n α d u)).im := by
  have hsum : (∑ t ∈ values S, sector S n α d t) = d * innerRow n α := by
    simpa only [one_mul, innerRow_coord S n α] using regroup S n α d (fun _ => 1)
  have hsel : ∑ t ∈ values S, (1 - I * ((h*t : ℝ):ℂ)) * sector S n α d t = 0 := by
    rw [regroup S n α d (fun t => 1 - I * ((h*t : ℝ):ℂ))]
    by_cases hd : d = 0
    · simp [hd]
    simp only [Complex.ofReal_mul, ← mul_assoc I]
    rw [selection hf hb (cancel_probe hd hp), mul_zero]
  rw [← hsum, interference _ (fun t => h*t) _ hsel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

end Nilpotent.Interference
