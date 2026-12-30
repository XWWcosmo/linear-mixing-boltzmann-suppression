import Nilpotent.Interference
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Common-speed reflection, grouped by signed rotation frequency in H=1 units.
    The involution p exchanges the two circular polarisations. -/
noncomputable section
namespace Nilpotent.Circular
open Reflection Matrix Real
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def S (p : ι → ι) (ν : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i = p j then (exp (-(π*ν j)) : ℂ) else 0

theorem twice (p : ι → ι) (ν : ι → ℝ)
    (hpp : Function.Involutive p) (hν : ∀ i, ν (p i) = -ν i) :
    (S p ν).map star * S p ν = 1 := by
  ext i j
  simp [S, Matrix.mul_apply, hpp j, hν, Matrix.one_apply]
  split_ifs
  · rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  · simp

theorem apply_T (p : ι → ι) (ν : ι → ℝ) (a : ι → ℂ) (i : ι) :
    T (S p ν) a i = conj (a (p i)) * exp (-(π*ν i)) := by
  simp [T, S, vecMul, dotProduct]

variable (p : ι → ι) (ν : ι → ℝ) {n α β : ι → ℂ} {h : ℝ}

theorem channel (hpp : Function.Involutive p) (hν : ∀ i, ν (p i) = -ν i)
    (hf : n = -(T (S p ν) n)) (hb : β = (-Complex.I * (h : ℂ)) • T (S p ν) α)
    (i : ι) :
    conj (n (p i) * conj (β (p i))) =
      Complex.I * h * (exp (2*π*ν i) : ℂ) * (n i * conj (α i)) := by
  have hn := congrFun hf (p i)
  have he := congrFun hb (p i)
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, apply_T, hpp i, hν, mul_neg,
    neg_neg] at hn he
  rw [hn, he, map_mul, starRingEnd_self_apply, map_neg, map_mul, starRingEnd_self_apply,
    Complex.conj_ofReal, show 2*π*ν i = π*ν i + π*ν i by ring, Real.exp_add,
    Complex.ofReal_mul]
  ring

def component (ν : ι → ℝ) (n a : ι → ℂ) (d : ℂ) (t : ℝ) :=
  d * ∑ i with ν i = t, n i * conj (a i)

def sectors (ν : ι → ℝ) := Finset.univ.image ν

omit [DecidableEq ι] in
theorem component_sum (a : ι → ℂ) (d : ℂ) :
    ∑ t ∈ sectors ν, component ν n a d t = d * innerRow n a := by
  rw [innerRow_sum]
  unfold component
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_fiberwise_of_maps_to
    (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩) _

/-- The reciprocal-sector relation (3.11). -/
theorem opposite (hpp : Function.Involutive p) (hν : ∀ i, ν (p i) = -ν i)
    (hf : n = -(T (S p ν) n)) (hb : β = (-Complex.I * (h : ℂ)) • T (S p ν) α)
    (d : ℂ) (t : ℝ) :
    conj (component ν n β (conj d) (-t)) =
      Complex.I * h * (exp (2*π*t) : ℂ) * component ν n α d t := by
  unfold component
  rw [map_mul, starRingEnd_self_apply, map_sum, mul_left_comm _ d, Finset.mul_sum
    (a := Complex.I * h * (exp (2*π*t) : ℂ))]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ => p i) ?_ (fun _ _ _ _ he => hpp.injective he) ?_ ?_
  · intro i hi
    simp [hν, (Finset.mem_filter.mp hi).2]
  · intro j hj
    exact ⟨p j, by simp [hν, (Finset.mem_filter.mp hj).2], hpp j⟩
  · intro i hi
    rw [channel p ν hpp hν hf hb, (Finset.mem_filter.mp hi).2]

omit [Fintype ι] [DecidableEq ι] in
private theorem neg_sectors [Fintype ι] (hν : ∀ i, ν (p i) = -ν i)
    (f : ℝ → ℂ) :
    ∑ t ∈ sectors ν, f (-t) = ∑ t ∈ sectors ν, f t := by
  have he (t : ℝ) (ht : t ∈ sectors ν) : -t ∈ sectors ν := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨p i, Finset.mem_univ _, hν i⟩
  exact Finset.sum_bij (fun t _ => -t) he (fun _ _ _ _ h => neg_injective h)
    (fun t ht => ⟨-t, he _ ht, neg_neg t⟩) (fun _ _ => rfl)

/-- (3.12) with an arbitrary, possibly blind, probe. -/
theorem signed_selection (hpp : Function.Involutive p) (hν : ∀ i, ν (p i) = -ν i)
    (hf : n = -(T (S p ν) n)) (hb : β = (-Complex.I * (h : ℂ)) • T (S p ν) α)
    {d : ℂ} (hp : d * innerRow n α = star (star d * innerRow n β)) :
    ∑ t ∈ sectors ν, (1 - Complex.I * ↑(h * exp (2*π*t))) * component ν n α d t = 0 := by
  simp only [Complex.ofReal_mul, ← mul_assoc Complex.I, sub_mul, one_mul,
    Finset.sum_sub_distrib, sub_eq_zero]
  rw [component_sum, hp]
  simp_rw [← opposite p ν hpp hν hf hb]
  rw [← map_sum, neg_sectors p ν hν, component_sum]
  rfl

/-- (3.13), summed over distinct signed frequencies. -/
theorem signed_interference (hpp : Function.Involutive p) (hν : ∀ i, ν (p i) = -ν i)
    (hf : n = -(T (S p ν) n)) (hb : β = (-Complex.I * (h : ℂ)) • T (S p ν) α)
    {d : ℂ} (hp : d * innerRow n α = star (star d * innerRow n β)) :
    ‖d * innerRow n α‖^2 =
      h * ∑ t ∈ sectors ν, ∑ u ∈ sectors ν with t < u,
        (exp (2*π*u) - exp (2*π*t)) * (component ν n α d t * conj (component ν n α d u)).im := by
  rw [← component_sum ν α d, Interference.interference _ (fun t => h * exp (2*π*t)) _
    (signed_selection p ν hpp hν hf hb hp), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

end Nilpotent.Circular
