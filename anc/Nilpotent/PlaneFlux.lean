import Nilpotent.Canonical

/-! # Conserved symplectic normalization from the real incoming waves
The phases need not converge. Only the norm of each plane wave and
the vanishing errors of the two canonical components enter the proof.
-/
noncomputable section
namespace Nilpotent.Plane
open Matrix Complex Filter Topology General Reflection
open scoped Matrix ComplexConjugate Real
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {L : Matrix ι ι ℂ} {d : ι → ℝ} {a : ι → ℝ → ℂ}

theorem unitary (h : Lᴴ * L = 1) (x y : ι → ℂ) :
    innerRow (L *ᵥ x) (L *ᵥ y) = innerRow x y := by
  unfold innerRow
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,h,one_mulVec]

theorem error {x y f g : ℝ → ℂ} {b c : ℝ}
    (hf : Tendsto (fun t => x t - f t) atTop (𝓝 0))
    (hg : Tendsto (fun t => y t - g t) atTop (𝓝 0))
    (hb : ∀ t, ‖f t‖ ≤ b) (hc : ∀ t, ‖g t‖ ≤ c) :
    Tendsto (fun t => x t * conj (y t) - f t * conj (g t)) atTop (𝓝 0) := by
  have hy : Tendsto (fun t => conj (y t) - conj (g t)) atTop (𝓝 0) := by
    simpa [star_def] using hg.star
  have ha := hf.zero_mul_isBoundedUnder_le (g:=fun t => conj (g t))
    (isBoundedUnder_of_eventually_le (a:=c)
      (.of_forall fun t => by simpa only [Function.comp_apply,norm_conj] using hc t))
  have hd := hy.zero_mul_isBoundedUnder_le (g:=f)
    (isBoundedUnder_of_eventually_le (a:=b) (.of_forall hb))
  have he := ((hf.mul hy).add ha).add hd
  simp only [mul_zero,add_zero] at he
  apply he.congr
  intro t
  ring

theorem row_limit {x y : ℝ → ι → ℂ} {f g : ℝ → ℂ} {b c : ℝ} {i j : ι}
    (hf : Tendsto (fun t => x t - Pi.single i (f t)) atTop (𝓝 0))
    (hg : Tendsto (fun t => y t - Pi.single j (g t)) atTop (𝓝 0))
    (hb : ∀ t, ‖f t‖ = b) (hc : ∀ t, ‖g t‖ = c) :
    Tendsto (fun t => innerRow (x t) (y t) -
      innerRow (Pi.single i (f t)) (Pi.single j (g t))) atTop (𝓝 0) := by
  simp only [innerRow_sum,← Finset.sum_sub_distrib]
  have h (k : ι) : Tendsto (fun t => x t k * conj (y t k) -
      (Pi.single i (f t) : ι → ℂ) k * conj ((Pi.single j (g t) : ι → ℂ) k)) atTop (𝓝 0) := by
    refine error (b:=b) (c:=c) (tendsto_pi_nhds.mp hf k) (tendsto_pi_nhds.mp hg k) ?_ ?_
    · intro t
      rw [Pi.single_apply,← hb t]
      split <;> simp
    · intro t
      rw [Pi.single_apply,← hc t]
      split <;> simp
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => h k)

theorem plane_identity (hd : ∀ i, 0 < d i) (ha : ∀ i t, ‖a i t‖ = 1/√(2*d i))
    (i j : ι) (t : ℝ) :
    innerRow (Pi.single i (a i t)) (Pi.single j (I*d j*a j t)) -
      innerRow (Pi.single i (I*d i*a i t)) (Pi.single j (a j t)) =
      -(if i=j then I else 0) := by
  rw [innerRow,innerRow,dotProduct_single,dotProduct_single,Pi.star_apply,Pi.star_apply,
    Pi.single_apply,Pi.single_apply]
  split
  · subst j
    have hp := hd i
    have hn : (d i:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
    have e : a i t * conj (a i t) = 1/(2*d i) := by
      rw [mul_conj,normSq_eq_norm_sq,ha,div_pow,Real.sq_sqrt (by positivity)]
      push_cast
      ring
    rw [star_def,map_mul,map_mul,conj_I,conj_ofReal]
    field_simp at e
    linear_combination -I*e
  · simp

theorem canonical {u : ι → V ι} {q r : ι → ℝ → ι → ℂ}
    (hd : ∀ i, 0 < d i) (hL : Lᴴ * L = 1)
    (ha : ∀ i t, ‖a i t‖ = 1/√(2*d i))
    (hq : ∀ i, Tendsto (fun t => L *ᵥ q i t - Pi.single i (a i t)) atTop (𝓝 0))
    (hr : ∀ i, Tendsto (fun t => L *ᵥ r i t - Pi.single i (I*d i*a i t)) atTop (𝓝 0))
    (hW : ∀ i j t, 0 < t → W (q i t,r i t) (star (q j t,r j t)) = -W (u i) (star (u j)))
    (i j : ι) : W (u i) (star (u j)) = if i=j then I else 0 := by
  have h (i : ι) (t : ℝ) : ‖I*d i*a i t‖ = ‖I*d i‖*(1/√(2*d i)) := by
    rw [norm_mul,ha]
  have he := (row_limit (hq i) (hr j) (ha i) (h j)).sub (row_limit (hr i) (hq j) (h i) (ha j))
  rw [sub_zero] at he
  apply sub_eq_zero.mp
  apply (tendsto_const_nhds_iff (l:=atTop (α:=ℝ))).mp
  apply he.neg.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hw : innerRow (q i t) (r j t) - innerRow (r i t) (q j t) = -W (u i) (star (u j)) := by
    rw [← hW i j t ht,innerRow,innerRow,dotProduct_comm,dotProduct_comm (star (q j t))]
    rfl
  rw [unitary hL,unitary hL]
  linear_combination -(hw) + plane_identity hd ha i j t

end Nilpotent.Plane
