import Nilpotent.VolterraRotation

/-! Conjugation in the rotation eigenbasis permutes opposite signed channels.
The factor z in the integrand accounts for the orientation of the ray. -/
noncomputable section
namespace Nilpotent.Volterra
open Complex MeasureTheory Filter Set
open scoped Topology Real ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def bar (p : ι → ι) : Space ι →L[ℝ] Space ι :=
  ContinuousLinearMap.pi (fun i => Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) (p i)))

omit [Fintype ι] [DecidableEq ι] in
theorem bar_apply (p : ι → ι) (w : Space ι) (i : ι) : bar p w i = conj (w (p i)) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem bar_smul (p : ι → ι) (z : ℂ) (w : Space ι) : bar p (z • w) = (conj z) • bar p w := by
  ext i; simp [bar_apply]

theorem bar_rot {a : ι → ℝ} {p : ι → ι} (hp : ∀ i, a (p i) = -a i)
    {x : ℝ} (hx : 0 < x) (w : Space ι) :
    bar p (rot a x w) = rot a x (bar p w) := by
  ext i
  simp [rot_apply, bar_apply, hp, ← exp_conj, ← ofReal_log hx.le]

theorem bar_potential {a : ι → ℝ} {p : ι → ι} (hp : ∀ i, a (p i) = -a i)
    {M : Op ι} (hm : ∀ w, bar p (M w) = M (bar p w))
    {x : ℝ} (hx : 0 < x) (w : Space ι) :
    bar p (potential a M x w) = potential a M x (bar p w) := by
  have hp' : ∀ i, (-a) (p i) = -(-a) i := by simp [hp]
  simp only [potential, smul_apply, ContinuousLinearMap.comp_apply, bar_smul,
    map_inv₀, map_pow, conj_ofReal, bar_rot hp' hx, hm, bar_rot hp hx]

theorem flip_integrand {a : ι → ℝ} {p : ι → ι} (hp : ∀ i, a (p i) = -a i)
    {M : Op ι} (hm : ∀ w, bar p (M w) = M (bar p w))
    {g h : ℂ → Space ι} {x t : ℝ} (hx : 0 < x) (ht : 1 < t) {b : ℂ}
    (hturn : rot a (-1) (g (-↑(t*x))) = b • bar p (h ↑(t*x))) :
    rot a (-1) (F (potential a M) g (-↑x) t) =
      b • bar p (F (potential a M) h x t) := by
  have ht' := mul_pos (zero_lt_one.trans ht) hx
  have ja : (-↑x) * J (ray (-↑x) t - -↑x) = conj (↑x * J (ray x t - ↑x)) := by
    have he := flip (t*x-x)
    rw [ofReal_sub, ofReal_mul] at he
    simp only [ray, mul_neg, neg_sub_neg, map_mul, conj_ofReal, ← he, neg_mul, mul_neg, neg_sub]
  have ha : ray (-↑x) t = -↑(t*x) := by simp [ray]
  have hc : ray (↑x) t = ↑(t*x) := by simp [ray]
  rw [F, F, ja, map_smul, bar_smul, ha, hc, turned_potential _ _ ht',
    hturn, map_smul, bar_potential hp hm ht', smul_comm]

theorem reflected {a : ι → ℝ} {p : ι → ι} (hp : ∀ i, a (p i) = -a i)
    {M : Op ι} (hm : ∀ w, bar p (M w) = M (bar p w))
    {v w : Space ι} {b : ℂ} (hv : rot a (-1) v = b • bar p w) {x : ℝ} (hx : size a M < x) :
    rot a (-1) (solution (potential a M) v (-↑x)) =
      b • bar p (solution (potential a M) w x) := by
  have spec := potential_spec a M hx
  have hx' := (size_nonneg a M).trans_lt hx
  have hs (y : ℝ) (hy : x ≤ y) : (y:ℂ) ∈ sector x ∧ -(y:ℂ) ∈ sector x := by
    simp [sector, abs_of_pos (hx'.trans_le hy), hy]
  have hi (z : ℂ) (hz : z ∈ sector x) (u : Space ι) (n : ℕ) :
      IntegrableOn (F (potential a M) (term (potential a M) u n) z) (Ioi 1) :=
    (weight_int _).mono' (F_meas spec (term_cont u spec n) hz)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht =>
        major spec (term_bound u spec n) hz ht)
  have hterm (n : ℕ) : ∀ y : ℝ, x ≤ y →
      rot a (-1) (term (potential a M) v n (-↑y)) =
        b • bar p (term (potential a M) w n y) := by
    induction n with
    | zero => exact fun _ _ => hv
    | succ n ih =>
      intro y hy
      rw [term, term, K, K,
        ← (rot a (-1)).integral_comp_comm (hi _ (hs y hy).2 v n),
        ← (bar p).integral_comp_comm (hi _ (hs y hy).1 w n), ← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro t ht
      exact flip_integrand hp hm (hx'.trans_le hy) ht (ih (t*y)
        (hy.trans (le_mul_of_one_le_left (hx'.trans_le hy).le (le_of_lt ht))))
  have h₁ := (sums v spec (hs x le_rfl).2).mapL (rot a (-1))
  have h₂ := ((sums w spec (hs x le_rfl).1).mapL (bar p)).const_smul b
  simp_rw [fun n => hterm n x le_rfl] at h₁
  exact h₁.unique h₂

def full (a : ι → ℝ) (M : Op ι) (v : Space ι) (z : ℂ) :=
  (z * exp (I*z)) • rot a z (solution (potential a M) v z)

/-- Restore the prefactor and specialize to the ℓ and bar-ℓ columns. -/
theorem full_reflection {a : ι → ℝ} {p : ι → ι} (hp : ∀ i, a (p i) = -a i)
    (hi : Function.Involutive p) {M : Op ι} (hm : ∀ w, bar p (M w) = M (bar p w))
    (i : ι) {x : ℝ} (hx : size a M < x) :
    full a M (Pi.single i 1) (-↑x) =
      -(Real.exp (-(π * a i)) : ℂ) • bar p (full a M (Pi.single (p i) 1) x) := by
  have hv : rot a (-1) (Pi.single i 1) =
      (Real.exp (-(π * a i)) : ℂ) • bar p (Pi.single (p i) 1) := by
    ext j
    rw [half_phase, Pi.smul_apply, bar_apply]
    by_cases h : j = i <;> simp [hi.injective.eq_iff, h]
  have hx' := (size_nonneg a M).trans_lt hx
  rw [full, full, turn a hx', reflected hp hm hv hx, map_smul, bar_smul, bar_rot hp hx']
  simp only [map_mul, conj_ofReal, ← exp_conj, conj_I, mul_neg, neg_mul, neg_smul]
  rw [smul_comm]

end Nilpotent.Volterra
