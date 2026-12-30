import Nilpotent.Branches
import Nilpotent.Highest
import Nilpotent.Reflection
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Section 5.4: gap, field response, and the numerical exclusion in (5.15).
The branch estimates here concern the squared per-clock amplitude.
-/
noncomputable section
namespace Nilpotent.Exclusion
open Real Matrix Highest Reflection
open scoped Matrix ComplexOrder

def gap (μ : ℝ) : ℝ := μ / 2 - 9 / (8 * μ)

theorem gap_pos {μ : ℝ} (h : 3/2 < μ) : 0 < gap μ := by
  have hp : 0 < μ := by linarith
  unfold gap
  field_simp
  nlinarith

theorem gap_large {μ : ℝ} (h : 1.7502 ≤ μ) : 0.232316 ≤ gap μ := by
  have hp : 0 < μ := by linarith
  unfold gap
  field_simp
  nlinarith [sq_nonneg (μ - 1.7502)]

theorem numeric : 1 < (0.232316 : ℝ) * exp 1.45968 := by
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (x := 1.45968) (by norm_num) 10) (by norm_num : (0:ℝ) ≤ 0.232316))
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem numeric_gap {μ : ℝ} (h : 1.7502 ≤ μ) :
    1 < gap μ * exp (2 * π * gap μ) := by
  have hg := gap_large h
  have hpi := Real.pi_gt_d6
  have he : 1.45968 ≤ 2 * π * gap μ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hpi.le) (sub_nonneg.mpr hg)]
  exact numeric.trans_le (mul_le_mul hg (Real.exp_le_exp.mpr he)
    (Real.exp_pos _).le (by linarith))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- The sign of the rotation term reverses under conjugation of the field. -/
omit [DecidableEq ι] in
theorem conjugate (ρ : ι → ℝ) (C : Matrix ι ι ℝ) (v : Unit ⊕ ι → ℂ) :
    (star (star v) ⬝ᵥ (rotation (row ρ) (internal C) *ᵥ star v)).re =
      -(star v ⬝ᵥ (rotation (row ρ) (internal C) *ᵥ v)).re := by
  have he : rotation (row ρ) (internal C) *ᵥ star v =
      - star (rotation (row ρ) (internal C) *ᵥ v) := by
    funext i
    simp only [mulVec, dotProduct, Pi.neg_apply, Pi.star_apply, star_sum, star_mul, imag_rotation,
      mul_neg, Finset.sum_neg_distrib, neg_neg, mul_comm]
  rw [he, dotProduct_neg, star_dotProduct_star, dotProduct_comm, Complex.star_def]
  simp

/-- The clock contribution in the endpoint quadratic form is retained.
    A unit canonical norm thus controls the full field norm. -/
theorem response (ρ : ι → ℝ) {C m : Matrix ι ι ℝ} (hC : Cᵀ = -C) (hm : m.PosSemidef)
    {μ : ℝ} (hμ : IsGreatest (roots ρ C m) μ) (hμ' : 3/2 < μ)
    (f w : Unit ⊕ ι → ℂ) (hw : mass w = 1)
    (hn : μ * mass f + (star f ⬝ᵥ (rotation (row ρ) (internal C) *ᵥ f)).re = 1) :
    gap μ * ‖innerRow w f‖^2 ≤ 1 := by
  have hp := hμ.1.1
  have ht : ∀ t, μ < t → IsUnit (entropy (row ρ) (internal C) (m.map Complex.ofReal) t) := by
    intro t hl
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, entropy_eq]
    exact fun heq => (not_le.mpr hl) (hμ.2 ⟨hp.trans hl, heq⟩)
  have hq := (path_endpoint (row ρ) (internal_hermitian hC) (real_mass hm) hp ht
      ).re_dotProduct_nonneg (star f)
  have hl := (shifted_lower (real_mass hm)).re_dotProduct_nonneg (star f)
  have he : (star (star f) ⬝ᵥ star f).re = mass f := by
    rw [star_star, dotProduct_comm]
    change (innerRow f f).re = _
    rw [innerRow_self, Complex.ofReal_re]
  simp only [path, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    RCLike.re_eq_complex_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, he, conjugate] at hq hl
  refine (mul_le_mul_of_nonneg_left (overlap_bound hw f) (gap_pos hμ').le).trans ?_
  unfold gap
  field_simp at hq ⊢
  nlinarith [congrArg (fun x : ℝ => μ * x) hn]

/-- Keep the finite-frequency correction. Its ratio is at most one for
    0 ≤ ξ ≤ μ, strictly below one away from the limiting asymptotic. -/
theorem hyperbolic {μ ξ : ℝ} (hμ : 3/2 < μ) (hx : 0 ≤ ξ)
    (hbound : ξ ≤ μ/2 + 9/(8*μ)) :
    2 * sinh (π*ξ)^2 / sinh (2*π*μ) ≤ exp (-(2*π*gap μ)) := by
  have hp : 0 < μ := by linarith
  have hg := gap_pos hμ
  have hd : gap μ ≤ μ - ξ := by unfold gap; linarith
  have hle : ξ ≤ μ := by linarith
  have hc : 0 < 1 - exp (-(4*π*μ)) := by
    rw [sub_pos, exp_lt_one_iff]
    exact neg_neg_of_pos (by positivity)
  have ha : 0 ≤ 1 - exp (-(2*π*ξ)) := by
    rw [sub_nonneg, exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  have hh : (1 - exp (-(2*π*ξ)))^2 ≤ 1 - exp (-(4*π*μ)) := by
    have he : exp (-(4*π*μ)) ≤ exp (-(2*π*ξ)) := by
      rw [exp_le_exp]
      nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hle), mul_pos pi_pos hp]
    rw [sq]
    exact (mul_le_of_le_one_right ha (sub_le_self _ (exp_pos _).le)).trans (sub_le_sub_left he _)
  have hs (x : ℝ) : sinh x = exp x * (1 - exp (-(2*x))) / 2 := by
    rw [sinh_eq, mul_sub, mul_one, ← exp_add, show x + -(2*x) = -x by ring]
  calc
    _ = exp (-(2*π*(μ-ξ))) * ((1-exp (-(2*π*ξ)))^2 / (1-exp (-(4*π*μ)))) := by
      rw [hs, hs, show 2*(π*ξ) = 2*π*ξ by ring, show 2*(2*π*μ) = 4*π*μ by ring,
        show -(2*π*(μ-ξ)) = π*ξ+π*ξ-2*π*μ by ring, exp_sub, exp_add]
      field_simp
    _ ≤ exp (-(2*π*(μ-ξ))) := mul_le_of_le_one_right (exp_pos _).le ((div_le_one hc).mpr hh)
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left hd (by positivity)))

/-- (5.15) for the squared per-unit-clock amplitude. The last implication
    is the numerical exclusion, inclusive of the quoted rounded cutoff. -/
theorem exclusion {μ ξ R : ℝ} {d Z : ℂ} (hμ : 3/2 < μ) (hR : 0 < R)
    (hx : 0 ≤ ξ) (hbound : ξ ≤ μ/2 + 9/(8*μ))
    (hd : gap μ * ‖d‖^2 ≤ 1)
    (h54 : ‖d * Z‖^2 ≤ ‖d‖^2 * (2 * sinh (π*ξ)^2 / sinh (2*π*μ))) :
    ‖d * Z‖^2 / R ≤ exp (-(2*π*gap μ)) / (gap μ * R) ∧
    (1 ≤ ‖d * Z‖^2 / R → R * gap μ * exp (2*π*gap μ) ≤ 1) ∧
    (1 ≤ R → 1.7502 ≤ μ → ‖d * Z‖^2 / R < 1) := by
  have hg := gap_pos hμ
  have hu : ‖d * Z‖^2 / R ≤ exp (-(2*π*gap μ)) / (gap μ * R) := by
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ hR.le
    refine h54.trans ((mul_le_mul_of_nonneg_left (hyperbolic hμ hx hbound) (sq_nonneg _)).trans ?_)
    rw [le_div_iff₀' hg, ← mul_assoc]
    exact mul_le_of_le_one_left (exp_pos _).le hd
  have hi : 1 ≤ ‖d * Z‖^2 / R → R * gap μ * exp (2*π*gap μ) ≤ 1 := by
    intro h
    have hu' := h.trans hu
    rw [one_le_div (by positivity), exp_neg, ← one_div,
      le_div_iff₀ (exp_pos _), mul_comm (gap μ)] at hu'
    exact hu'
  refine ⟨hu, hi, ?_⟩
  intro hR' hμ'
  by_contra! h
  have he := hi h
  rw [mul_assoc] at he
  exact (not_le.mpr ((numeric_gap hμ').trans_le
    (le_mul_of_one_le_left (by positivity) hR'))) he

/-- End-to-end algebraic implication of the canonical norm, spectral endpoint and (5.4).
    The frequency and the nonnegative ξ are selected from the actual two matrices.
    This lemma does not assume an a priori probe response estimate. -/
theorem from_pencil (ρ : ι → ℝ) {C m : Matrix ι ι ℝ} (hC : Cᵀ = -C) (hm : m.PosSemidef)
    {μ : ℝ} (hμ : IsGreatest (roots ρ C m) μ) (hμ' : 3/2 < μ)
    {ν : ℝ} {v : Unit ⊕ ι → ℂ} (hv : v ≠ 0)
    (he : rotation (row ρ) (internal C) *ᵥ v = ν • v)
    (f w : Unit ⊕ ι → ℂ) (hw : mass w = 1)
    (hn : μ * mass f + (star f ⬝ᵥ (rotation (row ρ) (internal C) *ᵥ f)).re = 1)
    {R : ℝ} (hR : 0 < R) {Z : ℂ}
    (h54 : |ν| ≤ μ → ‖innerRow w f * Z‖^2 ≤
      ‖innerRow w f‖^2 * (2 * sinh (π*|ν|)^2 / sinh (2*π*μ))) :
    ‖innerRow w f * Z‖^2 / R ≤ exp (-(2*π*gap μ)) / (gap μ * R) ∧
    (1 ≤ ‖innerRow w f * Z‖^2 / R → R * gap μ * exp (2*π*gap μ) ≤ 1) ∧
    (1 ≤ R → 1.7502 ≤ μ → ‖innerRow w f * Z‖^2 / R < 1) := by
  have hb := physical ρ hC hm hμ hv he
  have hg := gap_pos hμ'
  unfold gap at hg
  exact exclusion hμ' hR (abs_nonneg _) hb (response ρ hC hm hμ hμ' f w hw hn) (h54 (by linarith))


/-- The common-speed reflection rule bounds every eigenvalue of SS†. -/
theorem common_speeds {S : Matrix ι ι ℂ} (p : Equiv.Perm ι) (ν : ι → ℝ) {u : ℝ}
    (hν : ∀ i, |ν i| ≤ u)
    (hs : ∀ i j, S i j = if i = p j then (exp (-(π*ν j)) : ℂ) else 0) :
    ∀ a, x S a ≤ exp (π * (2*u)) := by
  intro a
  let v := U S *ᵥ Pi.single a (1 : ℂ)
  have hcoord : coord S v = Pi.single a 1 := by
    unfold coord v
    rw [mulVec_mulVec, U_left, one_mulVec]
  have hv : mass v = 1 := by
    rw [mass_coord S v, hcoord]
    simp [Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖), ite_pow]
  have ht : mass (T S v) = x S a := by
    rw [T_mass, hcoord]
    simp [Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖), ite_pow]
  have ht' (i : ι) : T S v i = star (v (p i)) * exp (-(π*ν i)) := by
    simp [T, vecMul, dotProduct, hs]
  rw [← ht]
  calc
    _ ≤ ∑ i, ‖v (p i)‖^2 * exp (π*(2*u)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [ht', norm_mul, norm_star, Complex.norm_real, norm_eq_abs, abs_of_pos (exp_pos _),
        mul_pow, sq (exp _), ← exp_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left (abs_le'.mp (hν i)).2 pi_pos.le]
    _ = _ := by
      rw [← Finset.sum_mul, Equiv.sum_comp p (fun i => ‖v i‖^2)]
      exact (congrArg (· * exp (π*(2*u))) hv).trans (one_mul _)

/-- Composition of (3.2), (3.4), coefficient-level canonical conditions and (5.1)
    through the sharp overlap estimate to the exclusion (5.15). -/
theorem common_exclusion (ρ : ι → ℝ) {C m : Matrix ι ι ℝ} (hC : Cᵀ = -C) (hm : m.PosSemidef)
    {μ : ℝ} (hμ : IsGreatest (roots ρ C m) μ) (hμ' : 3/2 < μ)
    (f w : Unit ⊕ ι → ℂ) (hw : mass w = 1)
    (hcan : μ * mass f + (star f ⬝ᵥ (rotation (row ρ) (internal C) *ᵥ f)).re = 1)
    {R : ℝ} (hR : 0 < R)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℂ}
    (p : Equiv.Perm κ) (ν : κ → ℝ)
    (hν : ∀ i, ∃ v ≠ (0 : Unit ⊕ ι → ℂ), rotation (row ρ) (internal C) *ᵥ v = (-ν i) • v)
    (hs : ∀ i j, S i j = if i = p j then (exp (-(π*ν j)) : ℂ) else 0)
    (hinv : S.map star * S = 1) (n α β : κ → ℂ) (hn : mass n = 1) (hf : n = -(T S n))
    (hb : β = (-Complex.I * (exp (-(π*μ)) : ℝ)) • T S α)
    (hc : mass α - mass β = 1 ∨ mass α - mass β = -1)
    (hp : innerRow w f * innerRow n α = star (star (innerRow w f) * innerRow n β)) :
    ‖innerRow w f * innerRow n α‖^2 / R ≤ exp (-(2*π*gap μ)) / (gap μ * R) ∧
    (1 ≤ ‖innerRow w f * innerRow n α‖^2 / R → R * gap μ * exp (2*π*gap μ) ≤ 1) ∧
    (1 ≤ R → 1.7502 ≤ μ → ‖innerRow w f * innerRow n α‖^2 / R < 1) := by
  have hi : ∀ i, |ν i| ≤ μ/2 + 9/(8*μ) := by
    intro i
    obtain ⟨v, hv, he⟩ := hν i
    simpa only [abs_neg] using physical ρ hC hm hμ hv he
  have hg := gap_pos hμ'
  unfold gap at hg
  have hpos : 0 < μ := by linarith
  exact exclusion hμ' hR (by positivity : 0 ≤ μ/2 + 9/(8*μ)) le_rfl
    (response ρ hC hm hμ hμ' f w hw hcan)
    (Branches.bound _ hpos (by linarith) hinv (common_speeds p ν hi hs) hn hf hb hc hp)

end Nilpotent.Exclusion
