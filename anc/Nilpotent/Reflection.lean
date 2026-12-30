import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith

/-!
Finite-dimensional identities behind (3.4), (3.8), (3.15), (5.2)-(5.3) and (A.1).
Rows are functions, conjugated entrywise by `star`. The star on a matrix is
instead the Hermitian transpose, so double reflection uses `S.map star`.
No hypothesis on the dynamics is discharged by this algebraic argument.
-/
noncomputable section
open Matrix Complex
open scoped Matrix ComplexConjugate
namespace Nilpotent.Reflection

variable {ι : Type*} [Fintype ι]

def mass (u : ι → ℂ) : ℝ := ∑ i, ‖u i‖^2
def innerRow (u v : ι → ℂ) : ℂ := star v ⬝ᵥ u
def T (S : Matrix ι ι ℂ) (u : ι → ℂ) : ι → ℂ := star u ᵥ* S

theorem innerRow_sum (u v : ι → ℂ) :
    innerRow u v = ∑ i, u i * conj (v i) := by
  simp only [innerRow, dotProduct, Pi.star_apply, Complex.star_def, mul_comm]

theorem innerRow_self (u : ι → ℂ) : innerRow u u = (mass u : ℂ) := by
  simp only [innerRow_sum, mass, Complex.ofReal_sum, Complex.mul_conj, Complex.sq_norm]

theorem T_inner (S : Matrix ι ι ℂ) (u v : ι → ℂ) :
    innerRow (T S v) (T S u) = innerRow ((S * Sᴴ) *ᵥ u) v := by
  unfold T innerRow
  rw [star_vecMul, star_star, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec]

variable [DecidableEq ι]

theorem T_twice {S : Matrix ι ι ℂ} (hinv : S.map star * S = 1) (u : ι → ℂ) :
    T S (T S u) = u := by
  unfold T
  rw [star_vecMul, star_star, ← vecMul_transpose, conjTranspose_transpose, vecMul_vecMul,
    hinv, vecMul_one]

omit [DecidableEq ι] in theorem gram (S : Matrix ι ι ℂ) : (S * Sᴴ).IsHermitian :=
  isHermitian_mul_conjTranspose_self S

def x' {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ι → ℝ := hA.eigenvalues

def x (S : Matrix ι ι ℂ) : ι → ℝ :=
  x' (gram S)

def UV' {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Matrix.unitaryGroup ι ℂ :=
  hA.eigenvectorUnitary

def UV (S : Matrix ι ι ℂ) : Matrix.unitaryGroup ι ℂ :=
  UV' (gram S)

def U (S : Matrix ι ι ℂ) : Matrix ι ι ℂ := (UV S).val
 
def coord (S : Matrix ι ι ℂ) (u : ι → ℂ) := (U S)ᴴ *ᵥ u

private theorem left_unitary (V : Matrix.unitaryGroup ι ℂ) :
    (V : Matrix ι ι ℂ)ᴴ * V = 1 := V.property.1

private theorem right_unitary (V : Matrix.unitaryGroup ι ℂ) :
    (V : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)ᴴ = 1 := V.property.2

theorem U_left (S : Matrix ι ι ℂ) : (U S)ᴴ * (U S) = 1 :=
  left_unitary (UV S)

theorem U_right (S : Matrix ι ι ℂ) : U S * (U S)ᴴ = 1 :=
  right_unitary (UV S)

private theorem spectral' (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    A = (UV' hA).val *
      diagonal (fun i => (x' hA i : ℂ)) * (UV' hA).valᴴ := by
  unfold UV' x'
  simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal, Function.comp_def, Matrix.star_eq_conjTranspose] using hA.spectral_theorem

theorem spectral (S : Matrix ι ι ℂ) :
    S * Sᴴ = U S * diagonal (fun i => (x S i : ℂ)) * (U S)ᴴ :=
  by
    unfold U UV x
    have h := spectral' _ (gram S)
    exact h

theorem coord_inner (S : Matrix ι ι ℂ) (u v : ι → ℂ) :
    innerRow (coord S u) (coord S v) = innerRow u v := by
  unfold innerRow coord
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
    U_right, one_mulVec]

theorem innerRow_coord (S : Matrix ι ι ℂ) (u v : ι → ℂ) :
    innerRow u v = ∑ i, coord S u i * conj (coord S v i) := by
  rw [← coord_inner S, innerRow_sum]

theorem mass_coord (S : Matrix ι ι ℂ) (u : ι → ℂ) :
    mass u = ∑ i, ‖coord S u i‖^2 := by
  apply Complex.ofReal_injective
  change _ = (mass (coord S u) : ℂ)
  rw [← innerRow_self, ← innerRow_self, coord_inner]

theorem coord_eigen (S : Matrix ι ι ℂ) (u : ι → ℂ) (i : ι) :
    coord S ((S * Sᴴ) *ᵥ u) i = x S i * coord S u i := by
  unfold coord
  rw [spectral S, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, U_left, one_mulVec,
    mulVec_diagonal]

theorem T_sum (S : Matrix ι ι ℂ) (u v : ι → ℂ) :
    innerRow (T S v) (T S u) =
    ∑ i, (x S i : ℂ) * (coord S u i * conj (coord S v i)) := by
  rw [T_inner, innerRow_coord S]
  simp only [coord_eigen, mul_assoc]

theorem T_mass (S : Matrix ι ι ℂ) (u : ι → ℂ) :
    mass (T S u) = ∑ i, x S i * ‖coord S u i‖^2 := by
  apply Complex.ofReal_injective
  rw [← innerRow_self, T_sum]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.mul_conj, Complex.sq_norm]


variable {S : Matrix ι ι ℂ} {n α β : ι → ℂ} {h L : ℝ}

theorem T_upper (hi : ∀ a, x S a ≤ L) (u : ι → ℂ) : mass (T S u) ≤ L * mass u := by
  rw [T_mass, mass_coord S u, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hi i) (sq_nonneg _)

/-- Double reflection applied to one left singular vector gives the reciprocal lower bound. -/
theorem x_lower (hinv : S.map star * S = 1) (hi : ∀ a, x S a ≤ L) (hL : 0 < L)
    (i : ι) : 1 / L ≤ x S i := by
  let u := U S *ᵥ Pi.single i (1 : ℂ)
  have hcoord : coord S u = Pi.single i 1 := by
    unfold coord u
    rw [mulVec_mulVec, U_left, one_mulVec]
  have hu : mass u = 1 := by
    rw [mass_coord S u, hcoord]
    simp [Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖), ite_pow]
  have ht : mass (T S u) = x S i := by
    rw [T_mass, hcoord]
    simp [Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖), ite_pow]
  have hbound := T_upper hi (T S u)
  rw [T_twice hinv, hu, ht] at hbound
  exact (div_le_iff₀' hL).mpr hbound

omit [DecidableEq ι] in
theorem mass_smul (c : ℂ) (u : ι → ℂ) : mass (c • u) = ‖c‖^2 * mass u := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

omit [DecidableEq ι] in
theorem frozen_mass (hf : n = -(T S n)) : mass (T S n) = mass n := by
  have hT : T S n = -n := by simpa only [neg_neg] using congrArg Neg.neg hf.symm
  rw [hT]
  simp [mass]

omit [DecidableEq ι] in
theorem beta_mass (hb : β = (-Complex.I * (h : ℂ)) • T S α) :
    mass β = h^2 * mass (T S α) := by
  rw [hb, mass_smul]
  simp

omit [DecidableEq ι] in
theorem reflected_overlap (hf : n = -(T S n)) (hb : β = (-Complex.I * (h : ℂ)) • T S α) :
    star (innerRow n β) = Complex.I * (h : ℂ) * innerRow (T S α) (T S n) := by
  unfold innerRow
  rw [← star_dotProduct, hb]
  conv_lhs => lhs; arg 1; rw [hf]
  rw [star_neg, neg_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- (3.15b), resolved on all left singular directions with multiplicity. -/
theorem selection (hf : n = -(T S n)) (hb : β = (-Complex.I * (h : ℂ)) • T S α)
    (hsel : innerRow n α = star (innerRow n β)) :
    ∑ a, (1 - Complex.I * (h : ℂ) * x S a) * (coord S n a * conj (coord S α a)) = 0 := by
  rw [reflected_overlap hf hb, T_sum, innerRow_coord S] at hsel
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [sub_eq_zero]
  simpa only [mul_assoc] using hsel

theorem norm_difference (hb : β = (-Complex.I * (h : ℂ)) • T S α) :
    ∑ a, (1 - h^2 * x S a) * ‖coord S α a‖^2 = mass α - mass β := by
  rw [beta_mass hb, T_mass, mass_coord S α, Finset.mul_sum]
  simp only [sub_mul, one_mul, mul_assoc, Finset.sum_sub_distrib]

theorem beta_bound (hi : ∀ a, x S a ≤ L) (hb : β = (-Complex.I * (h : ℂ)) • T S α) :
    mass β ≤ h^2 * L * mass α := by
  rw [beta_mass hb, mul_assoc]
  exact mul_le_mul_of_nonneg_left (T_upper hi α) (sq_nonneg _)

theorem norm_lower (hi : ∀ a, x S a ≤ L) (hb : β = (-Complex.I * (h : ℂ)) • T S α) :
    (1 - h^2 * L) * mass α ≤ mass α - mass β := by
  rw [sub_mul, one_mul]
  exact sub_le_sub_left (beta_bound hi hb) _

theorem sign_positive (hi : ∀ a, x S a ≤ L) (hw : h^2 * L ≤ 1)
    (hb : β = (-Complex.I * (h : ℂ)) • T S α)
    (hc : mass α - mass β = 1 ∨ mass α - mass β = -1) :
    mass α - mass β = 1 := by
  have hpos : 0 ≤ mass α := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsign := (mul_nonneg (sub_nonneg.mpr hw) hpos).trans (norm_lower hi hb)
  exact hc.resolve_right (by intro hneg; linarith)

/-- From reflected coefficient rows and canonical identities to Appendix A.1. -/
theorem to_A1 (hinv : S.map star * S = 1) (hi : ∀ a, x S a ≤ L)
    (hw : h^2 * L ≤ 1) (hn : mass n = 1) (hf : n = -(T S n))
    (hb : β = (-Complex.I * (h : ℂ)) • T S α)
    (hc : mass α - mass β = 1 ∨ mass α - mass β = -1)
    (hsel : innerRow n α = star (innerRow n β)) :
    1 ≤ L ∧ (∀ a, 1 / L ≤ x S a) ∧ (∑ a, ‖coord S n a‖^2 = 1) ∧
    (∑ a, x S a * ‖coord S n a‖^2 = 1) ∧
    (∑ a, (1 - h^2 * x S a) * ‖coord S α a‖^2 = 1) ∧
    (∑ a, (1 - Complex.I * (h : ℂ) * x S a) * (coord S n a * conj (coord S α a)) = 0) := by
  have hL := T_upper hi n
  rw [frozen_mass hf, hn, mul_one] at hL
  exact ⟨hL, x_lower hinv hi (zero_lt_one.trans_le hL),
    (mass_coord S n).symm.trans hn, (T_mass S n).symm.trans ((frozen_mass hf).trans hn),
    (norm_difference hb).trans (sign_positive hi hw hb hc), selection hf hb hsel⟩

omit [DecidableEq ι] in
theorem overlap_bound (hn : mass n = 1) (v : ι → ℂ) : ‖innerRow n v‖^2 ≤ mass v := by
  rw [innerRow_sum]
  have hnorm : ‖∑ i, n i * conj (v i)‖ ≤ ∑ i, ‖n i‖ * ‖v i‖ := by
    calc
      _ ≤ ∑ i, ‖n i * conj (v i)‖ := norm_sum_le _ _
      _ = _ := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖n i‖) (fun i => ‖v i‖)
  change _ ≤ mass n * mass v at hcs
  rw [hn, one_mul] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

/-- Both squares of (5.2), and the lower estimate of (5.3).
    Here the commutator is required only on the measured probe. -/
theorem branch_bounds (d : ℂ) (hi : ∀ a, x S a ≤ L)
    (hn : mass n = 1) (hb : β = (-Complex.I * (h : ℂ)) • T S α)
    (hp : d * innerRow n α = star (star d * innerRow n β)) :
    ‖d * innerRow n α‖^2 = ‖star d * innerRow n β‖^2 ∧
    ‖star d * innerRow n β‖^2 ≤ ‖d‖^2 * mass β ∧
    mass β ≤ h^2 * L * mass α ∧ (1 - h^2 * L) * mass α ≤ mass α - mass β := by
  refine ⟨by rw [hp, norm_star], ?_, beta_bound hi hb, norm_lower hi hb⟩
  rw [norm_mul, norm_star, mul_pow]
  exact mul_le_mul_of_nonneg_left (overlap_bound hn β) (sq_nonneg _)

omit [DecidableEq ι] in
theorem cancel_probe {d : ℂ} (hd : d ≠ 0)
    (hp : d * innerRow n α = star (star d * innerRow n β)) :
    innerRow n α = star (innerRow n β) := by
  rw [star_mul, star_star, mul_comm _ d] at hp
  exact mul_left_cancel₀ hd hp

private theorem inner_ext {u v : ι → ℂ}
    (h : ∀ w, innerRow u w = innerRow v w) : u = v := by
  funext i
  simpa [innerRow_sum, Pi.single_apply, apply_ite (conj : ℂ → ℂ)] using h (Pi.single i 1)

omit [DecidableEq ι] in
private theorem selfAdj (S : Matrix ι ι ℂ) (u v : ι → ℂ) :
    innerRow ((S * Sᴴ) *ᵥ u) v = innerRow u ((S * Sᴴ) *ᵥ v) := by
  unfold innerRow
  rw [star_mulVec, (gram S).eq, dotProduct_mulVec]

/-- Reflection sends a left singular direction at squared value t to one at 1/t. -/
theorem T_eigen (hinv : S.map star * S = 1) {u : ι → ℂ} {t : ℝ}
    (ht : t ≠ 0) (hu : (S * Sᴴ) *ᵥ u = (t : ℂ) • u) :
    (S * Sᴴ) *ᵥ T S u = ((t⁻¹ : ℝ) : ℂ) • T S u := by
  apply inner_ext
  intro w
  have ha : innerRow (T S u) w = (t : ℂ) * innerRow (T S w) u := by
    calc
      _ = innerRow (T S u) (T S (T S w)) := by rw [T_twice hinv]
      _ = innerRow (T S w) ((S * Sᴴ) *ᵥ u) := by rw [T_inner, selfAdj]
      _ = _ := by
        rw [hu]
        simp [innerRow, star_smul, smul_dotProduct]
  rw [← T_inner, T_twice hinv]
  rw [show innerRow (((t⁻¹ : ℝ) : ℂ) • T S u) w =
      ((t⁻¹ : ℝ) : ℂ) * innerRow (T S u) w by rw [innerRow, dotProduct_smul]; rfl, ha,
    Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht)]

/-- Whole left singular sector, including all multiplicities. -/
def P (S : Matrix ι ι ℂ) (t : ℝ) (u : ι → ℂ) : ι → ℂ :=
  U S *ᵥ (fun i => if x S i = t then coord S u i else 0)

theorem coord_P (S : Matrix ι ι ℂ) (t : ℝ) (u : ι → ℂ) (i : ι) :
    coord S (P S t u) i = if x S i = t then coord S u i else 0 := by
  unfold P coord
  rw [mulVec_mulVec, U_left, one_mulVec]

theorem P_eigen (S : Matrix ι ι ℂ) (t : ℝ) (u : ι → ℂ) :
    (S * Sᴴ) *ᵥ P S t u = (t : ℂ) • P S t u := by
  have hcoord : Function.Injective (coord S) := by
    intro v w hv
    have he := congrArg (fun z => U S *ᵥ z) hv
    simpa only [coord, mulVec_mulVec, U_right, one_mulVec] using he
  apply hcoord
  funext i
  rw [coord_eigen, show coord S ((t : ℂ) • P S t u) = (t : ℂ) • coord S (P S t u)
      from mulVec_smul _ _ _, Pi.smul_apply, smul_eq_mul, coord_P]
  split <;> simp_all

theorem P_selfAdj (S : Matrix ι ι ℂ) (t : ℝ) (u v : ι → ℂ) :
    innerRow (P S t u) v = innerRow u (P S t v) := by
  rw [innerRow_coord S, innerRow_coord S u]
  apply Finset.sum_congr rfl
  intro i _
  rw [coord_P, coord_P]
  split <;> simp

theorem P_on_eigen {u : ι → ℂ} {t : ℝ}
    (hu : (S * Sᴴ) *ᵥ u = (t : ℂ) • u) : P S t u = u := by
  have hcoord : Function.Injective (coord S) := by
    intro v w hv
    have he := congrArg (fun z => U S *ᵥ z) hv
    simpa only [coord, mulVec_mulVec, U_right, one_mulVec] using he
  apply hcoord
  funext i
  rw [coord_P]
  split
  · rfl
  · rename_i hi
    have he := coord_eigen S u i
    rw [hu, show coord S ((t : ℂ) • u) = (t : ℂ) • coord S u from mulVec_smul _ _ _,
      Pi.smul_apply, smul_eq_mul] at he
    by_contra hne
    exact hi (Complex.ofReal_injective (mul_right_cancel₀ (Ne.symm hne) he.symm))

theorem T_project (hinv : S.map star * S = 1) {t : ℝ} (ht : t ≠ 0) (u : ι → ℂ) :
    P S t⁻¹ (T S u) = T S (P S t u) := by
  apply inner_ext
  intro w
  have hu := T_eigen hinv ht (P_eigen S t u)
  have hw := T_eigen hinv (inv_ne_zero ht) (P_eigen S t⁻¹ w)
  rw [inv_inv] at hw
  have he : ∀ v, innerRow (T S v) (P S t⁻¹ w) =
      innerRow ((S * Sᴴ) *ᵥ T S (P S t⁻¹ w)) v := by
    intro v
    rw [← T_inner, T_twice hinv]
  calc
    _ = innerRow (T S u) (P S t⁻¹ w) := P_selfAdj _ _ _ _
    _ = innerRow (T S (P S t u)) (P S t⁻¹ w) := by
      rw [he, he, hw, ← P_selfAdj]
      have he' : ∀ z, P S t ((t : ℂ) • z) = (t : ℂ) • P S t z := by
        intro z
        unfold P coord
        rw [← mulVec_smul, mulVec_smul (U S)ᴴ]
        congr 1
        funext i
        simp [Pi.smul_apply]
      rw [he', P_on_eigen hw]
    _ = _ := by rw [← P_selfAdj, P_on_eigen hu]

/-- (3.15a). Multiply both sides by the probe response to restore the measured residues. -/
theorem reciprocal_sector (hinv : S.map star * S = 1) {t : ℝ} (ht : t ≠ 0)
    (hf : n = -(T S n)) (hb : β = (-Complex.I * (h : ℂ)) • T S α) :
    star (innerRow (P S t⁻¹ n) β) =
      Complex.I * (h : ℂ) * t * innerRow (P S t n) α := by
  have hf' : P S t⁻¹ n = -(T S (P S t n)) := by
    rw [← T_project hinv ht, show T S n = -n by
      simpa only [neg_neg] using congrArg Neg.neg hf.symm]
    unfold P coord
    rw [mulVec_neg, ← mulVec_neg]
    congr 1
    funext i
    simp only [Pi.neg_apply]
    split_ifs <;> simp
  unfold innerRow
  rw [← star_dotProduct, hb, hf', star_neg, neg_dotProduct, dotProduct_smul, smul_eq_mul]
  have he := T_inner S (P S t n) α
  rw [P_eigen] at he
  unfold innerRow at he
  rw [he, dotProduct_smul, smul_eq_mul]
  ring

end Nilpotent.Reflection
