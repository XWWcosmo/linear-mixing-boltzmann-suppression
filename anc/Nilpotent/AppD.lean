import Nilpotent.TopMode

/-! Appendix D. Non-rotating roots and the two consequences of the rank-one update.
Signed mass-squared eigenvalues are denoted by x, with H left explicit. -/

noncomputable section
namespace Nilpotent.AppD
open Matrix Complex Stability
open scoped Matrix

def offset (u : ℝ) : ℂ :=
  if 0 ≤ u then ↑(Real.sqrt u) else I * ↑(Real.sqrt (-u))

theorem offset_sq (u : ℝ) : (offset u)^2 = (u : ℂ) := by
  unfold offset
  split
  next h => exact_mod_cast Real.sq_sqrt h
  next h =>
    rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by linarith : 0 ≤ -u)]
    simp

theorem quadratic {H : ℝ} (hH : 0 < H) (x : ℝ) (Δ : ℂ) :
    (x : ℂ) = -((H : ℂ)^2 * Δ * (Δ - 3)) ↔
      Δ = 3/2 + offset (9/4 - x / H^2) ∨ Δ = 3/2 - offset (9/4 - x / H^2) := by
  have hn : (H : ℂ) ≠ 0 := ofReal_ne_zero.mpr hH.ne'
  have aux : (x : ℂ) = -((H : ℂ)^2 * Δ * (Δ - 3)) ↔
      (Δ - 3/2)^2 = offset (9/4 - x / H^2)^2 := by
    rw [offset_sq]
    push_cast
    field_simp
    constructor
    · intro h; linear_combination 16 * h
    · intro h; linear_combination h / 16
  rw [aux, sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h|h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h|h)
    · left; linear_combination h
    · right; linear_combination h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}

/-- A full characterization of the zero-rotation pencil, including Δ = 0 and 3. -/
theorem nonrotating {H : ℝ} (hH : 0 < H) (hm : M.IsHermitian) (Δ : ℂ) :
    (pencil H M 0 Δ).det = 0 ↔
      ∃ x ∈ spectrum ℝ M,
        Δ = 3/2 + offset (9/4 - x / H^2) ∨ Δ = 3/2 - offset (9/4 - x / H^2) := by
  have hs : (pencil H M 0 Δ).det = 0 ↔
      -((H : ℂ)^2 * Δ * (Δ - 3)) ∈ spectrum ℂ M := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, neg_smul,
        show -(((H:ℂ)^2 * Δ * (Δ - 3)) • (1 : Matrix ι ι ℂ)) - M =
          -pencil H M 0 Δ by simp [pencil, sub_eq_add_neg, add_comm]]
    rw [show IsUnit (-pencil H M 0 Δ) ↔ IsUnit (pencil H M 0 Δ) from
      ⟨fun h => by simpa using h.neg, fun h => h.neg⟩, isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
  rw [hs, hm.spectrum_eq_image_range, hm.spectrum_real_eq_range_eigenvalues,
    RCLike.ofReal_eq_complex_ofReal, Set.mem_image]
  simp_rw [quadratic hH]

theorem negative {H x : ℝ} (hH : 0 < H) (hx : x < 0) :
    (3/2 - offset (9/4 - x / H^2)).re < 0 := by
  have he := div_neg_of_neg_of_pos hx (sq_pos_of_pos hH)
  rw [offset, ite_eq_left (by linarith : 0 ≤ 9/4 - x / H^2)]
  norm_num
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 9/4 - x / H^2),
    Real.sqrt_nonneg (9/4 - x/H^2)]

theorem massless (H : ℝ) : 3/2 - offset (9/4 - 0 / H^2) = 0 := by
  have he : Real.sqrt (9/4) = 3/2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  simp [offset, he]
  norm_num

theorem coalescence {H : ℝ} (hH : 0 < H) :
    offset (9/4 - (9*H^2/4)/H^2) = 0 := by
  rw [show 9/4 - (9*H^2/4)/H^2 = 0 by field_simp; ring]
  simp [offset]

theorem heavy {H x : ℝ} (hH : 0 < H) (hx : 9*H^2/4 < x) :
    ∃ μ : ℝ, 0 < μ ∧ offset (9/4 - x/H^2) = I * ↑μ := by
  have ht : 9/4 - x/H^2 < 0 := sub_neg.mpr
    ((lt_div_iff₀ (sq_pos_of_pos hH)).mpr (by linarith))
  exact ⟨_, Real.sqrt_pos.mpr (neg_pos.mpr ht), ite_eq_right ht.not_ge⟩

/-- Count multiplicities, including modes exactly on the threshold. -/
theorem at_most_one (m ρ : ι → ℝ) (T : ℝ) :
    Fintype.card {i // T < (hermitian m ρ).eigenvalues i} ≤
      Fintype.card {i // T < m i} + 1 := by
  have h := crossing m ρ (· ≤ T) (by intro x y h₁ h₂; linarith)
  simp only [← not_le]
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
  omega

theorem complementary (m ρ : ι → ℝ) (H : ℝ) (hm : ∀ i, m i ≤ 9*H^2/4) :
    Fintype.card {i // 9*H^2/4 < (hermitian m ρ).eigenvalues i} ≤ 1 := by
  have h := at_most_one m ρ (9*H^2/4)
  have hempty : IsEmpty {i // 9*H^2/4 < m i} := ⟨fun i => (hm i).not_gt i.property⟩
  simpa [Fintype.card_eq_zero] using h

theorem negative_survives (m ρ : ι → ℝ) (hm : 2 ≤ Fintype.card {i // m i < 0}) :
    ∃ x ∈ spectrum ℝ (effective m ρ), x < 0 := by
  have h := crossing m ρ (· < 0) (by intro x y h₁ h₂; linarith)
  obtain ⟨i, hi⟩ := (Fintype.card_pos_iff.mp
    (show 0 < Fintype.card {i // (hermitian m ρ).eigenvalues i < 0} by omega)).some
  exact ⟨_, (hermitian m ρ).eigenvalues_mem_spectrum_real i, hi⟩

/- At fixed squared norm, alignment maximizes the left side of D.1 and
minimizes the right. This statement includes a threshold bare eigenvalue. -/
omit [DecidableEq ι] in
theorem optimal (m ρ : Option ι → ℝ) {T r : ℝ} (hl : m none ≤ T)
    (hd : ∀ i, T < m (some i)) (hn : r^2 = ∑ i, ρ i ^ 2) :
    ρ none ^ 2 ≤ r^2 ∧
    T - m none ≤ (T - m none) * (1 + ∑ i, ρ (some i)^2 / (m (some i) - T)) := by
  constructor
  · rw [hn]; exact Finset.single_le_sum (f := fun i => ρ i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ none)
  · exact le_mul_of_one_le_right (sub_nonneg.mpr hl)
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
        div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hd i).le)))

theorem aligned (m ρ : Option ι → ℝ) (T : ℝ) (hd : ∀ i, T < m (some i))
    (hρ : ∀ i, ρ (some i) = 0) :
    (∀ z ∈ spectrum ℝ (effective m ρ), T < z) ↔ T < m none + ρ none ^ 2 := by
  rw [threshold _ _ _ hd]
  simp only [hρ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    Finset.sum_const_zero, add_zero, mul_one]
  constructor <;> intro <;> linarith

end Nilpotent.AppD
