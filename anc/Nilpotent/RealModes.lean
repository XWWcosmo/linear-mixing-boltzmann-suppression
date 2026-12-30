import Nilpotent.Homogeneous

/-! # Real spectral tests connected to the complex homogeneous Euler–Lagrange problem -/
noncomputable section
namespace Nilpotent.Homogeneous
open Matrix Complex Nilpotent.Stability
open scoped Matrix ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extension to complex coordinates preserves the real spectrum. -/
theorem lift_spectrum (A : Matrix ι ι ℝ) :
    spectrum ℝ (A.map Complex.ofReal) = spectrum ℝ A := by
  ext t
  have h : (algebraMap ℝ (Matrix ι ι ℂ) t - A.map Complex.ofReal) =
      ofRealHom.mapMatrix (algebraMap ℝ (Matrix ι ι ℝ) t - A) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.sub_apply, Matrix.map_apply, algebraMap_matrix_apply]
    change _ = Complex.ofReal ((algebraMap ℝ (Matrix ι ι ℝ) t - A) i j)
    rw [Matrix.sub_apply, ofReal_sub, algebraMap_matrix_apply]
    split <;> simp
  rw [spectrum.mem_iff, spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, h,
    ← RingHom.map_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  simp

theorem lift_pos (A : Matrix ι ι ℝ) (ha : A.IsHermitian) :
    (A.map Complex.ofReal).PosDef ↔ A.PosDef := by
  have h : (A.map Complex.ofReal).IsHermitian := by
    change (A.map Complex.ofReal)ᴴ = _
    have he : Aᵀ = A := isHermitian_iff_isSymm.mp ha
    ext i j
    simp [show A j i = A i j from congrFun (congrFun he i) j]
  have he := lift_spectrum A
  rw [h.spectrum_real_eq_range_eigenvalues, ha.spectrum_real_eq_range_eigenvalues] at he
  rw [h.posDef_iff_eigenvalues_pos, ha.posDef_iff_eigenvalues_pos]
  constructor
  · intro h₁ i
    obtain ⟨j, hj⟩ := show ha.eigenvalues i ∈ Set.range h.eigenvalues by
      rw [he]; exact ⟨i, rfl⟩
    rw [← hj]; exact h₁ j
  intro h₁ i
  obtain ⟨j, hj⟩ := show h.eigenvalues i ∈ Set.range ha.eigenvalues by
    rw [← he]; exact ⟨i, rfl⟩
  rw [← hj]; exact h₁ j

omit [Fintype ι] in
theorem lift_effective (m ρ : ι → ℝ) (T : ℝ) :
    (effective (fun i => m i - T) ρ).map Complex.ofReal =
      (diagonal (fun i => (m i : ℂ)) + vecMulVec (fun i => (ρ i : ℂ)) (fun i => (ρ i : ℂ))) -
      (T : ℂ) • (1 : Matrix ι ι ℂ) := by
  ext i j
  by_cases hij : i = j
  · subst j; simp [effective, vecMulVec_apply]; ring
  simp [effective, vecMulVec_apply, hij]

variable {C : Matrix ι ι ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem lift_skew (hc : Cᵀ = -C) :
    (C.map Complex.ofReal)ᵀ = -(C.map Complex.ofReal) ∧
    (C.map Complex.ofReal)ᴴ = -(C.map Complex.ofReal) := by
  have he (i j : ι) : C j i = -C i j := congrFun (congrFun hc i) j
  constructor <;> ext i j <;> simp [he i j]

variable {H : ℝ}

theorem test (hH : 0 < H) (hc : Cᵀ = -C) (m ρ : ι → ℝ)
    {Δ f : ℂ} {x : ι → ℂ} (hx : x ≠ 0)
    (he : mode H (diagonal fun i => (m i : ℂ)) (C.map Complex.ofReal)
      (fun i => (ρ i : ℂ)) Δ f x) :
    ((∀ z ∈ spectrum ℝ (effective m ρ), 0 < z) → 0 < Δ.re) ∧
    ((∀ z ∈ spectrum ℝ (effective m ρ), 9*H^2 / 4 < z) → Δ ≠ 3 →
      Δ.re = 3/2 ∧ Δ.im ≠ 0) := by
  have hp (T : ℝ) := (shift m ρ T).trans (lift_pos _ (hermitian _ _)).symm
  obtain ⟨ht, hh⟩ := lift_skew hc
  constructor
  · intro ha
    have h := (hp 0).mp ha
    rw [lift_effective, ofReal_zero, zero_smul, sub_zero] at h
    exact mode_decay hH (diagonal_transpose _) ht hh h hx he
  intro ha hΔ
  have h := (hp _).mp ha
  rw [lift_effective] at h
  exact mode_oscillate hH (diagonal_transpose _) ht hh h hΔ hx he

/-- End-to-end stability tests for a single possibly light direction and
arbitrary finite heavy sector. The signs are determined by (D.1). -/
theorem one_light (hH : 0 < H) {C : Matrix (Option ι) (Option ι) ℝ} (hc : Cᵀ = -C)
    (m ρ : Option ι → ℝ) {Δ f : ℂ} {x : Option ι → ℂ} (hx : x ≠ 0)
    (he : mode H (diagonal fun i => (m i : ℂ)) (C.map Complex.ofReal)
      (fun i => (ρ i : ℂ)) Δ f x) :
    ((∀ i, 0 < m (some i)) →
      ρ none ^ 2 > -m none * (1 + ∑ i, ρ (some i)^2 / m (some i)) → 0 < Δ.re) ∧
    ((∀ i, 9*H^2/4 < m (some i)) →
      ρ none ^ 2 > (9*H^2/4 - m none) *
        (1 + ∑ i, ρ (some i)^2 / (m (some i) - 9*H^2/4)) →
      Δ ≠ 3 → Δ.re = 3/2 ∧ Δ.im ≠ 0) := by
  obtain ⟨hd, ho⟩ := test hH hc m ρ hx he
  constructor
  · intro h₁ h₂
    exact hd ((threshold m ρ 0 h₁).mpr (by simpa using h₂))
  exact fun h₁ h₂ => ho ((threshold m ρ _ h₁).mpr h₂)

end Nilpotent.Homogeneous
