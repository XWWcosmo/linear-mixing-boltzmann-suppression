import Nilpotent.Exclusion
import Nilpotent.Homogeneous

/-!
A largest positive principal frequency, if the model has any, follows from
compactness for the inverse-frequency pencil. This connects the variational
equations of motion in H=1 units to the spectral exclusion in §5.4.
-/
noncomputable section
namespace Nilpotent.TopMode
open Matrix Complex Highest Homogeneous Stability
open scoped Matrix ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ : ι → ℝ) (C m : Matrix ι ι ℝ)

/-- Positive frequencies with an actual homogeneous mode of nonzero entropy amplitude. -/
def modes : Set ℝ :=
  {μ : ℝ | 0 < μ ∧ ∃ f x, x ≠ 0 ∧ mode 1 (m.map Complex.ofReal)
    (C.map Complex.ofReal) (fun i => (ρ i : ℂ)) (3/2 - I*μ) f x}

omit [Fintype ι] in
theorem matrix_eq (Δ : ℂ) :
    pencil 1 (m.map Complex.ofReal + vecMulVec (fun i => (ρ i : ℂ)) (fun i => (ρ i : ℂ)))
      (C.map Complex.ofReal) Δ = indicial ρ C m Δ := by
  ext i j
  simp [pencil, indicial, vecMulVec_apply]
  ring

theorem mode_set (hC : Cᵀ = -C) (hm : m.PosSemidef) : modes ρ C m = roots ρ C m := by
  have hM : (m.map Complex.ofReal)ᵀ = m.map Complex.ofReal := by
    ext i j
    have hij := congrFun (congrFun hm.isHermitian.eq i) j
    simp at hij
    simp [hij]
  have hC' : (C.map Complex.ofReal)ᵀ = -(C.map Complex.ofReal) := by
    ext i j
    have hij : C j i = - C i j := congrFun (congrFun hC i) j
    simp [hij]
  ext μ
  have h3 : 3/2 - I*(μ : ℂ) ≠ 3 := by
    intro he
    have := congrArg Complex.re he
    norm_num at this
  have h0 : 3/2 - I*(μ : ℂ) ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    norm_num at this
  simp only [modes, roots, Set.mem_ofPred, determinant_iff (H := 1) one_pos hM hC' _ h3 h0,
    matrix_eq]

private theorem reciprocal {s : ℝ} (hs : 0 < s) :
    (path (row ρ) (internal C) (m.map Complex.ofReal) s).det = 0 ↔
    s⁻¹ ∈ roots ρ C m := by
  have h := (schur (row ρ) (internal C) (m.map Complex.ofReal) hs).not
  simp only [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, entropy_eq] at h
  exact h.trans (and_iff_right (inv_pos.mpr hs)).symm

/-- Nonempty principal spectrum implies attainment of the largest frequency. -/
theorem attained (hne : (roots ρ C m).Nonempty) :
    ∃ μ, IsGreatest (roots ρ C m) μ := by
  obtain ⟨u, hu⟩ := hne
  have hpos : 0 < u := hu.1
  let D := path (row ρ) (internal C) (m.map Complex.ofReal)
  let S := Set.Icc 0 u⁻¹ ∩ {s | (D s).det = 0}
  have hcont : Continuous D := by unfold D path; fun_prop
  have hcompact : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq hcont.matrix_det continuous_const)
  have hm : u⁻¹ ∈ S := by
    refine ⟨⟨(inv_pos.mpr hpos).le, le_rfl⟩, (reciprocal ρ C m (inv_pos.mpr hpos)).mpr ?_⟩
    rwa [inv_inv]
  obtain ⟨s, hs, hmin⟩ := hcompact.exists_isLeast ⟨u⁻¹, hm⟩
  have hs0 : 0 < s := hs.1.1.lt_of_ne (by
    rintro rfl
    have h : (D 0).det = 0 := hs.2
    simp [D, path] at h)
  refine ⟨s⁻¹, (reciprocal ρ C m hs0).mp hs.2, ?_⟩
  intro y hy
  have hy0 : 0 < y := hy.1
  rw [← inv_le_inv₀ (inv_pos.mpr hs0) hy0, inv_inv]
  rcases le_total u y with hu' | hu'
  · apply hmin
    refine ⟨⟨(inv_pos.mpr hy0).le, (inv_le_inv₀ hy0 hpos).mpr hu'⟩,
      (reciprocal ρ C m (inv_pos.mpr hy0)).mpr ?_⟩
    rwa [inv_inv]
  exact hs.1.2.trans ((inv_le_inv₀ hpos hy0).mpr hu')

/-- In every such model with any positive principal oscillation there is a highest one.
    The bound holds there on every eigenvector of iA. The empty case is explicit. -/
theorem dichotomy (hC : Cᵀ = -C) (hm : m.PosSemidef) :
    modes ρ C m = ∅ ∨ ∃ μ, IsGreatest (modes ρ C m) μ ∧
      ∀ (ν : ℝ) (v : Unit ⊕ ι → ℂ), v ≠ 0 →
        rotation (row ρ) (internal C) *ᵥ v = ν • v → |ν| ≤ μ/2 + 9/(8*μ) := by
  rw [mode_set ρ C m hC hm]
  rcases (roots ρ C m).eq_empty_or_nonempty with h | h
  · exact Or.inl h
  obtain ⟨μ, hμ⟩ := attained ρ C m h
  exact Or.inr ⟨μ, hμ, fun _ _ hv he => physical ρ hC hm hμ hv he⟩

/-- A nonzero-coupling test of the nonempty alternative: one entropy direction,
    H=1, bare mass 2, mixing 3/2. -/
theorem nonempty_example :
    IsGreatest (modes (fun _ : Unit => 3/2) 0 ((4 : ℝ) • 1)) 2 := by
  rw [mode_set _ _ _ (by simp) (PosDef.one.posSemidef.smul (by norm_num))]
  have hc (μ : ℝ) :
      (indicial (fun _ : Unit => 3/2) 0 ((4 : ℝ) • 1) (3/2 - I*μ)).det =
        ((4 - μ^2 : ℝ) : ℂ) := by
    rw [Matrix.det_unique]
    simp [indicial]
    ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · rw [hc]; norm_num
  intro y hy
  have he := hy.2
  rw [hc, Complex.ofReal_eq_zero] at he
  nlinarith

end Nilpotent.TopMode
