import Mathlib.Tactic.Module
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Highest frequency bound (5.14) for the Hermitian pencil of §5.4.
Use the inverse frequency as path parameter. The starting matrix is exactly
the identity, avoiding any unquantified assumption about large frequencies.
-/

noncomputable section
open Matrix Complex Set
open scoped Matrix ComplexOrder
namespace Nilpotent.Highest

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem witness {M : Matrix ι ι ℂ} (hh : M.IsHermitian) (h : ¬ M.PosSemidef) :
    ∃ v : ι → ℂ, ‖v‖ = 1 ∧ (star v ⬝ᵥ (M *ᵥ v)).re ≤ 0 := by
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hh] at h
  push Not at h
  obtain ⟨v, hv⟩ := h
  have hn : v ≠ 0 := by intro hz; simp [hz] at hv
  have hneg : (star v ⬝ᵥ (M *ᵥ v)).re < 0 := by
    apply lt_of_not_ge
    intro hge
    exact hv (Complex.nonneg_iff.mpr ⟨hge, (Complex.conj_eq_iff_im.mp
      (hh.star_dotProduct_mulVec_comm v v)).symm⟩)
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · rw [star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le)

/-- The first singularity of a Hermitian path beginning at I is positive semidefinite. -/
theorem endpoint {B : ℝ → Matrix ι ι ℂ} {b : ℝ} (hb : 0 < b) (h0 : B 0 = 1)
    (hC : Continuous B) (hH : ∀ s, (B s).IsHermitian)
    (hU : ∀ s, 0 < s → s < b → IsUnit (B s)) : (B b).PosSemidef := by
  let K := Metric.sphere (0 : ι → ℂ) 1
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F := {s : ℝ | (B s).PosSemidef}
  let bad := {p : ℝ × K | (star p.2.val ⬝ᵥ (B p.1 *ᵥ p.2.val)).re ≤ 0}
  let G := Prod.fst '' bad
  have hF : IsClosed F := isClosed_setOfPred_posSemidef.preimage hC
  have hG : IsClosed G := by
    apply isClosedMap_fst_of_compactSpace bad
    exact isClosed_le (Complex.continuous_re.comp
      ((continuous_subtype_val.comp continuous_snd).star.dotProduct
        ((hC.comp continuous_fst).matrix_mulVec (continuous_subtype_val.comp continuous_snd))))
      continuous_const
  have hcover : Ico 0 b ⊆ F ∪ G := by
    intro s _
    by_cases hs : (B s).PosSemidef
    · exact Or.inl hs
    obtain ⟨v, hv, hneg⟩ := witness (hH s) hs
    exact Or.inr ⟨(s, ⟨v, by simpa [K, Metric.mem_sphere] using hv⟩), hneg, rfl⟩
  have hsubset : Ico 0 b ⊆ F := by
    intro s hs
    by_contra hbad
    have hfirst : (Ico 0 b ∩ F).Nonempty := by
      refine ⟨0, ⟨le_rfl, hb⟩, ?_⟩
      change (B 0).PosSemidef
      rw [h0]
      exact PosDef.one.posSemidef
    obtain ⟨t, ht, hp, ⟨w, hw, he⟩⟩ :=
      isPreconnected_closed_iff.mp isPreconnected_Ico F G hF hG hcover hfirst
        ⟨s, hs, (hcover hs).resolve_left hbad⟩
    have hu : IsUnit (B t) := by
      rcases ht.1.eq_or_lt with heq | hlt
      · rw [← heq, h0]; exact isUnit_one
      exact hU _ hlt ht.2
    have hne : w.2.val ≠ 0 := by
      have hn := w.2.property
      intro heq
      simp [K, heq] at hn
    have hpd := (PosSemidef.posDef_iff_isUnit hp).mpr hu
    have hpos := hpd.re_dotProduct_pos hne
    change (star w.2.val ⬝ᵥ (B w.1 *ᵥ w.2.val)).re ≤ 0 at hw
    rw [show w.1 = t from he] at hw
    exact (not_lt.mpr hw) hpos
  apply hF.closure_subset
  apply closure_mono hsubset
  rw [closure_Ico hb.ne]
  exact ⟨hb.le, le_rfl⟩

/-- The dimensionless Hermitian rotation generator. -/ 
def rotation (R : Matrix Unit ι ℂ) (K : Matrix ι ι ℂ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
  fromBlocks 0 R Rᴴ K

def shiftedMass (M : Matrix ι ι ℂ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
  fromBlocks 0 0 0 (M - (9 / 4 : ℝ) • 1)

/-- (5.1) at Δ = 3/2 - iµ, in H units, R = iρᵀ/(2H), K = iC/H, M = m²/H². -/
def entropy (R : Matrix Unit ι ℂ) (K M : Matrix ι ι ℂ) (μ : ℝ) : Matrix ι ι ℂ :=
  (-(μ^2) - 9 / 4) • (1 : Matrix ι ι ℂ) + (2 * μ) • K + M + (4 : ℝ) • (Rᴴ * R)

/-- -s² D(1/s), extended continuously at s=0. -/
def path (R : Matrix Unit ι ℂ) (K M : Matrix ι ι ℂ) (s : ℝ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ :=
  1 + (-2 * s) • rotation R K + (-(s^2)) • shiftedMass M

variable (R : Matrix Unit ι ℂ) {K M : Matrix ι ι ℂ}

omit [Fintype ι] in
theorem path_blocks (K M : Matrix ι ι ℂ) (s : ℝ) :
    path R K M s = fromBlocks 1 ((-2 * s) • R) ((-2 * s) • Rᴴ)
        (1 + (-2 * s) • K + (-(s^2)) • (M - (9/4 : ℝ) • 1)) := by
  unfold path rotation shiftedMass
  rw [← fromBlocks_one (l := Unit) (m := ι), fromBlocks_smul, fromBlocks_smul,
    fromBlocks_add, fromBlocks_add]
  simp

theorem schur (K M : Matrix ι ι ℂ) {s : ℝ} (hs : 0 < s) :
    IsUnit (path R K M s) ↔ IsUnit (entropy R K M s⁻¹) := by
  let _ : Invertible (1 : Matrix Unit Unit ℂ) := invertibleOne
  rw [path_blocks, isUnit_fromBlocks_iff_of_invertible₁₁, invOf_one, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul]
  have hsc : (1 + (-2 * s) • K + (-(s^2)) • (M - (9/4 : ℝ) • 1)) -
      (-2 * s) • ((-2 * s) • (Rᴴ * R)) = (-(s^2)) • entropy R K M s⁻¹ := by
    unfold entropy
    rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      show -(s^2) * (-(s⁻¹ ^ 2) - 9 / 4) = 1 + 9 / 4 * s^2 by field_simp; ring,
      show -(s^2) * (2 * s⁻¹) = -2 * s by field_simp]
    module
  rw [hsc]
  let u : ℝˣ := Units.mk0 (-(s^2)) (neg_ne_zero.mpr (pow_ne_zero _ hs.ne'))
  exact isUnit_smul_iff u _

theorem path_endpoint (hK : K.IsHermitian) (hM : M.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) (htop : ∀ t : ℝ, μ < t → IsUnit (entropy R K M t)) :
    (path R K M μ⁻¹).PosSemidef := by
  apply endpoint (inv_pos.mpr hμ)
  · simp [path]
  · unfold path
    fun_prop
  · intro s
    have hJ : (rotation R K).IsHermitian := isHermitian_zero.fromBlocks rfl hK
    have hN : (shiftedMass M).IsHermitian := isHermitian_zero.fromBlocks (by simp)
      (hM.isHermitian.sub (isHermitian_one.smul (by exact star_trivial _)))
    exact (isHermitian_one.add (hJ.smul (by exact star_trivial _))).add
      (hN.smul (by exact star_trivial _))
  · intro s hs hlt
    rw [schur R K M hs]
    exact htop _ ((inv_lt_inv₀ (inv_pos.mpr hs) hμ).mp (by rwa [inv_inv]))

theorem shifted_lower (hM : M.PosSemidef) :
    (shiftedMass M + (9 / 4 : ℝ) • 1).PosSemidef := by
  have hd : shiftedMass M + (9 / 4 : ℝ) • 1 =
      fromBlocks ((9 / 4 : ℝ) • (1 : Matrix Unit Unit ℂ)) 0 0 M := by
    unfold shiftedMass
    rw [← fromBlocks_one (l := Unit) (m := ι), fromBlocks_smul, fromBlocks_add]
    simp
  rw [hd]
  have hA : ((9 / 4 : ℝ) • (1 : Matrix Unit Unit ℂ)).PosSemidef :=
    PosDef.one.posSemidef.smul (by norm_num)
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.isHermitian.fromBlocks (by simp) hM.isHermitian)
  intro v
  rw [fromBlocks_mulVec]
  simpa only [zero_mulVec, add_zero, zero_add,
    dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.star_apply, Function.comp_apply] using
      add_nonneg (hA.dotProduct_mulVec_nonneg (v ∘ Sum.inl))
        (hM.dotProduct_mulVec_nonneg (v ∘ Sum.inr))

/-- (5.14), for every eigenvalue of the dimensionless Hermitian rotation generator.
    Even a positive upper cutoff on all real entropy roots suffices. -/
theorem bound (hK : K.IsHermitian) (hM : M.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) (htop : ∀ t : ℝ, μ < t → IsUnit (entropy R K M t))
    {ξ : ℝ} {v : Unit ⊕ ι → ℂ} (hv : v ≠ 0) (he : rotation R K *ᵥ v = ξ • v) :
    ξ ≤ μ / 2 + 9 / (8 * μ) := by
  have hq := (path_endpoint R hK hM hμ htop).re_dotProduct_nonneg v
  have hm := (shifted_lower hM).re_dotProduct_nonneg v
  have hp := (PosDef.one (n := Unit ⊕ ι) (R := ℂ)).re_dotProduct_pos hv
  simp only [path, add_mulVec, smul_mulVec, one_mulVec, he, dotProduct_add, dotProduct_smul,
    RCLike.re_eq_complex_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hq hm hp
  field_simp
  apply le_of_mul_le_mul_right _ hp
  field_simp at hq
  linarith

/-- All singular frequencies of (5.1) on the principal line, in units H=1.
The clock direction is excluded. -/
def frequencies (R : Matrix Unit ι ℂ) (K M : Matrix ι ι ℂ) : Set ℝ :=
  {μ | 0 < μ ∧ (entropy R K M μ).det = 0}

theorem highest (hK : K.IsHermitian) (hM : M.PosSemidef)
    {μ : ℝ} (hμ : IsGreatest (frequencies R K M) μ)
    {ξ : ℝ} {v : Unit ⊕ ι → ℂ} (hv : v ≠ 0) (he : rotation R K *ᵥ v = ξ • v) :
    ξ ≤ μ / 2 + 9 / (8 * μ) := by
  apply bound R hK hM hμ.1.1 _ hv he
  intro t ht
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact fun heq => (not_le.mpr ht) (hμ.2 ⟨hμ.1.1.trans ht, heq⟩)

section Physical
/-- Work in units H=1. The entropy index is arbitrary and the clock is Unit. -/
def row (ρ : ι → ℝ) : Matrix Unit ι ℂ :=
  Matrix.of fun _ i => Complex.I * ρ i / 2

def internal (C : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => Complex.I * C i j

def indicial (ρ : ι → ℝ) (C m : Matrix ι ι ℝ) (Δ : ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    Δ * (Δ - 3) * (1 : Matrix ι ι ℂ) i j + (3 - 2 * Δ) * C i j + m i j + ρ i * ρ j

omit [Fintype ι] [DecidableEq ι] in
theorem internal_hermitian {C : Matrix ι ι ℝ} (hC : Cᵀ = -C) : (internal C).IsHermitian := by
  ext i j
  have hij : C j i = -C i j := congrFun (congrFun hC i) j
  simp [internal, hij, mul_comm]

omit [DecidableEq ι] in
theorem real_mass {m : Matrix ι ι ℝ} (hm : m.PosSemidef) : (m.map Complex.ofReal).PosSemidef := by
  have hh : (m.map Complex.ofReal).IsHermitian := by
    ext i j
    have hij := congrFun (congrFun hm.isHermitian.eq i) j
    simp at hij
    simp [hij]
  apply PosSemidef.of_dotProduct_mulVec_nonneg hh
  intro v
  refine Complex.nonneg_iff.mpr ⟨?_, (Complex.conj_eq_iff_im.mp
    (hh.star_dotProduct_mulVec_comm v v)).symm⟩
  have hr := hm.dotProduct_mulVec_nonneg (fun i => (v i).re)
  have hi := hm.dotProduct_mulVec_nonneg (fun i => (v i).im)
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial] at hr hi
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_apply, Complex.re_sum,
    Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, neg_mul, sub_neg_eq_add,
    Finset.sum_add_distrib]
  exact add_nonneg hr hi

omit [Fintype ι] in
theorem entropy_eq (ρ : ι → ℝ) (C m : Matrix ι ι ℝ) (μ : ℝ) :
    entropy (row ρ) (internal C) (m.map Complex.ofReal) μ =
      indicial ρ C m (3/2 - Complex.I * μ) := by
  ext i j
  simp only [entropy, indicial, row, internal, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, of_apply,
    Matrix.mul_apply, Fintype.sum_unique, conjTranspose_apply, Complex.real_smul, Complex.star_def,
    map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_mul]
  ring_nf
  simp [Complex.I_sq]
  ring

def roots (ρ : ι → ℝ) (C m : Matrix ι ι ℝ) : Set ℝ :=
  {μ | 0 < μ ∧ (indicial ρ C m (3/2 - Complex.I * μ)).det = 0}

omit [Fintype ι] [DecidableEq ι] in
theorem imag_rotation (ρ : ι → ℝ) (C : Matrix ι ι ℝ) (i j : Unit ⊕ ι) :
    star (rotation (row ρ) (internal C) i j) = - rotation (row ρ) (internal C) i j := by
  cases i <;> cases j <;> simp [rotation, row, internal, neg_div]

/-- The bound (5.14) on the absolute rotation frequencies, directly for the
    real mass matrix and antisymmetric internal rotation of (5.1). -/
theorem physical (ρ : ι → ℝ) {C m : Matrix ι ι ℝ} (hC : Cᵀ = -C) (hm : m.PosSemidef)
    {μ : ℝ} (hμ : IsGreatest (roots ρ C m) μ)
    {ν : ℝ} {v : Unit ⊕ ι → ℂ} (hv : v ≠ 0)
    (he : rotation (row ρ) (internal C) *ᵥ v = ν • v) :
    |ν| ≤ μ / 2 + 9 / (8 * μ) := by
  have htop : IsGreatest (frequencies (row ρ) (internal C) (m.map Complex.ofReal)) μ := by
    simpa only [frequencies, entropy_eq, roots] using hμ
  have hflip : rotation (row ρ) (internal C) *ᵥ star v = (-ν) • star v := by
    have hf := congrArg star he
    rw [star_smul, star_trivial ν] at hf
    rw [neg_smul, ← hf]
    funext i
    simp only [mulVec, dotProduct, Pi.neg_apply, Pi.star_apply, star_sum, star_mul, imag_rotation,
      mul_neg, Finset.sum_neg_distrib, neg_neg, mul_comm]
  rw [abs_le']
  exact ⟨highest _ (internal_hermitian hC) (real_mass hm) htop hv he,
    highest _ (internal_hermitian hC) (real_mass hm) htop (star_ne_zero.mpr hv) hflip⟩

end Physical
end Nilpotent.Highest
