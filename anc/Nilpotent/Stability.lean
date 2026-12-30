import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Appendix D. Homogeneous stability

In the bare mass eigenbasis the index `none` denotes the distinguished light
direction and the `some i` denote all heavier directions, without restriction on
their number. All mass parameters are signed squared masses.
-/
namespace Nilpotent.Stability
noncomputable section
open Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι]
variable (d r y : ι → ℝ)

def denom (d r : ι → ℝ) : ℝ := 1 + ∑ i, r i ^ 2 / d i

theorem denom_pos (hd : ∀ i, 0 < d i) : 0 < denom d r := by
  unfold denom
  exact add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hd i).le)

def energy (b c x : ℝ) : ℝ :=
  b * x^2 + (∑ i, d i * y i ^ 2) + (c*x + ∑ i, r i * y i)^2

theorem completed (hd : ∀ i, 0 < d i) (b c x : ℝ) :
    let s := c*x / denom d r
    energy d r y b c x =
      (b + c^2 / denom d r) * x^2 +
        (∑ i, d i * (y i + r i * s / d i)^2) +
        (c*x + (∑ i, r i * y i) - s)^2 := by
  intro s
  have hs : s * denom d r = c*x := div_mul_cancel₀ _ (denom_pos d r hd).ne'
  have hp : (∑ i, d i * (y i + r i * s / d i)^2) =
      (∑ i, d i * y i ^ 2) + 2*s*(∑ i, r i * y i) + s^2*(denom d r - 1) := by
    rw [denom, add_sub_cancel_left, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hd i
    field_simp
    ring
  have hx : c^2 / denom d r * x^2 = s * (c*x) := by
    unfold s
    ring
  unfold energy
  rw [hp, add_mul, hx]
  linear_combination -s * hs

theorem minimum (hd : ∀ i, 0 < d i) (b c x : ℝ) :
    energy d r (fun i => -(r i * (c*x / denom d r) / d i)) b c x =
      (b + c^2 / denom d r) * x^2 := by
  let s := c*x / denom d r
  have hs : s * denom d r = c*x := div_mul_cancel₀ _ (denom_pos d r hd).ne'
  have ht : (∑ i, r i * -(r i * s / d i)) = -s * (denom d r - 1) := by
    rw [denom, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [completed d r _ hd]
  change _ + (∑ i, d i * (-(r i * s / d i) + r i * s / d i)^2) +
    (c*x + (∑ i, r i * -(r i * s / d i)) - s)^2 = _
  rw [ht, show c*x + -s * (denom d r - 1) - s = 0 by linarith]
  simp

theorem energy_iff (hd : ∀ i, 0 < d i) (b c : ℝ) :
    (∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < energy d r y b c x) ↔
      c^2 > -b * denom d r := by
  have hp := denom_pos d r hd
  rw [gt_iff_lt, ← lt_div_iff₀ hp, neg_lt_iff_pos_add]
  constructor
  · intro h
    have h1 := h 1 (fun i => -(r i * (c*1 / denom d r) / d i)) (Or.inl one_ne_zero)
    rw [minimum d r hd] at h1
    simpa [add_comm] using h1
  intro h x y hxy
  by_cases hx : x = 0
  · subst x
    have hy := hxy.resolve_left (not_not.mpr rfl)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    have hs : 0 < ∑ i, d i * y i ^ 2 := by
      apply Finset.sum_pos'
      · exact fun j _ => mul_nonneg (hd j).le (sq_nonneg _)
      · exact ⟨i, Finset.mem_univ i, mul_pos (hd i) (sq_pos_of_ne_zero hi)⟩
    simp only [energy, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_add]
    exact add_pos_of_pos_of_nonneg hs (sq_nonneg _)
  rw [completed d r y hd]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos (by linarith) (sq_pos_of_ne_zero hx))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hd i).le (sq_nonneg _))) (sq_nonneg _)

variable [DecidableEq ι]

def effective (m ρ : ι → ℝ) : Matrix ι ι ℝ := diagonal m + vecMulVec ρ ρ

omit [Fintype ι] in
theorem hermitian (m ρ : ι → ℝ) : (effective m ρ).IsHermitian := by
  refine (isHermitian_diagonal m).add ?_
  unfold IsHermitian
  ext i j
  simp [vecMulVec_apply, mul_comm]

theorem form (m ρ v : Option ι → ℝ) :
    star v ⬝ᵥ (effective m ρ *ᵥ v) =
      energy (fun i => m (some i)) (fun i => ρ (some i)) (fun i => v (some i))
        (m none) (ρ none) (v none) := by
  rw [effective, add_mulVec, dotProduct_add, vecMulVec_mulVec, dotProduct_smul,
    star_trivial, dotProduct_comm v ρ]
  simp only [dotProduct, mulVec_diagonal, Fintype.sum_option,
    energy, pow_two, mul_left_comm]
  rfl

theorem shift (m ρ : ι → ℝ) (T : ℝ) :
    (∀ z ∈ spectrum ℝ (effective m ρ), T < z) ↔
      (effective (fun i => m i - T) ρ).PosDef := by
  have hsh : effective (fun i => m i - T) ρ = effective m ρ -
      algebraMap ℝ (Matrix ι ι ℝ) T := by
    rw [effective, effective, Matrix.algebraMap_eq_diagonal, add_sub_right_comm, diagonal_sub]
    rfl
  have hm : ∀ z, z ∈ spectrum ℝ (effective (fun i => m i - T) ρ) ↔
      z + T ∈ spectrum ℝ (effective m ρ) := by
    intro z
    rw [hsh, spectrum.mem_iff, spectrum.mem_iff, map_add,
      sub_sub_eq_add_sub]
  have hA := hermitian (fun i => m i - T) ρ
  rw [hA.posDef_iff_eigenvalues_pos]
  constructor
  · intro h i
    have hi := h (hA.eigenvalues i + T) ((hm _).mp (hA.eigenvalues_mem_spectrum_real i))
    linarith
  intro h z hz
  have hz' := (hm (z - T)).mpr (by simpa using hz)
  rw [hA.spectrum_real_eq_range_eigenvalues] at hz'
  obtain ⟨i, hi⟩ := hz'
  linarith [h i]

/-- Appendix D.1, stated for the actual spectrum of the rank-one update. -/
theorem threshold (m ρ : Option ι → ℝ) (T : ℝ) (hd : ∀ i, T < m (some i)) :
    (∀ z ∈ spectrum ℝ (effective m ρ), T < z) ↔
      ρ none ^ 2 > (T - m none) * (1 + ∑ i, ρ (some i)^2 / (m (some i) - T)) := by
  rw [shift, posDef_iff_dotProduct_mulVec, and_iff_right (hermitian _ _)]
  have he := energy_iff (fun i => m (some i) - T) (fun i => ρ (some i))
    (fun i => sub_pos.mpr (hd i)) (m none - T) (ρ none)
  rw [neg_sub] at he
  refine Iff.trans ?_ he
  constructor
  · intro h x y hv
    let v : Option ι → ℝ := fun i => Option.elim i x y
    have hn : v ≠ 0 := by
      intro h0
      rcases hv with hx | hy
      · exact hx (congrFun h0 none)
      · exact hy (funext fun i => congrFun h0 (some i))
    simpa only [form, v, Option.elim] using h hn
  intro h v hv
  rw [form]
  apply h
  by_contra! hn
  apply hv
  funext i
  cases i with
  | none => exact hn.1
  | some i => exact congrFun hn.2 i

open scoped ComplexOrder ComplexConjugate

/-- Determinant in (5.1), allowing Hermitian masses and skew-Hermitian rotation. -/
def pencil (H : ℝ) (M C : Matrix ι ι ℂ) (Δ : ℂ) : Matrix ι ι ℂ :=
  ((H : ℂ)^2 * Δ * (Δ - 3)) • (1 : Matrix ι ι ℂ) + ((H : ℂ) * (3 - 2*Δ)) • C + M

def gamma (H : ℝ) (Δ : ℂ) := (H : ℂ) * (3 / 2 - Δ)

def shifted (H : ℝ) (M : Matrix ι ι ℂ) :=
  M - Complex.ofReal (9 * H^2 / 4) • (1 : Matrix ι ι ℂ)

variable {H : ℝ} {M C : Matrix ι ι ℂ} {Δ : ℂ}

omit [Fintype ι] in
theorem rewrite_pencil (H : ℝ) (M C : Matrix ι ι ℂ) (Δ : ℂ) :
    pencil H M C Δ = gamma H Δ ^ 2 • (1 : Matrix ι ι ℂ) +
      (2 * gamma H Δ) • C + shifted H M := by
  unfold pencil shifted gamma
  rw [show (H : ℂ)^2 * Δ * (Δ - 3) =
    ((H : ℂ) * (3 / 2 - Δ))^2 - Complex.ofReal (9 * H^2 / 4) by push_cast; ring,
    show (H : ℂ) * (3 - 2*Δ) = 2 * (↑H * (3 / 2 - Δ)) by ring, sub_smul]
  abel

omit [DecidableEq ι] in
theorem skew_contraction (hC : Cᴴ = -C) (v : ι → ℂ) :
    (star v ⬝ᵥ C *ᵥ v).re = 0 := by
  have he : star v ⬝ᵥ C *ᵥ v = -conj (star v ⬝ᵥ C *ᵥ v) := by
    conv_lhs => rw [star_dotProduct, star_mulVec, hC, vecMul_neg, neg_dotProduct,
      ← dotProduct_mulVec, star_neg, Complex.star_def]
  have := congrArg Complex.re he
  simp only [Complex.neg_re, Complex.conj_re] at this
  linarith

private theorem contracted (hC : Cᴴ = -C) (hM : (shifted H M).IsHermitian)
    {v : ι → ℂ} (hv : v ≠ 0) (hr : pencil H M C Δ *ᵥ v = 0) :
    (gamma H Δ).re * (‖gamma H Δ‖^2 * (star v ⬝ᵥ v).re +
      (star v ⬝ᵥ shifted H M *ᵥ v).re) = 0 := by
  have hc := congrArg (fun y => star v ⬝ᵥ y) hr
  rw [rewrite_pencil, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_zero, smul_eq_mul, smul_eq_mul] at hc
  have hn := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).2.symm
  have hm : (star v ⬝ᵥ shifted H M *ᵥ v).im = 0 :=
    hM.im_star_dotProduct_mulVec_self v
  have he := congrArg (fun t : ℂ => (t * conj (gamma H Δ)).re) hc
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_im, Complex.conj_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    Complex.zero_re, hn, hm, skew_contraction hC v] at he
  rw [Complex.sq_norm, Complex.normSq_apply]
  linear_combination he

omit [Fintype ι] in
theorem shifted_hermitian (H : ℝ) (hM : M.IsHermitian) : (shifted H M).IsHermitian := by
  exact hM.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))

private theorem mag_lt (hC : Cᴴ = -C) (hM : M.PosDef)
    (hr : (pencil H M C Δ).det = 0) (hne : (gamma H Δ).re ≠ 0) :
    ‖gamma H Δ‖^2 < 9 * H^2 / 4 := by
  obtain ⟨v, hv, hp⟩ := exists_mulVec_eq_zero_iff.mpr hr
  have he := (mul_eq_zero.mp (contracted hC (shifted_hermitian H hM.isHermitian) hv hp)).resolve_left hne
  have hn := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1
  have hm := (Complex.pos_iff.mp (hM.dotProduct_mulVec_pos hv)).1
  rw [shifted, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at he
  apply lt_of_mul_lt_mul_right _ hn.le
  linarith

private theorem gamma_re (H : ℝ) (Δ : ℂ) :
    (gamma H Δ).re = H * (3 / 2 - Δ.re) := by
  norm_num [gamma]

/-- First sufficient test. Every root of (5.1) has positive real weight. -/
theorem decay (hH : 0 < H) (hC : Cᴴ = -C) (hM : M.PosDef)
    (hr : (pencil H M C Δ).det = 0) : 0 < Δ.re := by
  by_contra! hneg
  have hbound : 3 * H / 2 ≤ (gamma H Δ).re := by rw [gamma_re]; nlinarith
  have hp : 0 < (gamma H Δ).re := by linarith
  have hnorm := mag_lt hC hM hr hp.ne'
  rw [Complex.sq_norm, Complex.normSq_apply] at hnorm
  nlinarith [sq_nonneg (gamma H Δ).im]

/-- Second sufficient test. Every root has the common real part and oscillates.
No simplicity assumption on the roots is required for this statement. -/
theorem oscillate (hH : 0 < H) (hC : Cᴴ = -C) (hM : (shifted H M).PosDef)
    (hr : (pencil H M C Δ).det = 0) : Δ.re = 3 / 2 ∧ Δ.im ≠ 0 := by
  obtain ⟨v, hv, hp⟩ := exists_mulVec_eq_zero_iff.mpr hr
  have he := contracted hC hM.isHermitian hv hp
  have hn := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1
  have hm := (Complex.pos_iff.mp (hM.dotProduct_mulVec_pos hv)).1
  have hg := (mul_eq_zero.mp he).resolve_right
    (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hn.le) hm).ne'
  have hg0 : gamma H Δ ≠ 0 := by
    intro hz
    rw [rewrite_pencil, hz] at hp
    simp at hp
    rw [hp, dotProduct_zero, Complex.zero_re] at hm
    exact lt_irrefl _ hm
  constructor
  · rw [gamma_re] at hg
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left hH.ne')).symm
  intro hi
  apply hg0
  apply Complex.ext hg
  norm_num [gamma, hi]


private theorem null_intersection (m ρ : ι → ℝ) (P : ℝ → Prop)
    (hp : ∀ a b, P a → ¬ P b → a < b) (v : ι → ℝ)
    (hv : ∀ i, v i ≠ 0 → P (m i)) (ho : ρ ⬝ᵥ v = 0)
    (hv' : ∀ i, P ((hermitian m ρ).eigenvalues i) →
      (star ((hermitian m ρ).eigenvectorUnitary.val) *ᵥ v) i = 0) : v = 0 := by
  let U := (hermitian m ρ).eigenvectorUnitary
  let eig := (hermitian m ρ).eigenvalues
  let w := star U.val *ᵥ v
  have hu : U.val *ᵥ w = v := by
    unfold w
    rw [mulVec_mulVec, show U.val * star U.val = 1 from Unitary.coe_mul_star_self U, one_mulVec]
  have he : ∀ x : ι → ℝ, v ⬝ᵥ (U.val *ᵥ x) = w ⬝ᵥ x := by
    intro x
    rw [dotProduct_mulVec]
    have : w = v ᵥ* U.val := by
      unfold w
      rw [← star_trivial (star U.val *ᵥ v), star_mulVec, star_trivial v,
        ← Matrix.star_eq_conjTranspose, star_star]
    rw [this]
  have hn : (∑ i, v i ^ 2) = ∑ i, w i ^ 2 := by
    simpa [hu, dotProduct, pow_two] using he w
  have hm : (∑ i, m i * v i ^ 2) = ∑ i, eig i * w i ^ 2 := by
    have hdiag : effective m ρ = U.val * diagonal eig * star U.val := by
      simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
        Function.id_comp, U, eig] using (hermitian m ρ).spectral_theorem
    have h' := congrArg (fun M => v ⬝ᵥ M *ᵥ v) hdiag
    rw [← mulVec_mulVec, ← mulVec_mulVec, he, effective, add_mulVec, vecMulVec_mulVec,
      ho, MulOpposite.op_zero, zero_smul, add_zero] at h'
    change v ⬝ᵥ diagonal m *ᵥ v = w ⬝ᵥ diagonal eig *ᵥ w at h'
    simpa only [dotProduct, mulVec_diagonal, pow_two, mul_left_comm] using h'
  by_contra hv0
  have hw0 : w ≠ 0 := by intro hz; rw [hz, mulVec_zero] at hu; exact hv0 hu.symm
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
  have hpos : 0 < ∑ i, ∑ j, (eig j - m i) * v i^2 * w j^2 := by
    have ht : ∀ i j, v i ≠ 0 → w j ≠ 0 → 0 < (eig j - m i) * v i^2 * w j^2 := by
      intro i j hi hj
      have h := hp _ (eig j) (hv i hi) (fun h => hj (hv' j h))
      exact mul_pos (mul_pos (sub_pos.mpr h) (sq_pos_of_ne_zero hi)) (sq_pos_of_ne_zero hj)
    have hn' : ∀ i j, 0 ≤ (eig j - m i) * v i^2 * w j^2 := by
      intro i j
      by_cases ha : v i = 0
      · simp [ha]
      by_cases hb : w j = 0
      · simp [hb]
      exact (ht i j ha hb).le
    exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hn' i j)
      ⟨i, Finset.mem_univ i, Finset.sum_pos' (fun j _ => hn' i j)
        ⟨j, Finset.mem_univ j, ht i j hi hj⟩⟩
  have hz : (∑ i, ∑ j, (eig j - m i) * v i^2 * w j^2) =
      (∑ i, v i^2) * (∑ j, eig j * w j^2) - (∑ i, m i * v i^2) * (∑ j, w j^2) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hz, hn, hm, mul_comm, sub_self] at hpos
  exact lt_irrefl _ hpos

/-- Rank-one crossing bound for any lower cut, e.g. `(· ≤ T)` or `(· < 0)`,
including multiplicities. -/
theorem crossing (m ρ : ι → ℝ) (P : ℝ → Prop) [DecidablePred P]
    (hp : ∀ a b, P a → ¬ P b → a < b) :
    Fintype.card {i // P (m i)} ≤
      Fintype.card {i // P ((hermitian m ρ).eigenvalues i)} + 1 := by
  let X := {i // P (m i)}
  let Y := {i // P ((hermitian m ρ).eigenvalues i)}
  let J : (X → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun u i => if hi : P (m i) then u ⟨i, hi⟩ else 0
      map_add' := by intros; ext i; by_cases hi : P (m i) <;> simp [hi]
      map_smul' := by intros; ext i; by_cases hi : P (m i) <;> simp [hi] }
  let A := star (hermitian m ρ).eigenvectorUnitary.val
  let F : (X → ℝ) →ₗ[ℝ] (Y → ℝ) × ℝ :=
    { toFun := fun u => (fun i => (A *ᵥ J u) i.val, ρ ⬝ᵥ J u)
      map_add' := by intros; simp [mulVec_add, dotProduct_add]; rfl
      map_smul' := by intros; simp [mulVec_smul, dotProduct_smul]; rfl }
  have hf : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hz := null_intersection m ρ P hp (J u)
      (by intro i hi; by_contra h; exact hi (by simp [J, h]))
      (congrArg Prod.snd hu) (fun i hi => congrFun (congrArg Prod.fst hu) ⟨i, hi⟩)
    ext i
    simpa [J, i.property] using congrFun hz i.val
  simpa only [Module.finrank_prod, Module.finrank_pi, Module.finrank_self, X, Y] using
    LinearMap.finrank_le_finrank_of_injective hf

end
end Nilpotent.Stability
