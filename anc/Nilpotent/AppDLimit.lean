import Nilpotent.AppD
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Arbitrary entropy solutions at zero shift charge. The proof constructs a
decaying solution for every initial datum from generalized eigenspaces, then
uses uniqueness. It allows repeated roots and nontrivial Jordan chains. -/
noncomputable section
namespace Nilpotent.AppD
open Complex Filter Matrix Stability Homogeneous
open scoped Topology

section Generator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def poly (A : Module.End ℂ E) (n : ℕ) (v : E) (t : ℝ) :=
   ∑ k ∈ Finset.range (n+1), ((t : ℂ)^k / k.factorial) • (A^k) v

private theorem poly_zero (A : Module.End ℂ E) (n : ℕ) (v : E) :
    poly A n v 0 = v := by
  simp [poly, Finset.sum_range_succ']

private theorem poly_deriv (A : Module.End ℂ E) (n : ℕ) (v : E)
    (hv : (A^(n+1)) v = 0) (t : ℝ) :
    HasDerivAt (poly A n v) (A (poly A n v t)) t := by
  have aux (k : ℕ) : HasDerivAt
      (fun s : ℝ => ((s:ℂ)^(k+1) / (k+1).factorial) • (A^(k+1)) v)
      (((t:ℂ)^k / k.factorial) • (A^(k+1)) v) t := by
    apply ((((hasDerivAt_id' t).ofReal_comp.pow (k+1)).div_const
      ((k+1).factorial : ℂ)).smul_const ((A^(k+1)) v)).congr_deriv
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      ofReal_one, mul_one]
    congr 1
    field_simp
  unfold poly
  rw [map_sum, Finset.sum_range_succ, map_smul,
    show A ((A^n) v) = 0 by rw [← mul_apply_eq_comp, ← pow_succ', hv],
    smul_zero, add_zero]
  simp_rw [map_smul, ← mul_apply_eq_comp, ← pow_succ']
  have hd := (HasDerivAt.fun_sum (u := Finset.range n) (fun k _ => aux k)).add_const v
  simpa [Finset.sum_range_succ', Nat.factorial_zero] using hd

private theorem wave_poly_limit {z : ℂ} (hz : z.re < 0) (k : ℕ) :
    Tendsto (fun t : ℝ => wave z t * ((t:ℂ)^k / k.factorial)) atTop (𝓝 0) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k (-z.re) (by linarith)
  simp only [neg_neg] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs := ht.div_const (k.factorial : ℝ)
  rw [zero_div] at hs
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.norm_real, abs_of_nonneg hx]
  ring

private theorem decay_generalized (A : Module.End ℂ E) {z : ℂ} (hz : z.re < 0)
    (n : ℕ) (v : E) (hv : ((A - z • 1)^(n+1)) v = 0) :
    ∃ f : ℝ → E, f 0 = v ∧ (∀ t, HasDerivAt f (A (f t)) t) ∧ Tendsto f atTop (𝓝 0) := by
  let B := A - z • 1
  refine ⟨fun t => wave z t • poly B n v t, by simp [wave, poly_zero], ?_, ?_⟩
  · intro t
    apply ((wave_deriv z t).fun_smul (poly_deriv B n v hv t)).congr_deriv
    simp [map_smul, B, smul_sub, mul_smul]
  · simp only [poly, Finset.smul_sum, smul_smul]
    have hl := tendsto_finsetSum (Finset.range (n+1))
      (fun k _ => (wave_poly_limit hz k).smul_const ((B^k) v))
    simpa using hl

variable [FiniteDimensional ℂ E]

theorem stable_system (A : Module.End ℂ E)
    (h : ∀ z : ℂ, A.HasEigenvalue z → z.re < 0)
    (f : ℝ → E) (hf : ∀ t, HasDerivAt f (A (f t)) t) : Tendsto f atTop (𝓝 0) := by
  let P (x : E) := ∃ g : ℝ → E,
    g 0 = x ∧ (∀ t, HasDerivAt g (A (g t)) t) ∧ Tendsto g atTop (𝓝 0)
  have p0 : P 0 :=
    ⟨fun _ => 0, rfl, fun t => by simpa using hasDerivAt_const t (0 : E), tendsto_const_nhds⟩
  have htop : f 0 ∈ ⨆ z, A.maxGenEigenspace z := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; exact Submodule.mem_top
  have hP : P (f 0) := by
    apply Submodule.iSup_induction _ (motive := P) htop _ p0
    · rintro x y ⟨u, hu, du, lu⟩ ⟨v, hv, dv, lv⟩
      exact ⟨fun t => u t + v t, by simp [hu, hv],
        fun t => by simpa using (du t).fun_add (dv t), by simpa using lu.add lv⟩
    intro z v hv
    by_cases he : v = 0
    · rwa [he]
    obtain ⟨k, hk⟩ := (A.mem_maxGenEigenspace z v).mp hv
    have hz : A.HasGenEigenvalue z k := by
      intro hbot
      have hx := (Module.End.mem_genEigenspace_nat (f:=A) (μ:=z) (k:=k) (x:=v)).mpr hk
      rw [hbot] at hx
      exact he hx
    apply decay_generalized A (h z (Module.End.hasEigenvalue_of_hasGenEigenvalue hz)) k v
    rw [pow_succ', mul_apply_eq_comp, hk, map_zero]
  obtain ⟨g, h0, hg, hg'⟩ := hP
  have he : f = g := ODE_solution_unique_univ (s := fun _ => Set.univ) (v := fun _ => A)
    (fun _ => (LinearMap.toContinuousLinearMap A).lipschitzWith.lipschitzOnWith)
    (fun t => ⟨hf t, Set.mem_univ _⟩) (fun t => ⟨hg t, Set.mem_univ _⟩) h0.symm
  rwa [he]

end Generator


section Entropy
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : ℝ} {M C : Matrix ι ι ℂ}

abbrev Field (ι : Type*) := ι → ℂ

/-- (σ, σ') for the zero charge entropy equation just above (6.1).
Here M already includes the rank-one correction. -/
def system (H : ℝ) (M C : Matrix ι ι ℂ) :
    Module.End ℂ (Field ι × Field ι) where
  toFun p := (p.2, -((3*(H:ℂ)) • p.2 + (2:ℂ) • (C *ᵥ p.2) +
    (3*(H:ℂ)) • (C *ᵥ p.1) + M *ᵥ p.1))
  map_add' := by
    intro p q
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, mulVec_add]
    congr 1
    module
  map_smul' := by
    intro c p
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, RingHom.id_apply, mulVec_smul]
    congr 1
    module

theorem system_mode (H : ℝ) (M C : Matrix ι ι ℂ) (Δ : ℂ) (x : Field ι) :
    system H M C (x, (-↑H*Δ) • x) = (-↑H*Δ) • (x, (-↑H*Δ) • x) ↔
      pencil H M C Δ *ᵥ x = 0 := by
  have hs : (system H M C (x, (-↑H*Δ) • x)).2 =
      (-↑H*Δ) • ((-↑H*Δ) • x) - pencil H M C Δ *ᵥ x := by
    simp only [system, LinearMap.coe_mk, AddHom.coe_mk, pencil, add_mulVec, smul_mulVec,
      one_mulVec, mulVec_smul]
    module
  rw [Prod.ext_iff, hs, and_iff_right (by rfl)]
  exact sub_eq_self

theorem system_eigenvalue (H : ℝ) (M C : Matrix ι ι ℂ) (Δ : ℂ) :
    (system H M C).HasEigenvalue (-↑H*Δ) ↔ (pencil H M C Δ).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨⟨x,y⟩, he⟩ := h.exists_hasEigenvector
    have ha := he.apply_eq_smul
    have hy : y = (-↑H*Δ) • x := congrArg Prod.fst ha
    subst y
    refine ⟨x, ?_, (system_mode H M C Δ x).mp ha⟩
    intro hx
    exact he.2 (by simp [hx])
  · rintro ⟨x,hx,he⟩ hbot
    have hm := Module.End.mem_eigenspace_iff.mpr ((system_mode H M C Δ x).mpr he)
    change (system H M C).eigenspace (-↑H*Δ) = ⊥ at hbot
    rw [hbot] at hm
    have hz : (x, (-↑H*Δ) • x) = 0 := hm
    exact hx (congrArg Prod.fst hz)

/-- All homogeneous entropy perturbations and their velocities decay. -/
theorem entropy_decay (hH : 0 < H)
    (roots : ∀ Δ, (pencil H M C Δ).det = 0 → 0 < Δ.re)
    (σ v : ℝ → Field ι) (hσ : ∀ t, HasDerivAt σ (v t) t)
    (hv : ∀ t, HasDerivAt v (-((3*(H:ℂ)) • v t + (2:ℂ) • (C *ᵥ v t) +
      (3*(H:ℂ)) • (C *ᵥ σ t) + M *ᵥ σ t)) t) :
    Tendsto (fun t => (σ t, v t)) atTop (𝓝 0) := by
  refine stable_system (system H M C) ?_ _ (fun t => (hσ t).prodMk (hv t))
  intro z hz
  have h : -↑H * (z / -↑H) = z := mul_div_cancel₀ _ (neg_ne_zero.mpr (ofReal_ne_zero.mpr hH.ne'))
  have hp := roots (z / -↑H) ((system_eigenvalue H M C _).mp (by rwa [h]))
  conv_lhs => rw [← h]
  simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact neg_neg_of_pos (mul_pos hH hp)

theorem growing_solution (hH : 0 < H) {Δ : ℂ} (hd : Δ.re < 0)
    (root : (pencil H M C Δ).det = 0) :
    ∃ f : ℝ → Field ι × Field ι, (∀ t, HasDerivAt f (system H M C (f t)) t) ∧
      Tendsto (fun t => ‖(f t).1‖) atTop atTop := by
  obtain ⟨x, hx, he⟩ := exists_mulVec_eq_zero_iff.mpr root
  let z := -↑H*Δ
  let u := (x, z • x)
  have hp : system H M C u = z • u := (system_mode H M C Δ x).mpr he
  refine ⟨fun t => wave z t • u, ?_, ?_⟩
  · intro t
    apply ((wave_deriv z t).smul_const u).congr_deriv
    rw [map_smul, hp, mul_smul]
  · have hz : 0 < z.re := by
      simp [z]
      exact mul_neg_of_pos_of_neg hH hd
    have ht := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hz)
    change Tendsto (fun t => ‖wave z t • x‖) atTop atTop
    simp only [wave, norm_smul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact ht.atTop_mul_const (norm_pos_iff.mpr hx)

/-- A massless entropy eigenvalue allows a nonzero constant displacement. -/
theorem constant_displacement (hH : 0 < H) (hm : M.IsHermitian) (hz : 0 ∈ spectrum ℝ M) :
    ∃ x : Field ι, x ≠ 0 ∧ ∀ t : ℝ, HasDerivAt (fun _ => (x, 0)) (system H M 0 (x, 0)) t := by
  have h := (nonrotating hH hm 0).mpr ⟨0, hz, Or.inr (massless H).symm⟩
  obtain ⟨x, hx, he⟩ := exists_mulVec_eq_zero_iff.mpr h
  have hu := (system_mode H M 0 0 x).mpr he
  simp only [mul_zero, zero_smul] at hu
  exact ⟨x, hx, fun t => hu.symm ▸ hasDerivAt_const t (x, (0 : Field ι))⟩

/-- Two negative bare eigenvalues necessarily leave a growing homogeneous
solution in the absence of entropy rotation, for every clock coupling. -/
theorem two_negative (hH : 0 < H) (m ρ : ι → ℝ)
    (hm : 2 ≤ Fintype.card {i // m i < 0}) :
    ∃ f : ℝ → Field ι × Field ι, (∀ t, HasDerivAt f
      (system H ((effective m ρ).map Complex.ofReal) 0 (f t)) t) ∧
      Tendsto (fun t => ‖(f t).1‖) atTop atTop := by
  obtain ⟨x,hx,hneg⟩ := negative_survives m ρ hm
  have hc : ((effective m ρ).map Complex.ofReal).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [← Matrix.conjTranspose_map (hf := by intro z; simp), (hermitian m ρ).eq]
  have hs : x ∈ spectrum ℝ ((effective m ρ).map Complex.ofReal) := by
    rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hx ⊢
    have hk := congrArg Complex.ofReal hx
    rw [show (↑((algebraMap ℝ (Matrix ι ι ℝ) x - effective m ρ).det) : ℂ) =
      ((algebraMap ℝ (Matrix ι ι ℝ) x - effective m ρ).map Complex.ofReal).det from
      Complex.ofRealHom.map_det _, ofReal_zero,
      Matrix.map_sub _ Complex.ofReal_sub, Algebra.algebraMap_eq_smul_one] at hk
    rw [Algebra.algebraMap_eq_smul_one, ← hk]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  exact growing_solution hH (negative hH hneg)
    ((nonrotating hH hc _).mpr ⟨x, hs, Or.inr rfl⟩)

end Entropy
end Nilpotent.AppD
