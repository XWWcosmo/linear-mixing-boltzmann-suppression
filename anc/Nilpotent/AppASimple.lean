import Nilpotent.AppA
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! An algebraically simple indicial eigenvalue is enough. Allow all
other generalized eigenspaces to have arbitrary Jordan chains. -/
noncomputable section
namespace Nilpotent.AppA
open Complex Matrix General General.Even Module Reflection
open scoped Topology
variable {ι : Type*} [Fintype ι] {A M G : Matrix ι ι ℝ}
    (ha : Aᵀ = -A) (hm : Mᵀ = M) {μ : ℝ} {F : V ι}
    (he : (I*μ) • F = mainOp A M F)
    (hn : F ≠ 0)
    (hs : (mainOp A M).toLinearMap.charpoly.rootMultiplicity (I*μ) = 1)

include ha hm he in
theorem generalized_orthogonal {z : ℂ} (hz : z ≠ I*μ) {y : V ι}
    (hy : y ∈ Module.End.maxGenEigenspace (mainOp A M).toLinearMap z) : W (star F) y = 0 := by
  let T : Module.End ℂ (V ι) := (mainOp A M).toLinearMap
  have hfe : mainOp A M (star F) = (-(I*μ)) • star F := by
    rw [← real_main,← he,star_smul]
    simp
  have step (x : V ι) :
      form (star F) ((T - z • 1) x) = (I*μ-z)*form (star F) x := by
    have h := skew_main ha hm (star F) x
    rw [hfe,show W ((-(I*μ)) • star F) x = -(I*μ)*W (star F) x by
      simpa using W_smul (star F) x (-(I*μ)) 1] at h
    have hu : W (star F) (T x) = (I*μ)*W (star F) x := by
      rw [neg_mul,neg_add_eq_zero] at h
      exact h.symm
    rw [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub,
      map_smul,smul_eq_mul,sub_mul]
    exact congrArg (fun b => b-z*W (star F) x) hu
  obtain ⟨n,h⟩ := (Module.End.mem_maxGenEigenspace T z y).mp hy
  have power (k : ℕ) : form (star F) (((T-z • 1)^k) y) = (I*μ-z)^k*W (star F) y := by
    induction k with
    | zero => simp [form]
    | succ k ih => rw [pow_succ',mul_apply_eq_comp,step,ih,pow_succ',mul_assoc]
  have hp := (power n).symm
  rw [h,map_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hz.symm))

include ha hm he hn hs in
theorem simple_pairing : W F (star F) ≠ 0 := by
  let T : Module.End ℂ (V ι) := (mainOp A M).toLinearMap
  have hx : F ∈ T.maxGenEigenspace (I*μ) := by
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨1,by rw [pow_one,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self]; exact sub_eq_zero.mpr he.symm⟩
  have hdim : ℂ ∙ F = T.maxGenEigenspace (I*μ) :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
      (by rw [finrank_span_singleton hn, LinearMap.finrank_maxGenEigenspace_eq,hs])
  intro h
  have hz : (⊤ : Submodule ℂ (V ι)) ≤ LinearMap.ker (form (star F)) := by
    rw [←Module.End.iSup_maxGenEigenspace_eq_top T]
    refine iSup_le fun z y hy => ?_
    rw [LinearMap.mem_ker]
    by_cases e : z = I*μ
    · subst z
      rw [←hdim] at hy
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul,show form (star F) F = 0 by
        change W _ _ = _; rw [W_swap,h,neg_zero],smul_zero]
    exact generalized_orthogonal ha hm he e hy
  have hc := W_nondegenerate (star F) (fun x => LinearMap.mem_ker.mp (hz (Submodule.mem_top)))
  exact hn (by simpa using congrArg star hc)

include ha hm he hn hs in
theorem simple_series (G : Matrix ι ι ℝ)
    (nr : ∀ n : ℕ, ∀ w : V ι, freq 1 (I*μ) (n+1) • w = mainOp A M w → w = 0) :
    ∃ (v : ℕ → V ι) (a ε : ℝ), v 0 = (a:ℂ) • F ∧ 0 < a ∧ (ε = 1 ∨ ε = -1) ∧
      Rec 1 (I*μ) (mainOp A M) (smallOp G) v ∧ W (v 0) (star (v 0)) = -I*ε := by
  obtain ⟨a,ε,ha',hε,h⟩ := unit_heavy (simple_pairing ha hm he hn hs)
  obtain ⟨v,hv,hr⟩ := rec_exists (v₀:=(a:ℂ) • F) (by rw [map_smul,←he,smul_comm])
    nr (smallOp G)
  exact ⟨v,a,ε,hv,ha',hε,hr,by rwa [hv]⟩

/- From one simple nonresonant indicial root and the normalised clock of
the main text to the sharp bound, with no spectral input about other pairs. -/
include ha hm he hn hs in
theorem simple_bound [DecidableEq ι] [Nonempty ι] (hμ : 0 < μ)
    (hg : Gᵀ = G) (b : Channels.Vacuum A M G)
    {p : ℕ → V ι} (hp : Rec 1 (-3/2) (mainOp A M) (smallOp G) p)
    (hpr : star (cseries (-3/2) p 0) = cseries (-3/2) p 0)
    (hr : mass (readout (cseries (-3/2) p 0) b.u) = 1)
    (nr : ∀ n : ℕ, ∀ w : V ι, freq 1 (I*μ) (n+1) • w = mainOp A M w → w = 0) :
    ∃ (v : ℕ → V ι) (a ε : ℝ) (S : Matrix ι ι ℂ),
      v 0 = (a:ℂ) • F ∧ 0 < a ∧ (ε = 1 ∨ ε = -1) ∧
      Rec 1 (I*μ) (mainOp A M) (smallOp G) v ∧ W (v 0) (star (v 0)) = -I*ε ∧
      reflects (fun i => b.f.E ha hm hg 0 (b.u i)) S ∧
      (singularShift S ≤ μ → ε = 1 ∧
        ‖innerRow (readout (cseries (-3/2) p 0) b.u)
          (proj (cseries (I*μ) v 0) b.u ε)‖^2 ≤
        2 * Real.sinh (Real.pi*singularShift S)^2 / Real.sinh (2*Real.pi*μ)) := by
  obtain ⟨v,a,ε,h₀,h₁,hε,hv,hw⟩ := simple_series ha hm he hn hs G nr
  obtain ⟨hu,hu'⟩ := b.symplectic ha hm hg
  obtain ⟨S,hS,h⟩ := isolated_overlap b.f ha hm hg b.u hu hu' (b.decays ha hm hg)
    hp hpr hr hμ hε hv hw
  exact ⟨v,a,ε,S,h₀,h₁,hε,hv,hw,hS,h⟩

end Nilpotent.AppA
