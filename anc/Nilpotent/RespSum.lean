import Nilpotent.RespMode
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Appendix A.2. Real probes and saturation. -/
noncomputable section
namespace Nilpotent.Response
open Matrix Complex Reflection
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

lemma singular_extreme {s t : ℝ} (h : 1 ≤ s) (hl : 1/s ≤ t) (hu : t ≤ s) :
    Real.sinh (Real.log t)^2 ≤ Real.sinh (Real.log s)^2 := by
  have hs : 0 < s := by linarith
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hl
  have ha : |Real.log t| ≤ Real.log s := by
    refine abs_le.mpr ⟨?_,Real.log_le_log ht hu⟩
    simpa [one_div] using Real.log_le_log (show 0 < 1/s by positivity) hl
  rw [←sq_abs,Real.abs_sinh]
  exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (abs_nonneg _))
    (Real.sinh_le_sinh.mpr ha) _

theorem singular_mean [DecidableEq ι] {S : Matrix ι ι ℂ} {n : ι → ℂ}
    {s : ℝ} (h : 1 ≤ s) (hinv : S.map star * S = 1)
    (ht : ∀ i, x S i ≤ s^2) (hn : mass n = 1) :
    ∑ i, ‖coord S n i‖^2 * Real.sinh (Real.log (Real.sqrt (x S i)))^2 ≤
      Real.sinh (Real.log s)^2 := by
  have hs : 0 < s := by linarith
  have hsum : ∑ i, ‖coord S n i‖^2 = 1 := (mass_coord S n).symm.trans hn
  nth_rw 1 [←one_mul (Real.sinh (Real.log s)^2),←hsum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (singular_extreme h ?_ ?_) (sq_nonneg _)
  · have hl := x_lower hinv ht (by positivity) i
    simpa only [Real.sqrt_div zero_le_one,Real.sqrt_one,Real.sqrt_sq hs.le] using
      Real.sqrt_le_sqrt hl
  · exact (Real.sqrt_le_sqrt (ht i)).trans (Real.sqrt_sq hs.le).le

def signal (R : ℝ) (v : ν → ℝ) (y : ν → ℂ) (z : ℂ) : ℝ :=
  ‖(fun i => (v i:ℂ)) ⬝ᵥ y‖ * ‖z‖ / Real.sqrt R

theorem signal_sum [DecidableEq ι] {D A : Matrix ν ν ℝ}
    {μ ε : κ → ℝ} {y : κ → ν → ℂ} {z : κ → ℂ} {v : ν → ℝ}
    {S : Matrix ι ι ℂ} {n : ι → ℂ} {s R : ℝ}
    (hR : 0 < R) (hv : v ⬝ᵥ v = 1)
    (ha : Aᵀ = -A) (hd : D.PosDef)
    (hm : ∀ j, 0 < μ j) (he : ∀ j, Mode D A (μ j) (y j))
    (hform : ∀ j, form (μ j) A (y j) = ↑(ε j))
    (hsign : ∀ j, ε j = 1 ∨ ε j = -1)
    (h : 1 ≤ s) (hinv : S.map star * S = 1) (ht : ∀ i, x S i ≤ s^2)
    (hn : mass n = 1)
    (hsum : (∑ j, ε j * (Real.sinh (2*Real.pi*μ j)/2) * ‖z j‖^2) =
      ∑ i, ‖coord S n i‖^2 * Real.sinh (Real.log (Real.sqrt (x S i)))^2) :
    R/2 * (∑ j, μ j * Real.sinh (2*Real.pi*μ j) * signal R v (y j) (z j)^2) ≤
    (∑ i, ‖coord S n i‖^2 * Real.sinh (Real.log (Real.sqrt (x S i)))^2) ∧
    (∑ i, ‖coord S n i‖^2 * Real.sinh (Real.log (Real.sqrt (x S i)))^2) ≤
      Real.sinh (Real.log s)^2 := by
  refine ⟨?_,singular_mean h hinv ht hn⟩
  rw [←hsum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hp := hm j
  have hj : form (μ j) A (y j) = 1 ∨ form (μ j) A (y j) = -1 := by
    rcases hsign j with e|e <;> simp [hform,e]
  obtain ⟨hs,hb⟩ := physical ha hd hp (he j) hj v hv
  rw [hform] at hs
  have e : ε j = 1 := by exact_mod_cast hs
  rw [e,one_mul,signal,div_pow,Real.sq_sqrt hR.le,mul_pow]
  have hh := Real.sinh_pos_iff.mpr (show 0 < 2*Real.pi*μ j by positivity)
  have b := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hb)
    (sq_nonneg ‖z j‖)
  field_simp
  linarith

/-- The two endpoints have the same weight, including at s=1. -/
theorem pair_weights (s : ℝ) (p : ℝ) :
    p * Real.sinh (Real.log s)^2 + (1-p) * Real.sinh (Real.log (1/s))^2 =
      Real.sinh (Real.log s)^2 := by
  rw [one_div, Real.log_inv,Real.sinh_neg,neg_sq]
  ring

theorem pair_residue {μ s d b : ℝ} (hm : 0 < μ) (hs : 0 < s)
    (hd : d^2 = 1/μ)
    (hoverlap : Real.sinh (2*Real.pi*μ)/2*b^2 = Real.sinh (Real.log s)^2) :
    (d*b)^2 = (s - 1/s)^2 / (2*μ*Real.sinh (2*Real.pi*μ)) := by
  have hh := Real.sinh_pos_iff.mpr (show 0 < 2*Real.pi*μ by positivity)
  rw [Real.sinh_eq (Real.log s),Real.exp_neg,Real.exp_log hs] at hoverlap
  rw [mul_pow,hd,one_div s]
  field_simp at hoverlap ⊢
  linarith

theorem saturation_iff {s t : ℝ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    Real.sinh (Real.log t)^2 = Real.sinh (Real.log s)^2 ↔ t = s := by
  have hs' := Real.sinh_nonneg_iff.mpr (Real.log_nonneg hs)
  have ht' := Real.sinh_nonneg_iff.mpr (Real.log_nonneg ht)
  constructor
  · intro he
    have he' : Real.sinh (Real.log t) = Real.sinh (Real.log s) := by nlinarith
    have hlog := Real.sinh_strictMono.injective he'
    simpa [Real.exp_log (show 0 < t by linarith), Real.exp_log (show 0 < s by linarith)]
      using congrArg Real.exp hlog
  · rintro rfl; rfl

/-- Physical clock and entropy directions before completing the square.
The map (a,x) ↦ (ρᵀx/2, Cx - aρ/2) is the full rotation generator. -/
def rotate (ρ : ν → ℝ) (C : Matrix ν ν ℝ) (z : ℝ × (ν → ℝ)) :=
  (ρ ⬝ᵥ z.2 / 2, C *ᵥ z.2 - (z.1/2) • ρ)

theorem closed_plane {ρ : ν → ℝ} {C m : Matrix ν ν ℝ} {b : ℝ}
    (h : m *ᵥ ρ = b • ρ) (hc : C *ᵥ ρ = 0) (a x : ℝ) :
    m *ᵥ (x • ρ) = (x*b) • ρ ∧
    rotate ρ C (a,x • ρ) = (x*(ρ ⬝ᵥ ρ)/2,(-a/2) • ρ) ∧
    (m+vecMulVec ρ ρ) *ᵥ (x • ρ) = (x*(b + ρ ⬝ᵥ ρ)) • ρ := by
  simp only [rotate, mulVec_smul,h,hc,dotProduct_smul,smul_eq_mul,
    add_mulVec, vecMulVec_mulVec,smul_zero,zero_sub,neg_div,neg_smul]
  simp [mul_smul,smul_add,add_smul,mul_add]
end Nilpotent.Response
