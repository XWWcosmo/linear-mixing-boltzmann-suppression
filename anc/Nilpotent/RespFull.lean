import Nilpotent.RespSum
import Nilpotent.AppASum

/-! Appendix A.2, full sum inequality with the sum identity discharged. -/
noncomputable section
namespace Nilpotent.Response
open Matrix Complex Reflection General
open scoped ComplexConjugate
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [Fintype ν]

theorem signal_from_modes [Nonempty ι]
    {S : Matrix ι ι ℂ} {u : ι → V ι} {P C : V ι} {F : κ → V ι}
    {μ ε : κ → ℝ} (E : V ι ≃ₗ[ℂ] V ι)
    (hw : ∀ x z, W (E x) (E z) = -I * W x z)
    (hμ : ∀ j, 0 < μ j)
    (hF : ∀ j, E (star (F j)) = (-I * ↑(Real.exp (-(Real.pi*μ j)))) • star (E (F j)))
    (hi : Function.Injective μ)
    (hnorm : ∀ j, W (F j) (star (F j)) = -I * ε j)
    (he : ∀ j, ε j = 1 ∨ ε j = -1)
    (hp : star P = P) (hP : star (E P) = - E P)
    (hc : W P C ≠ 0)
    (full : ∀ w : V ι, ∃ (e c : ℂ) (a b : κ → ℂ), w = e • C + AppA.late P F c a b)
    (hu : ∀ i j, W (u i) (u j) = 0)
    (hu' : ∀ i j, W (u i) (star (u j)) = if i=j then I else 0)
    (hs : reflects (fun i => E (u i)) S)
    (hinv : S.map star * S = 1)
    {D A : Matrix ν ν ℝ} {y : κ → ν → ℂ} {v : ν → ℝ} {s R : ℝ}
    (hR : 0 < R) (hv : v ⬝ᵥ v = 1) (ha : Aᵀ = -A) (hd : D.PosDef)
    (hmode : ∀ j, Mode D A (μ j) (y j))
    (hform : ∀ j, Response.form (μ j) A (y j) = ↑(ε j))
    (h : 1 ≤ s) (ht : ∀ i, x S i ≤ s^2) (hn : mass (readout P u) = 1) :
    let n := readout P u
    let z := fun j => innerRow n (proj (F j) u (ε j))
    R/2 * (∑ j, μ j * Real.sinh (2*Real.pi*μ j) * signal R v (y j) (z j)^2) ≤
    (∑ i, ‖coord S n i‖^2 * Real.sinh (Real.log (Real.sqrt (x S i)))^2) ∧
    (∑ i, ‖coord S n i‖^2 * Real.sinh (Real.log (Real.sqrt (x S i)))^2) ≤
      Real.sinh (Real.log s)^2 := by
  intro n z
  exact signal_sum (z:=z) hR hv ha hd hμ hmode hform he h hinv ht hn
    (AppA.sum_rule E hw hμ hF hi hnorm he hp hP hc full hu hu' hs hinv)

/-- The one-entropy-field case has no internal antisymmetric term. -/
theorem one_entropy (μ : ℝ) (hμ : 0 < μ) (y : Unit → ℂ)
    (hn : Response.form μ 0 y = 1) : ‖y ()‖^2 = 1/μ := by
  have h : (μ:ℂ) * (‖y ()‖^2 : ℝ) = 1 := by
    simpa [Response.form, dotProduct, ←Complex.normSq_eq_norm_sq,
      ←Complex.mul_conj,star_def, mul_left_comm,mul_comm,mul_assoc] using hn
  apply (eq_div_iff hμ.ne').mpr
  rw [mul_comm]
  exact_mod_cast h

/-- The charge-zero clock component drops from the canonical form. The
real dilution term also cancels in the skew pairing. -/
theorem clock_drops {μ b : ℝ} (A : Matrix ν ν ℝ) (ha : Aᵀ = -A)
    (y : ν → ℂ) (c : ℂ) :
    let p := ((b:ℂ) - I*μ) • y + A.map ofReal *ᵥ y
    I/2 * (conj c * 0 + star y ⬝ᵥ p - (conj 0 * c + star p ⬝ᵥ y)) =
      Response.form μ A y := by
  intro p
  have hc : star (A.map ofReal *ᵥ y) = A.map ofReal *ᵥ star y := by
    ext i; simp [mulVec,dotProduct]
  have ht : (A.map ofReal)ᵀ = -A.map ofReal := by
    rw [←transpose_map,ha,Matrix.map_neg _ ofReal_neg]
  have h : (A.map ofReal *ᵥ star y) ⬝ᵥ y = -(star y ⬝ᵥ A.map ofReal *ᵥ y) := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,ht,neg_mulVec,
      neg_dotProduct,dotProduct_comm]
  simp only [p, star_add, star_smul, hc, star_def, map_zero, map_sub, map_mul,
    conj_ofReal,conj_I,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,h,Response.form]
  linear_combination - (μ:ℂ)*(star y ⬝ᵥ y)*I_sq
end Nilpotent.Response
