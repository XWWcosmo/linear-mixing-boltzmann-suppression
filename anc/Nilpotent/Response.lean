import Nilpotent.Hamiltonian
import Nilpotent.Stability

/-! Appendix A.2. All quantities in Hubble units. A and D denote
A_ent/H and m_eff²/H² - 9/4. The real and imaginary parts of the
entropy eigenvector are arbitrary (a probe-dependent phase is eliminated
without division by its possibly vanishing response). -/
noncomputable section
namespace Nilpotent.Response
open Matrix Complex
variable {ι : Type*} [Fintype ι] {A D : Matrix ι ι ℝ} {μ : ℝ} {r s : ι → ℝ}

theorem skew_pair (ha : Aᵀ = -A) (x y : ι → ℝ) :
    x ⬝ᵥ A *ᵥ y = -(y ⬝ᵥ A *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose,ha, neg_mulVec,neg_dotProduct,
    dotProduct_comm]

theorem skew_zero (ha : Aᵀ = -A) (v : ι → ℝ) : v ⬝ᵥ A *ᵥ v = 0 := by
  linarith [skew_pair ha v v]

private lemma ddot {f g : ℝ → ι → ℝ} {a b : ι → ℝ} {t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun z => f z ⬝ᵥ g z) (a ⬝ᵥ g t + f t ⬝ᵥ b) t := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i))

def energy (D : Matrix ι ι ℝ) (x v : ι → ℝ) := v ⬝ᵥ v + x ⬝ᵥ D *ᵥ x

theorem conserved (ha : Aᵀ = -A) (hd : Dᵀ = D)
    (x v : ℝ → ι → ℝ) (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v ((-2:ℝ) • (A *ᵥ v t) - D *ᵥ x t) t) (t u : ℝ) :
    energy D (x t) (v t) = energy D (x u) (v u) := by
  have H (a : ℝ) : HasDerivAt (fun z => energy D (x z) (v z)) 0 a := by
    have dp : HasDerivAt (fun z => D *ᵥ x z) (D *ᵥ v a) a := by
      apply hasDerivAt_pi.mpr
      intro i
      exact HasDerivAt.fun_sum (fun j _ => (hasDerivAt_pi.mp (hx a) j).const_mul (D i j))
    apply ((ddot (hv a) (hv a)).add (ddot (hx a) dp)).congr_deriv
    have h : x a ⬝ᵥ D *ᵥ v a = v a ⬝ᵥ D *ᵥ x a := by
      rw [dotProduct_mulVec, ← mulVec_transpose,hd,dotProduct_comm]
    simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,h,dotProduct_comm (A *ᵥ v a) (v a),skew_zero ha,
      dotProduct_comm (D *ᵥ x a) (v a)]
    ring
  exact is_const_of_deriv_eq_zero (fun a => (H a).differentiableAt)
    (fun a => (H a).deriv) t u

/-- Canonical form y†(μ+iA)y in real components. -/
def signed (μ : ℝ) (A : Matrix ι ι ℝ) (r s : ι → ℝ) :=
  μ * (r ⬝ᵥ r + s ⬝ᵥ s) - 2 * (r ⬝ᵥ A *ᵥ s)

structure Eigen (D A : Matrix ι ι ℝ) (μ : ℝ) (r s : ι → ℝ) : Prop where
  real : D *ᵥ r = μ^2 • r - (2*μ) • (A *ᵥ s)
  imag : D *ᵥ s = μ^2 • s + (2*μ) • (A *ᵥ r)

theorem energy_form (ha : Aᵀ = -A) (e : Eigen D A μ r s) :
    2*μ * signed μ A r s =
      r ⬝ᵥ D *ᵥ r + s ⬝ᵥ D *ᵥ s + μ^2 * (r ⬝ᵥ r + s ⬝ᵥ s) := by
  rw [e.real,e.imag,dotProduct_sub,dotProduct_add]
  simp only [dotProduct_smul,smul_eq_mul,skew_pair ha s r,signed]
  ring

theorem polar (ha : Aᵀ = -A) (e : Eigen D A μ r s) :
    μ * signed μ A r s = μ^2 * (r ⬝ᵥ r) + s ⬝ᵥ D *ᵥ s := by
  rw [e.imag,dotProduct_add]
  simp only [dotProduct_smul,smul_eq_mul,skew_pair ha s r,signed]
  ring

private theorem nn (r : ι → ℝ) : 0 ≤ r ⬝ᵥ r :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem norm_sign (ha : Aᵀ = -A) (hd : D.PosDef) (hμ : 0 < μ)
    (e : Eigen D A μ r s) (hn : signed μ A r s = 1 ∨ signed μ A r s = -1) :
    signed μ A r s = 1 := by
  rcases hn with h | h
  · exact h
  have hs : 0 ≤ s ⬝ᵥ D *ᵥ s := by simpa using hd.posSemidef.dotProduct_mulVec_nonneg s
  have he := polar ha e
  rw [h] at he
  linarith [mul_nonneg (sq_nonneg μ) (nn r)]

theorem phase (ha : Aᵀ = -A) (e : Eigen D A μ r s) (a b : ℝ) :
    Eigen D A μ (a • r + b • s) (a • s - b • r) ∧
    signed μ A (a • r + b • s) (a • s - b • r) = (a^2+b^2) * signed μ A r s := by
  constructor
  · constructor <;> simp only [mulVec_add,mulVec_sub,mulVec_smul,e.real,e.imag]
      <;> module
  · simp only [signed,mulVec_sub,mulVec_smul,add_dotProduct,dotProduct_add,
      sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      skew_zero ha,skew_pair ha s r]
    ring

theorem real_probe (ha : Aᵀ = -A) (hd : D.PosDef) (hμ : 0 < μ)
    (e : Eigen D A μ r s) (hn : signed μ A r s = 1 ∨ signed μ A r s = -1)
    (v : ι → ℝ) (hv : v ⬝ᵥ v = 1) :
    (v ⬝ᵥ r)^2 + (v ⬝ᵥ s)^2 ≤ 1/μ := by
  let a := v ⬝ᵥ r
  let b := v ⬝ᵥ s
  let u := a • r + b • s
  let w := a • s - b • r
  obtain ⟨eu,hu⟩ := phase ha e a b
  have hp := polar ha eu
  rw [hu,norm_sign ha hd hμ e hn,mul_one] at hp
  have hw : 0 ≤ w ⬝ᵥ D *ᵥ w := by simpa using hd.posSemidef.dotProduct_mulVec_nonneg w
  have hc : (v ⬝ᵥ u)^2 ≤ (v ⬝ᵥ v) * (u ⬝ᵥ u) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v u
  rw [hv,one_mul,show v ⬝ᵥ u = a^2+b^2 by
    simp only [u,dotProduct_add,dotProduct_smul,smul_eq_mul,a,b,sq]] at hc
  have hj : μ^2 * (a^2+b^2)^2 ≤ μ * (a^2+b^2) :=
    (mul_le_mul_of_nonneg_left hc (sq_nonneg μ)).trans (hp.symm ▸ le_add_of_nonneg_right hw)
  apply (le_div_iff₀ hμ).mpr
  change (a^2+b^2)*μ ≤ 1
  nlinarith only [hj, sq_nonneg ((a^2+b^2)*μ-1)]
end Nilpotent.Response
