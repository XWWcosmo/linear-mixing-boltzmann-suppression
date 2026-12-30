import Nilpotent.Reflection
import Nilpotent.Overlap
import Nilpotent.Pair
import Nilpotent.Signals

/-! Conditional linear algebra of the measured branches. -/
noncomputable section
namespace Nilpotent.Branches
open Reflection Real Signals
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℂ}
  {n α β : ι → ℂ} {μ ξ : ℝ}

theorem bound (d : ℂ) (hμ : 0 < μ) (he : ξ ≤ μ)
    (hinv : S.map star * S = 1) (hi : ∀ a, x S a ≤ exp (π * (2*ξ)))
    (hn : mass n = 1) (hf : n = -(T S n))
    (hb : β = (-Complex.I * (exp (-(π*μ)) : ℝ)) • T S α)
    (hc : mass α - mass β = 1 ∨ mass α - mass β = -1)
    (hp : d * innerRow n α = star (star d * innerRow n β)) :
    ‖d * innerRow n α‖^2 ≤ ‖d‖^2 * (2 * sinh (π*ξ)^2 / sinh (2*π*μ)) := by
  by_cases e : d = 0
  · simp [e]
  have w : exp (-(π*μ))^2 * exp (π*(2*ξ)) ≤ 1 := by
    rw [sq, ← exp_add, ← exp_add, exp_le_one_iff]
    nlinarith [mul_le_mul_of_nonneg_left he pi_pos.le]
  have u := cancel_probe e hp
  obtain ⟨hL,lo,r,m,b,s⟩ := to_A1 hinv hi w hn hf hb hc u
  have k : exp (-(π*μ)) < 1 := exp_lt_one_iff.mpr (by have := pi_pos; nlinarith)
  have v := Overlap.sharp (x S) (coord S n) (coord S α) (exp_pos _) k hL w lo hi r m b s
  rw [norm_mul, mul_pow, innerRow_coord S]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply v.trans_eq
  have g := C_from_pair μ (2*ξ)
  rw [C,show π*(2*ξ)/2 = π*ξ by ring, mul_comm μ, ← div_div _ (sinh _) μ] at g
  exact (div_left_inj₀ hμ.ne').mp g

/-- Two reciprocal sectors including L=1, and no restriction on h²L. -/
theorem closed {l : ℝ} (hμ : 0 < μ) (hl : 0 ≤ l) (n a b : Fin 2 → ℂ)
    (d : ℂ) (hd : ‖d‖^2 = 1/μ)
    (hn : mass n = 1)
    (hf : n 0 = -conj (n 1) * exp (-(π*l/2))) 
    (hb₀ : b 0 = -Complex.I * (exp (-(π*μ)) : ℝ) * conj (a 1) * exp (-(π*l/2)))
    (hb₁ : b 1 = -Complex.I * (exp (-(π*μ)) : ℝ) * conj (a 0) * exp (π*l/2))
    (hc : mass a - mass b = 1) (hp : innerRow n a = star (innerRow n b)) :
    ‖d * innerRow n a‖^2 = C μ l := by
  let h := exp (-(π*μ))
  let L := exp (π*l)
  have pos := exp_pos (π*l/2)
  have sqe : exp (π*l/2)^2 = L := by rw [sq, ← exp_add, add_halves]
  have inv : exp (-(π*l/2))^2 = 1/L := by rw [exp_neg, inv_pow, sqe,one_div]
  have neg : n 1 = -conj (n 0) * exp (π*l/2) := by
    rw [hf,exp_neg]; simp only [map_mul,map_neg,map_inv₀,Complex.conj_ofReal,
      starRingEnd_self_apply,Complex.ofReal_inv,neg_mul,neg_neg]
    field_simp
  have f := congrArg (fun z : ℂ => ‖z‖^2) hf
  simp only [norm_mul,norm_neg,Complex.norm_conj,Complex.norm_real,norm_eq_abs,
    abs_of_pos (exp_pos _),mul_pow,inv] at f
  simp only [mass, Fin.sum_univ_two] at hn hc
  have fm : L*‖n 0‖^2 + 1/L*‖n 1‖^2 = 1 := by
    rw [f] at hn ⊢
    have : 0 < L := exp_pos _
    field_simp at hn ⊢
    linarith
  rw [hb₀,hb₁] at hc
  simp only [norm_mul,norm_neg,Complex.norm_I,Complex.norm_conj,Complex.norm_real,norm_eq_abs,
    abs_of_pos (exp_pos _),mul_pow,inv,sqe,one_mul] at hc
  have fa : (1-h^2*L)*‖a 0‖^2+(1-h^2*(1/L))*‖a 1‖^2 = 1 := by unfold h; linarith
  simp only [innerRow_sum, Fin.sum_univ_two, hb₀,hb₁] at hp
  rw [show star = (conj : ℂ → ℂ) by rfl, map_add] at hp
  have aux (p q u : ℂ) (r : ℝ) (e : p = -conj q * r) :
      conj (p * conj (-Complex.I * h * conj u * r)) =
        Complex.I * h * ↑(r^2) * (q * conj u) := by
    rw [map_mul,starRingEnd_self_apply,e]; rw [map_mul,map_neg,starRingEnd_self_apply,Complex.conj_ofReal]; push_cast; ring
  rw [aux _ _ _ _ hf, aux _ _ _ _ neg,inv,sqe] at hp
  have s := Overlap.pair (n 0) (n 1) (a 0) (a 1) (show 0 < h from exp_pos _)
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
    (show 1 ≤ L from one_le_exp_iff.mpr (by positivity)) hn fm fa (by linear_combination hp)
  rw [norm_mul,mul_pow,hd,innerRow_sum,Fin.sum_univ_two,s,one_div,inv_mul_eq_div]
  exact C_from_pair μ l

end Nilpotent.Branches
