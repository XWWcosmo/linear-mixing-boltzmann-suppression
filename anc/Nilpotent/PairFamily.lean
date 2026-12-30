import Nilpotent.Bound
import Nilpotent.Principle
import Mathlib.Algebra.Order.Star.Real

/-! # The whole two-speed family, including the parameters of Appendix B.1
The mass parameter m is the signed bare mass squared. The four
homogeneous eigenvectors are obtained before any asymptotic matching.
-/
noncomputable section
namespace Nilpotent.PairFamily
open Complex Matrix General Channels

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def coupling (ρ : ℝ) : Mat := !![0,ρ;0,0]
def bare (m : ℝ) : Mat := !![0,0;0,m]
def grad (c d : ℝ) : Mat := diagonal ![c^2,d^2]
def A (ρ : ℝ) : Mat := !![0,ρ/2;-ρ/2,0]
def M (ρ μ : ℝ) : Mat := !![ρ^2/4-9/4,3*ρ/2;3*ρ/2,μ^2-3*ρ^2/4]
def roots (μ : ℝ) : Fin 4 → ℂ := ![3/2,-3/2,I*μ,-I*μ]
def mode (ρ μ : ℝ) : Fin 4 → V (Fin 2) :=
  let g : ℂ := 4*(μ:ℂ)^2+9
  ![(![1,0],![3/2,-ρ/2]),
    (![4*(ρ:ℂ)^2-g,12*ρ],![3*g/2,ρ*(g-36-4*(ρ:ℂ)^2)/2]),
    (![ρ*(6+4*I*μ),g],![ρ*(9/2-2*(μ:ℂ)^2+6*I*μ),-3*(ρ:ℂ)^2+I*μ*(g-2*(ρ:ℂ)^2)]),
    (![ρ*(6-4*I*μ),g],![ρ*(9/2-2*(μ:ℂ)^2-6*I*μ),-3*(ρ:ℂ)^2-I*μ*(g-2*(ρ:ℂ)^2)])]

theorem skew (ρ : ℝ) : Action.A (coupling ρ) = A ρ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Function.swap,vecHead,vecTail,Action.A,coupling,A] <;> ring

theorem mass (ρ μ : ℝ) :
    massShift (coupling ρ) (bare (μ^2+9/4-ρ^2)) = M ρ μ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [massShift,Action.completed,Action.mBulk,
    Function.swap,vecHead,vecTail,Action.S,Action.A,coupling,M,bare,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem herm (ρ μ : ℝ) : (M ρ μ)ᵀ = M ρ μ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M]

set_option maxHeartbeats 1600000 in
theorem eigen (ρ μ : ℝ) (j : Fin 4) :
    roots μ j • mode ρ μ j = mainOp (A ρ) (M ρ μ) (mode ρ μ j) := by
  apply Prod.ext <;> funext i
  all_goals
    fin_cases j <;> fin_cases i <;>
      norm_num [mode,roots,A,M,mainOp,vecHead,vecTail,mulVec,dotProduct,Fin.sum_univ_two] <;> ring_nf
  all_goals norm_num [I_sq];ring

theorem heavy_norm (ρ μ : ℝ) :
    W (mode ρ μ 2) (star (mode ρ μ 2)) = -I * (2*μ*(4*(μ:ℂ)^2+9)^2) := by
  simp [W,mode,dotProduct,Fin.sum_univ_two,map_ofNat]
  ring_nf

variable {ρ μ : ℝ}

theorem injective (h : 0 < μ) : Function.Injective (roots μ) := by
  intro i j he
  have a := congrArg Complex.re he
  have b := congrArg Complex.im he
  fin_cases i <;> fin_cases j <;> norm_num [roots,div_ofNat_re,div_ofNat_im] at * <;> linarith

theorem nonzero (ρ μ : ℝ) (j : Fin 4) : mode ρ μ j ≠ 0 := by
  intro h
  have a := congrArg (fun y : V (Fin 2) => (y.1 0).re) h
  have b := congrArg (fun y : V (Fin 2) => (y.2 0).re) h
  have c := congrArg (fun y : V (Fin 2) => (y.1 1).re) h
  fin_cases j
  · norm_num [mode] at a
  · norm_num [mode,div_ofNat_re,pow_two] at b; nlinarith
  all_goals norm_num [mode,pow_two] at c; nlinarith

theorem li (ρ : ℝ) (hμ : 0 < μ) : LinearIndependent ℂ (mode ρ μ) :=
  Module.End.eigenvectors_linearIndependent' (mainOp (A ρ) (M ρ μ)).toLinearMap
    (roots μ) (injective hμ) _ fun j =>
      ⟨Module.End.mem_eigenspace_iff.mpr (eigen ρ μ j).symm,nonzero ρ μ j⟩

def basis (ρ : ℝ) (hμ : 0 < μ) : Module.Basis (Fin 4) ℂ (V (Fin 2)) :=
  Module.Basis.mk (li ρ hμ) ((li ρ hμ).span_eq_top_of_card_eq_finrank
    (by norm_num [V,Module.finrank_prod,Module.finrank_pi])).ge

theorem spectral (ρ : ℝ) (hμ : 0 < μ) (j) :
    roots μ j • basis ρ hμ j = mainOp (A ρ) (M ρ μ) (basis ρ hμ j) := by
  rw [basis,Module.Basis.mk_apply]
  exact eigen ρ μ j

theorem separation (μ : ℝ) (i j : Fin 4) (n : ℕ) : roots μ i - 2*((n:ℂ)+1) ≠ roots μ j := by
  intro e
  have h := congrArg Complex.re e
  have hn := Nat.cast_nonneg (α:=ℝ) n
  fin_cases i <;> fin_cases j <;> norm_num [roots,div_ofNat_re] at h <;> try linarith
  cases n with
  | zero => norm_num at h
  | succ n => push_cast at h; linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem normalized {G : Mat} {v : Vacuum (A ρ) (M ρ μ) G} (hμ : 0 < μ)
    (r : Result v μ (mode ρ μ 0) (mode ρ μ 2)) :
    r.ε = 1 ∧ 2*μ*(r.a*(4*μ^2+9))^2 = 1 := by
  have h := r.norm
  rw [r.start,star_smul,star_def,conj_ofReal,W_smul,heavy_norm] at h
  have e : 2*μ*(r.a*(4*μ^2+9))^2 = r.ε := by
    apply ofReal_injective
    apply mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero)
    push_cast
    linear_combination h
  have a := r.pos
  have he : 0 < r.ε := e ▸ (by positivity : 0 < 2*μ*(r.a*(4*μ^2+9))^2)
  have hz := r.sign.resolve_right (by linarith)
  exact ⟨hz,e.trans hz⟩

theorem pair (ρ : ℝ) (hμ : 0 < μ) {G : Mat} (hg : G.PosDef) :
    ∃ (v : Vacuum (A ρ) (M ρ μ) G) (r : Result v μ (mode ρ μ 0) (mode ρ μ 2)),
      r.ε = 1 ∧ 2*μ*(r.a*(4*μ^2+9))^2 = 1 := by
  have hs (j : Fin 4) (hj : j ≠ 0) : (roots μ j).re < 3/2 := by
    fin_cases j <;> norm_num [roots,div_ofNat_re] at *
  have ha : (A ρ)ᵀ = -A ρ := by rw [← skew]; exact Action.anti _
  have h := multifield ha (herm ρ μ) hg (basis ρ hμ) (spectral ρ hμ) (separation μ)
    0 rfl hs 2 hμ rfl (fun _ _ e e' => injective hμ (e.trans e'.symm))
  simp only [basis,Module.Basis.mk_apply] at h
  obtain ⟨v,⟨r⟩⟩ := h
  exact ⟨v,r,normalized hμ r⟩

theorem two_speeds (ρ : ℝ) (hμ : 0 < μ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ (v : Vacuum (Action.A (coupling ρ))
      (massShift (coupling ρ) (bare (μ^2+9/4-ρ^2))) (grad c d))
      (r : Result v μ (mode ρ μ 0) (mode ρ μ 2)),
      r.ε = 1 ∧ 2*μ*(r.a*(4*μ^2+9))^2 = 1 := by
  rw [skew,mass]
  apply pair ρ hμ
  apply PosDef.diagonal
  intro i
  fin_cases i <;> simp <;> positivity

theorem appendix :
    ∃ (v : Vacuum (Action.A (coupling 1))
      (massShift (coupling 1) (bare 5.25)) (grad 0.7 1.1))
      (r : Result v 2 (mode 1 2 0) (mode 1 2 2)), r.ε = 1 ∧ r.a = 1/50 := by
  have h := two_speeds 1 (μ:=2) (by norm_num) (c:=0.7) (d:=1.1) (by norm_num) (by norm_num)
  rw [show (2:ℝ)^2+9/4-1^2 = 5.25 by norm_num] at h
  obtain ⟨v,r,he,ha⟩ := h
  exact ⟨v,r,he,by nlinarith [r.pos]⟩
end Nilpotent.PairFamily
