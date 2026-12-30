import Nilpotent.Bound
import Nilpotent.SameSpeed
import Nilpotent.Common
noncomputable section
namespace Nilpotent.Channels
open Complex Matrix General Filter Reflection Nilpotent.General.Even Highest
open scoped Topology ComplexConjugate
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A M : Matrix ι ι ℝ} {μ ε : ℝ}

def vector (x : V ι) := (Real.sqrt 2 : ℂ) • star x.1

omit [DecidableEq ι] in
theorem field_norm (ha : Aᵀ = -A) {x : V ι} (he : (I*μ) • x = mainOp A M x)
    (hn : W x (star x) = -I*ε) :
    μ * mass (vector x) + (star (vector x) ⬝ᵥ ((I • A.map ofReal) *ᵥ vector x)).re = ε := by
  have e : (I*μ) • x.1 = x.2 - A.map ofReal *ᵥ x.1 := congrArg Prod.fst he
  have b := (eq_sub_iff_add_eq.mp e).symm
  have a : (A.map ofReal)ᵀ = -A.map ofReal := by rw [← transpose_map,ha,Matrix.map_neg _ ofReal_neg]
  have c : star (A.map ofReal *ᵥ x.1) = A.map ofReal *ᵥ star x.1 := by
    ext i; simp [mulVec,dotProduct]
  have t : (A.map ofReal *ᵥ x.1) ⬝ᵥ star x.1 = -(x.1 ⬝ᵥ A.map ofReal *ᵥ star x.1) := by
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,a,neg_mulVec,neg_dotProduct,
      dotProduct_comm]
  have h0 : x.1 ⬝ᵥ star x.1 = ↑(mass (star x.1)) := by
    simpa [innerRow] using innerRow_self (star x.1)
  change x.1 ⬝ᵥ star x.2 - x.2 ⬝ᵥ star x.1 = -I*ε at hn
  rw [b,star_add,star_smul,star_mul',star_def,conj_I,conj_ofReal,c,
    dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,t,h0] at hn
  have h2 : (Real.sqrt 2:ℂ) ^ 2 = 2 := by rw [← ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have s : (2:ℂ) * (μ * ↑(mass (star x.1)) + I*(x.1 ⬝ᵥ A.map ofReal *ᵥ star x.1)) = ε := by
    linear_combination I*hn + (2*μ*(mass (star x.1):ℂ)-ε)*I_sq
  have hu : star (vector x) ⬝ᵥ ((I • A.map ofReal) *ᵥ vector x) =
     2*(I*(x.1 ⬝ᵥ A.map ofReal *ᵥ star x.1)) := by
    simp only [vector,star_smul,star_star,star_def,conj_ofReal,smul_mulVec,mulVec_smul,
      smul_dotProduct,dotProduct_smul,smul_eq_mul]
    linear_combination I*(x.1 ⬝ᵥ A.map ofReal *ᵥ star x.1)*h2
  rw [hu,vector,mass_smul,norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num)]
  have g := congrArg Complex.re s
  simp at g ⊢
  linarith

variable {v : Vacuum A M 1}
theorem Vacuum.unit_speed (v : Vacuum A M 1) : v.d = fun _ => 1 := by
  have h := congrArg (· * v.Lᴴ) v.hG
  have hl := mul_eq_one_comm.mp v.hl
  have t : (1 : Matrix ι ι ℝ).map ofReal = 1 := by ext i j; simp only [Matrix.map_apply,Matrix.one_apply]; split <;> simp
  simp only [t,Matrix.mul_one,Matrix.mul_assoc,hl] at h
  funext i
  have e := congrArg (fun m : Matrix ι ι ℂ => (m i i).re) h
  simp [sq] at e
  nlinarith [v.hd i]

variable {A₀ M₀ : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ}
    {vac : Vacuum A₀ M₀ 1} {e z : V (Unit ⊕ ι)}

theorem top_bound (r : Result vac μ e z)
    (ρ : ι → ℝ) {C m : Matrix ι ι ℝ} (hC : Cᵀ = -C) (hm : m.PosSemidef)
    (ha : A₀ᵀ = -A₀)
    (hr : I • A₀.map ofReal = rotation (row ρ) (internal C))
    (hμ : IsGreatest (roots ρ C m) μ) (hμ' : 3/2 < μ)
    (w : Unit ⊕ ι → ℂ) (hw : mass w = 1) :
    let Z := innerRow w (vector (r.w 0)) * innerRow (readout (cseries (-3/2) r.p 0) vac.u)
        (proj (cseries (I*μ) r.w 0) vac.u r.ε)
    let R := 2 * mass r.c
    ‖Z‖^2 / R ≤ Real.exp (-(2*Real.pi*Exclusion.gap μ)) / (Exclusion.gap μ * R) ∧
    (1 ≤ ‖Z‖^2 / R → R * Exclusion.gap μ * Real.exp (2*Real.pi*Exclusion.gap μ) ≤ 1) ∧
    (1 ≤ R → 1.7502 ≤ μ → ‖Z‖^2 / R < 1) := by
  have hU := vac.hu
  rw [vac.unit_speed] at hU
  have hs (j i) := ((r.triangular i j).2 (by rw [vac.unit_speed])).1
  have hν (i) : |vac.ν i| ≤ μ/2 + 9/(8*μ) := by
    obtain ⟨x, hx, h⟩ := common_eigen vac.hl vac.hA hU i
    rw [hr] at h
    have h' : rotation (row ρ) (internal C) *ᵥ x = (-vac.ν i) • x := by
      funext j
      simpa only [Pi.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_neg] using congrFun h j
    simpa only [abs_neg] using Highest.physical ρ hC hm hμ hx h'
  have he : μ/2 + 9/(8*μ) ≤ μ := by
    have h := Exclusion.gap_pos hμ'
    unfold Exclusion.gap at h;linarith
  have hh : Real.exp (-(Real.pi*μ))^2 * Real.exp (Real.pi*(2*(μ/2+9/(8*μ)))) ≤ 1 := by
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
    nlinarith [mul_le_mul_of_nonneg_left he Real.pi_pos.le]
  have sign := r.difference.symm.trans (sign_positive (common_bound vac.hl hs hν) hh r.reflected
    (r.difference.symm ▸ r.sign))
  have can := field_norm ha r.oscillator.1 r.norm
  rw [hr,sign] at can
  have hp := r.power
  refine Exclusion.unitary_exclusion ρ hC hm hμ hμ' _ w hw can (by positivity)
    hr vac.hl vac.hA hU hs r.involutive _ _ _ r.unit r.freeze r.reflected
    (Or.inl (r.difference.trans sign)) ?_
  rw [star_mul,star_star,← r.conjugate,mul_comm]
